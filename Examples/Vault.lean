import Clarity.Auto

/-!
# Example: a vault that always holds its total

`vault.clar` holds STX for its users. `always_solvent` says that the vault holds at least the `total` it has recorded for them, in every state
that the chain can get to: whatever anyone calls, in any order, and whatever other contracts there are. Only `deposit` and `withdraw` have to
be looked at.
-/
namespace Examples.Vault
open Clarity

clarity_contract Code from "Examples/vault.clar" at "SP000000000000000000002Q6VF78.vault" version 4
clarity_world world := [Code]

abbrev vault := addr!"SP000000000000000000002Q6VF78.vault"

/-- The vault holds its total. -/
def Solvent (s : State) : Prop := (s.varOf vault "total").nat ≤ s.stx vault

/-- This depends on one variable, and on the vault's STX. More STX does no harm. -/
theorem about : AboutStx world [.var vault "total"] [vault] Solvent where
  own := by decide +kernel
  same s t h hk hs := by
    have := hk vault (.head _)
    rw [Solvent, h.varOf (.head _)]
    exact Nat.le_trans hs this

/-- A call in any world that has the vault. `h` answers calls to other contracts, of which the vault makes none. -/
abbrev call (o : World) (h : Caller) (ctx : Ctx) (f : String) (args : List Value) (s : State) : Out Value :=
  openCall (world ++ o) (within (world ++ o) world.ids h 12) true ctx vault f args s

theorem deposit_keeps (o : World) (h : Caller) (ctx : Ctx) (args : List Value) (s : State) (hs : Holds world Solvent s) :
    (call o h ctx "deposit" args s).Then (Holds world Solvent) := by
  have typed := hs.typed; have holds := hs.holds
  simp only [call, vault]
  clar_keep
  clar_leaves Solvent [Solvent]

theorem withdraw_keeps (o : World) (h : Caller) (ctx : Ctx) (args : List Value) (s : State) (who : ctx.sender ≠ vault) (hs : Holds world Solvent s) :
    (call o h ctx "withdraw" args s).Then (Holds world Solvent) := by
  have typed := hs.typed; have holds := hs.holds
  simp only [call, vault] at who ⊢
  clar_keep
  clar_leaves Solvent [Solvent]

theorem steps : Steps world 12 (· ∉ [vault]) Solvent [] := by
  refine .of [(vault, "deposit"), (vault, "withdraw")] (by decide +kernel) fun o D _ f hf ctx args s who hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact deposit_keeps o _ ctx args s hs
  · exact withdraw_keeps o _ ctx args s (by simpa using who) hs

theorem deployed (o : World) : ∀ d s, Blank world s → (World.deployAll (world ++ o) d world s).Then Solvent := by
  clar_deployed Solvent [Solvent] world

/-- **The vault always holds its total**, if it doesn't stack its STX. The code of `vault.clar` never does. -/
theorem always_solvent {o : World} (others : ∀ c ∈ o, c.id ∉ world.ids) {s : State} (h : ReachedStx [vault] world o s) : Solvent s :=
  (ReachedStx.always about (fun _ h => h) (fun _ h => h) (act := false) (fun h => by cases h) (quiet := []) rfl steps
    (fun s t _ l hk hs => by rw [Solvent, l.parts.1]; exact Nat.le_trans hs (hk vault (.head _)))
    (by decide +kernel) others (deployed o) h).1.holds

end Examples.Vault

check_axioms Examples.Vault.always_solvent

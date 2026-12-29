import Clarity.Always

/-!
# What `as-contract?` allows is all that can leave

The chain counts what leaves an account, and `as-contract?` compares that with its allowances when its body is done. `asContract_caps` says what
this is worth: the block takes no more STX or fungible tokens from the contract than the allowances say, whatever its body calls. That may also be a
contract of which nothing is known, such as one that the caller chose.

It holds because a balance never falls by more than what is counted (`Falls`): no built-in does that, so no call does. NFTs are not covered.
-/
namespace Clarity
open Out.Then
set_option linter.unusedSectionVars false

/-- From `s` to `t`, the balances of `c` fell by at most what was counted. -/
structure Falls (c : Principal) (s t : State) : Prop where
  stx : s.stx c + stxTotal c s.stxMoved ≤ t.stx c + stxTotal c t.stxMoved
  ft : ∀ p n, s.ft p n c + movedTotal c p n s.moved ≤ t.ft p n c + movedTotal c p n t.moved

variable {c : Principal}
theorem Falls.refl {s : State} : Falls c s s := ⟨Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
theorem Falls.trans {s t u : State} (h : Falls c s t) (k : Falls c t u) : Falls c s u :=
  ⟨Nat.le_trans h.stx k.stx, fun p n => Nat.le_trans (h.ft p n) (k.ft p n)⟩
theorem Falls.same {s t : State} (h1 : t.stx = s.stx) (h2 : t.ft = s.ft) (h3 : t.moved = s.moved) (h4 : t.stxMoved = s.stxMoved) :
    Falls c s t :=
  ⟨by rw [h1, h4]; exact Nat.le_refl _, fun _ _ => by rw [h2, h3]; exact Nat.le_refl _⟩

theorem stxTotal_append : ∀ (l m : List (Principal × Nat)), stxTotal c (l ++ m) = stxTotal c l + stxTotal c m
  | [], m => by simp [stxTotal]
  | (o, a) :: l, m => by simp only [List.cons_append, stxTotal, stxTotal_append l m]; split <;> omega
theorem movedTotal_append (p : Principal) (n : String) : ∀ (l m : List (Principal × Principal × String × Nat)),
    movedTotal c p n (l ++ m) = movedTotal c p n l + movedTotal c p n m
  | [], m => by simp [movedTotal]
  | (_, _, _, _) :: l, m => by simp only [List.cons_append, movedTotal, movedTotal_append p n l m]; split <;> omega

/-- After a block, what was counted before is added again. -/
theorem Falls.after {s t : State} (h : Falls c s.clearMoved t) : Falls c s (t.addMoved s) := by
  refine ⟨?_, fun p n => ?_⟩
  · have := h.stx
    simp only [State.clearMoved, stxTotal, Nat.add_zero] at this
    simp only [State.addMoved, stxTotal_append]; omega
  · have := h.ft p n
    simp only [State.clearMoved, movedTotal, Nat.add_zero] at this
    simp only [State.addMoved, movedTotal_append]; omega

theorem arith_falls {o : Op} : ∀ (vs : List Value) (a : Nat) (s : State), (arith o a vs s).Then (Falls c s) :=
  fun vs a s => .of_leaves (arith_leaves vs a s .refl)
theorem arithInt_falls {o : Op} : ∀ (vs : List Value) (a : Int) (s : State), (arithInt o a vs s).Then (Falls c s) :=
  fun vs a s => .of_leaves (arithInt_leaves vs a s .refl)

theorem Falls.sent {s t : State} {p : Principal} {n : String} {src : Principal} {a : Nat}
    (hs : t.stx = s.stx) (hs' : t.stxMoved = s.stxMoved) (hm : t.moved = (src, p, n, a) :: s.moved)
    (h1 : ∀ p' n' q, ¬(p' = p ∧ n' = n ∧ q = src) → s.ft p' n' q ≤ t.ft p' n' q) (h2 : s.ft p n src ≤ t.ft p n src + a) : Falls c s t := by
  refine ⟨by rw [hs, hs']; exact Nat.le_refl _, fun p' n' => ?_⟩
  rw [hm]
  simp only [movedTotal]
  split
  · rename_i e; obtain ⟨rfl, rfl, rfl⟩ := e; omega
  · rename_i e; have := h1 p' n' c fun ⟨a1, a2, a3⟩ => e ⟨a3.symm, a1.symm, a2.symm⟩; omega

theorem op_falls {ctx : Ctx} {o : Op} {vs : List Value} {s : State} : (evalOp ctx o vs s).Then (Falls c s) := by
  unfold evalOp
  split
  all_goals try (repeat' split)
  all_goals first
    | trivial
    | exact Falls.refl
    | exact arith_falls _ _ _
    | exact arithInt_falls _ _ _
    | exact Falls.same rfl rfl rfl rfl
    | skip
  · rename_i src dst h0 h1 h2 h3 h4
    refine Falls.sent rfl rfl rfl (fun p' n' q hq => ?_) ?_
    · simp only [State.move, State.setFt]
      split
      · rename_i e; rw [e.1, e.2.1, e.2.2]; exact Nat.le_add_right _ _
      · exact Nat.le_refl _
    · simp only [State.move, State.setFt, h1, and_self, and_false, ↓reduceIte]; omega
  · refine ⟨Nat.le_refl _, fun p n => Nat.add_le_add_right ?_ _⟩
    simp only [State.setFt, State.setSupply]
    split
    · rename_i e; rw [e.1, e.2.1, e.2.2]; exact Nat.le_add_right _ _
    · exact Nat.le_refl _
  · refine Falls.sent rfl rfl rfl (fun p' n' q hq => ?_) ?_
    · simp only [State.move, State.setFt, State.setSupply]
      rw [ite_eq_right hq]; exact Nat.le_refl _
    · simp only [State.move, State.setFt, State.setSupply, and_self, ↓reduceIte]; omega
  · rename_i a src dst _ h0 h1 h2 h3 h4
    refine ⟨?_, fun _ _ => Nat.le_refl _⟩
    simp only [State.moveStx, State.setStx, stxTotal]
    by_cases e1 : c = src
    · subst e1; simp only [h1, ↓reduceIte]; omega
    · simp only [e1, Ne.symm e1, ↓reduceIte]
      split
      · rename_i e; subst e; omega
      · exact Nat.le_refl _
  · rename_i a src h0 h1 h2
    refine ⟨?_, fun _ _ => Nat.le_refl _⟩
    simp only [State.moveStx, State.setStx, State.setStxSupply, stxTotal]
    by_cases e1 : c = src
    · subst e1; simp only [↓reduceIte]; omega
    · simp only [e1, Ne.symm e1, ↓reduceIte]; exact Nat.le_refl _

/-- One step after the other. -/
theorem step_falls {α β : Type} {s : State} {x : Out α} {f : α → State → Out β} (hx : x.Then (Falls c s))
    (hf : ∀ a t, (f a t).Then (Falls c t)) : (x.bind f).Then (Falls c s) := by
  cases x with
  | ok a t => exact (hf a t).imp fun _ h => hx.trans h
  | ret _ _ => exact hx
  | abort => trivial
  | stuck => trivial

theorem closeAs_falls {owner : Principal} {as : List Allowance} {s : State} {r : Out Value} (h : r.Then (Falls c s.clearMoved)) :
    (closeAsContract owner as s r).Then (Falls c s) := by
  unfold closeAsContract
  cases r with
  | ok v t => dsimp only; split; · exact Falls.after h
              split; · exact Falls.refl
              exact Falls.after h
  | ret v t => dsimp only; split; · exact Falls.after h
               split; · exact Falls.refl
               exact Falls.after h
  | abort => dsimp only; split; · trivial
             split; · exact Falls.refl
             trivial
  | stuck => trivial

/-- In each of these calls, the balances of `c` fall by no more than what is counted. -/
def Caller.Counted (c : Principal) (h : Caller) : Prop :=
  ∀ inter ctx p f args s, (h inter ctx p f args s).Then (Falls c s)

section
variable {h : Caller} {fit : TraitId → Principal → String → Fit} (hh : h.Counted c)
include hh

theorem foldVals_falls (ctx : Ctx) (f : String) : ∀ (vs : List Value) (a : Value) (s : State), (foldVals h ctx f vs a s).Then (Falls c s)
  | [], _, _ => Falls.refl
  | _ :: vs, _, _ => step_falls (hh _ _ _ _ _ _) fun a t => foldVals_falls ctx f vs a t
theorem mapVals_falls (ctx : Ctx) (f : String) : ∀ (rows : List (List Value)) (s : State), (mapVals h ctx f rows s).Then (Falls c s)
  | [], _ => Falls.refl
  | _ :: rows, _ => step_falls (hh _ _ _ _ _ _) fun _ t => step_falls (mapVals_falls ctx f rows t) fun _ _ => Falls.refl
theorem filterVals_falls (ctx : Ctx) (f : String) : ∀ (vs : List Value) (s : State), (filterVals h ctx f vs s).Then (Falls c s)
  | [], _ => Falls.refl
  | _ :: vs, _ => step_falls (hh _ _ _ _ _ _) fun _ t => by
      split
      · exact step_falls (filterVals_falls ctx f vs t) fun _ _ => Falls.refl
      · trivial

mutual
theorem eval_falls (ctx : Ctx) (env : List (String × Value)) : ∀ (e : Expr) (s : State), (eval ⟨h, fit⟩ ctx env e s).Then (Falls c s)
  | .lit _, _ => Falls.refl
  | .var _, _ => by rw [eval]; split <;> first | exact Falls.refl | trivial
  | .let1 _ a b, s | .seq a b, s => step_falls (eval_falls ctx env a s) fun _ t => eval_falls ctx _ b t
  | .ret a, s => step_falls (eval_falls ctx env a s) fun _ _ => Falls.refl
  | .ite a b e, s => step_falls (eval_falls ctx env a s) fun _ t => by
      split
      · split
        · exact eval_falls ctx env b t
        · exact eval_falls ctx env e t
      · trivial
  | .op _ es, s => step_falls (evalArgs_falls ctx env es s) fun _ _ => op_falls
  | .tuple _ es, s => step_falls (evalArgs_falls ctx env es s) fun _ _ => Falls.refl
  | .tryE a, s => step_falls (eval_falls ctx env a s) fun _ _ => by split <;> first | exact Falls.refl | trivial
  | .unwrapE a b, s | .unwrapErrE a b, s => step_falls (eval_falls ctx env a s) fun _ t => step_falls (eval_falls ctx env b t) fun _ _ => by
      split <;> first | exact Falls.refl | trivial
  | .matchOpt a _ b e, s | .matchRes a _ b _ e, s => step_falls (eval_falls ctx env a s) fun _ t => by
      split <;> first
        | exact eval_falls ctx _ b t
        | exact eval_falls ctx _ e t
        | trivial
  | .call _ es, s | .callContract _ _ es, s => step_falls (evalArgs_falls ctx env es s) fun _ _ => hh _ _ _ _ _ _
  | .callTrait _ _ _ es, s => by
    rw [eval]; split
    · exact step_falls (evalArgs_falls ctx env es s) fun _ _ => by
        split
        · trivial
        · exact Out.Then.close_fit _ (hh _ _ _ _ _ _)
    · trivial
  | .asContract _ es b, s => step_falls (evalArgs_falls ctx env es s) fun _ t => by
      split
      · exact closeAs_falls (eval_falls _ env b _)
      · trivial
  | .restrict o _ es b, s => step_falls (eval_falls ctx env o s) fun _ t => step_falls (evalArgs_falls ctx env es t) fun _ u => by
      split
      · exact closeAs_falls (eval_falls ctx env b _)
      · trivial
  | .asSelf b, s => eval_falls _ env b s
  | .fold _ l i, s => step_falls (eval_falls ctx env l s) fun _ t => step_falls (eval_falls ctx env i t) fun _ _ => by
      split
      · exact foldVals_falls hh ctx _ _ _ _
      · trivial
  | .map _ ls, s => step_falls (evalArgs_falls ctx env ls s) fun _ _ => by
      split
      · exact step_falls (mapVals_falls hh ctx _ _ _) fun _ _ => Falls.refl
      · trivial
  | .filter _ l, s => step_falls (eval_falls ctx env l s) fun _ _ => by
      split
      · exact step_falls (filterVals_falls hh ctx _ _ _) fun _ _ => Falls.refl
      · trivial
theorem evalArgs_falls (ctx : Ctx) (env : List (String × Value)) : ∀ (es : List Expr) (s : State), (evalArgs ⟨h, fit⟩ ctx env es s).Then (Falls c s)
  | [], _ => Falls.refl
  | e :: es, s => step_falls (eval_falls ctx env e s) fun _ t => step_falls (evalArgs_falls ctx env es t) fun _ _ => Falls.refl
end
end

theorem openCall_falls (W : World) {h : Caller} (hh : h.Counted c) : (openCall W h).Counted c := fun inter ctx p f args s => by
  unfold openCall
  repeat' first | trivial | split
  exact Out.Then.closeCall (eval_falls hh ..) Falls.refl

/-- **Whatever is called, the balances of `c` fall by no more than what is counted.** -/
theorem callN_falls (w : World) : ∀ d, (callN w d).Counted c
  | 0 => fun _ _ _ _ _ _ => by rw [callN_zero]; trivial
  | d + 1 => by rw [callN_open]; exact openCall_falls w (callN_falls w d)

/-- The same for the calls in a proof with `Steps`. -/
theorem within_falls (W : World) (ids : List Principal) {base : Caller} (hb : base.Counted c) : ∀ n, (within W ids base n).Counted c
  | 0 => hb
  | n + 1 => fun inter ctx p f args s => by
    unfold within; split
    · exact hb ..
    · exact openCall_falls W (within_falls W ids hb n) ..

/-! ## The caps -/

def Allowance.stxLimit : Allowance → Option Nat
  | .stx a => some a
  | _ => none
def Allowance.ftLimit (p : Principal) (n : String) : Allowance → Option Nat
  | .ft p' n' a => if p = p' ∧ (n = n' ∨ n' = "*") then some a else none
  | _ => none

/-- How much STX the allowances let out: the least of those for STX, as each has to hold. Nothing, if there is none. -/
def capStx (as : List Allowance) : Nat := (as.filterMap (·.stxLimit)).min?.getD 0
/-- How much of token `n` in contract `p` they let out. An allowance for `"*"` counts for every token of the contract. -/
def capFt (p : Principal) (n : String) (as : List Allowance) : Nat := (as.filterMap (·.ftLimit p n)).min?.getD 0

theorem le_least {total : Nat} {l : List Nat} (h : ∀ a ∈ l, total ≤ a) (hl : l ≠ []) : total ≤ l.min?.getD 0 := by
  cases hm : l.min? with
  | none => exact absurd (List.min?_eq_none_iff.1 hm) hl
  | some m => exact h m (List.min?_mem hm)

theorem stxExceeded_none {total : Nat} {as : List Allowance} : ∀ {found : Bool} {i : Nat}, stxExceeded total found i as = none →
    (∀ a ∈ as.filterMap (·.stxLimit), total ≤ a) ∧ (found = true ∨ as.filterMap (·.stxLimit) ≠ []) := by
  induction as with
  | nil => intro found i h; simp only [stxExceeded] at h; split at h <;> simp_all
  | cons a as ih =>
    intro found i h
    cases a <;> simp only [stxExceeded] at h <;> try (simpa [List.filterMap_cons, Allowance.stxLimit] using ih h)
    split at h
    · cases h
    · have := (ih h).1
      simp only [List.filterMap_cons, Allowance.stxLimit, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨by omega, this⟩, .inr (by simp)⟩
theorem violation_none {p : Principal} {n : String} {total : Nat} {as : List Allowance} :
    ∀ {found : Bool} {i : Nat}, violation p n total found i as = none →
    (∀ a ∈ as.filterMap (·.ftLimit p n), total ≤ a) ∧ (found = true ∨ as.filterMap (·.ftLimit p n) ≠ []) := by
  induction as with
  | nil => intro found i h; simp only [violation] at h; split at h <;> simp_all
  | cons a as ih =>
    intro found i h
    cases a <;> simp only [violation, covers, Bool.false_eq_true, ite_false] at h <;> try (simpa [List.filterMap_cons, Allowance.ftLimit] using ih h)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [List.filterMap_cons, Allowance.ftLimit]
    split at h
    · rename_i e
      split at h
      · cases h
      · have := (ih h).1
        simp only [ite_eq_left e, List.mem_cons, forall_eq_or_imp]
        exact ⟨⟨by omega, this⟩, .inr (by simp)⟩
    · rename_i e; simp only [ite_eq_right e]; exact ih h

theorem minOpt_none {a b : Option Nat} (h : minOpt a b = none) : a = none ∧ b = none := by
  cases a <;> cases b <;> simp [minOpt] at h ⊢

theorem firstViolation_none {p : Principal} {n : String} {as : List Allowance} {m : List (Principal × Principal × String × Nat)} :
    ∀ {l : List (Principal × Principal × String × Nat)}, firstViolation c as m l = none → movedTotal c p n l = 0 ∨ movedTotal c p n m ≤ capFt p n as
  | [], _ => .inl rfl
  | (o, p', n', a) :: l, h => by
    simp only [firstViolation] at h
    simp only [movedTotal]
    split at h
    · rename_i e
      obtain ⟨h1, h2⟩ := minOpt_none h
      split
      · rename_i e'; obtain ⟨-, rfl, rfl⟩ := e'
        have ⟨k1, k2⟩ := violation_none h1
        exact .inr (le_least k1 (k2.resolve_left (by simp)))
      · exact firstViolation_none h2
    · rename_i e
      rw [ite_eq_right fun e' => e e'.1]; exact firstViolation_none h

/-- From `s` to `t`, `c` has lost no more than the allowances say. -/
structure Capped (c : Principal) (as : List Allowance) (s t : State) : Prop where
  stx : s.stx c ≤ t.stx c + capStx as
  ft : ∀ p n, s.ft p n c ≤ t.ft p n c + capFt p n as

/-- The end of `as-contract?` and `restrict-assets?`, after any run `r` of the body. -/
theorem closeAsContract_caps {as : List Allowance} (hall : hasAll as = false) {s : State} {r : Out Value} (h : r.Then (Falls c s.clearMoved)) :
    (closeAsContract c as s r).Then (Capped c as s) := by
  have keep : ∀ t, Falls c s.clearMoved t → exceeded c as t = none → Capped c as s (t.addMoved s) := by
    intro t h he
    obtain ⟨h1, h2⟩ := minOpt_none he
    obtain ⟨-, h3⟩ := minOpt_none h2
    refine ⟨?_, fun p n => ?_⟩
    · have := h.stx
      simp only [State.clearMoved, stxTotal, Nat.add_zero] at this
      show _ ≤ t.stx c + _
      unfold stxViolation at h1; split at h1
      · omega
      · have ⟨k1, k2⟩ := stxExceeded_none h1
        have : _ ≤ capStx as := le_least k1 (k2.resolve_left (by simp))
        omega
    · have := h.ft p n
      simp only [State.clearMoved, movedTotal, Nat.add_zero] at this
      show _ ≤ t.ft p n c + _
      rcases firstViolation_none (p := p) (n := n) h3 with e | e <;> omega
  have same : Capped c as s s := ⟨Nat.le_add_right .., fun _ _ => Nat.le_add_right ..⟩
  unfold closeAsContract
  cases r <;> first
    | trivial
    | (simp only [hall, Bool.false_eq_true, ite_false]
       split
       · exact same
       · first | trivial | exact keep _ h ‹_›)

/-- **An `as-contract?` block takes no more STX or tokens from its contract than its allowances say**, whatever its body calls.

`h` are the calls in the body: `callN_falls` is about all of them, `within_falls` about those in a proof with `Steps`. For `restrict-assets?`,
`c` is the account that it protects. A block with `with-all-assets-unsafe` has no cap. -/
theorem asContract_caps {h : Caller} (hh : h.Counted c) {fit : TraitId → Principal → String → Fit} {as : List Allowance} (hall : hasAll as = false)
    (ctx : Ctx) (env : List (String × Value)) (body : Expr) (s : State) :
    (closeAsContract c as s (eval ⟨h, fit⟩ ctx env body s.clearMoved)).Then (Capped c as s) :=
  closeAsContract_caps hall (eval_falls hh ctx env body _)

end Clarity

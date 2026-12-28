import Clarity.Consensus
import Clarity.Parse

/-!
# Addresses in proofs

`addr!"SP000000000000000000002Q6VF78.vault"` is the `Principal` with that address. Goals and messages show principals in the same way.
`set_option pp.notation false` shows the numbers instead.
-/
namespace Clarity
open Lean

/-- The principal that is written like this. The checksum has to be right. -/
def Principal.ofText (a : String) : Except String Principal := do
  let p ← match a.splitOn "." with
    | [a] => return ← checked a (.standard (← Parse.addressCode a))
    | [a', n] => pure (.contract (← Parse.addressCode a') n)
    | _ => throw s!"bad address {a}"
  checked a p
where checked (a : String) (p : Principal) : Except String Principal :=
  if p.text = a then .ok p else .error s!"bad address {a}, perhaps {p.text}"

/-- An address, or a contract's, as Clarity writes it. -/
syntax:max (name := addr) "addr!" noWs str : term

@[term_elab addr] def elabAddr : Elab.Term.TermElab := fun stx _ => do
  match Principal.ofText (stx[1].isStrLit?.getD "") with
  | .ok p => return toExpr p
  | .error e => throwErrorAt stx[1] e

open PrettyPrinter Delaborator SubExpr in
/-- Only what `addr!` reads back as the same principal. -/
@[delab app.Clarity.Principal.standard, delab app.Clarity.Principal.contract]
def delabAddr : Delab := whenPPOption getPPNotation do
  let nat (e : Lean.Expr) : Option Nat := e.nat? <|> e.rawNatLit?
  let p ← match_expr ← getExpr with
    | Principal.standard c => match nat c with
      | some c => pure (.standard c)
      | none => failure
    | Principal.contract c n => match nat c, n with
      | some c, .lit (.strVal n) => pure (.contract c n)
      | _, _ => failure
    | _ => failure
  match Principal.ofText p.text with
  | .ok q => if p = q then `(addr!$(Syntax.mkStrLit p.text)) else failure
  | .error _ => failure

end Clarity

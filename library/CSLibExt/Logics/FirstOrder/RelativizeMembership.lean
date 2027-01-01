/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.ZFRelativization

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

/-- **Relativization into a language containing membership.** Let $E$ be a binary relation
symbol of a language $L$, and let $C(x,\vec p)$ be an $L$-formula with distinguished variable
$x$. Translate a formula of the pure membership language into $L$ by leaving variables,
equality, and falsity unchanged, reading $s\in t$ as $E(s,t)$, and commuting with implication.
At a universal quantifier the translation is
$(\forall x\,\varphi)^C=\forall x\,(C(x,\vec p)\to\varphi^C)$, with the distinguished
variable of the guard placed at the new binder and its parameters left free. -/
def relativizeMembershipFormula {L : Language} {α : Type*} (E : L.Relations 2)
    (C : L.Formula (α ⊕ Unit)) {n : ℕ} (φ : Language.graph.BoundedFormula α n) :
    L.BoundedFormula α n :=
  let asTerm {m : ℕ} (t : Language.graph.Term (α ⊕ Fin m)) : L.Term (α ⊕ Fin m) :=
    match t with
    | .var i => .var i
    | .func f _ => nomatch f
  let rec go {m : ℕ} (χ : Language.graph.BoundedFormula α m) : L.BoundedFormula α m :=
    match χ with
    | .falsum => .falsum
    | .equal s t => .equal (asTerm s) (asTerm t)
    | .rel .adj ts => .rel E (fun i ↦ asTerm (ts i))
    | .imp η ξ => (go η).imp (go ξ)
    | .all η =>
      let guard : L.BoundedFormula α (m + 1) :=
        BoundedFormula.relabel
          (Sum.elim Sum.inl (fun _ : Unit ↦ Sum.inr (Fin.last m))) C
      (guard.imp (go η)).all
  go φ

end Cslib.Logic.FOL

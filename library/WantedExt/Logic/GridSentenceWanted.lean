/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.ModelTheory.Syntax

/-! # The grid sentence -/

@[expose] public section

namespace WantedExt.Logic.GridSentenceWanted

open FirstOrder FirstOrder.Language

/-- **The grid sentence.** In the vocabulary consisting of two binary relation symbols
$H$ and $V$, with distinct variable names $x,y,z,w$, the equality-free grid sentence is
$\Gamma := \eta_H \wedge (\eta_V \wedge \eta_{\mathrm{Com}})$, where
$\eta_H := \forall x\,\exists y\,H(x,y)$,
$\eta_V := \forall x\,\exists y\,V(x,y)$, and
$\eta_{\mathrm{Com}} := \forall x\,\forall y\,\forall z\,\forall w\,
((H(x,y)\wedge(V(x,z)\wedge H(z,w)))\to V(y,w))$.

Source: L. Hella and A. Kuusisto, "One-dimensional Fragment of First-order Logic",
Advances in Modal Logic 10 (AiML 2014), College Publications, 2014, pp. 274–293,
Section 2, p. 277, and the proof of Proposition C.1, Appendix C, pp. 290–291. -/
public def_wanted gridSentence :
    let L : Language :=
      { Functions := fun _ => Empty
        Relations := fun n => if n = 2 then Fin 2 else Empty }
    let H : L.Relations 2 := (0 : Fin 2)
    let V : L.Relations 2 := (1 : Fin 2)
    let atom : (n : ℕ) → L.Relations 2 → Fin n → Fin n → L.BoundedFormula Empty n :=
      fun _ R i j => BoundedFormula.rel R ![Term.var (Sum.inr i), Term.var (Sum.inr j)]
    let η_H : L.Sentence := (atom 2 H 0 1).ex.all
    let η_V : L.Sentence := (atom 2 V 0 1).ex.all
    let η_Com : L.Sentence :=
      ((atom 4 H 0 1 ⊓ (atom 4 V 0 2 ⊓ atom 4 H 2 3)).imp (atom 4 V 1 3)).alls
    { Γ : L.Sentence // Γ = η_H ⊓ (η_V ⊓ η_Com) }

end WantedExt.Logic.GridSentenceWanted

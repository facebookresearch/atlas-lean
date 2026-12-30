/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.Kripke
public import CSLibExt.Logics.Modal.Hilbert
public import Mathlib.Order.SetNotation

/-!
# The modal logic K4.3
-/

@[expose] public section

namespace WantedExt.Logic.K43Wanted

open Cslib.Modal

/-- **The modal logic K4.3.** Let $p \ne q$ be proposition letters in the modal language
built from proposition letters and $\bot$ using $\to$ and $\Box$, with the usual derived
connectives, and put $\Box^+\varphi = \varphi \wedge \Box\varphi$. Let $\mathbf K$ be the
set of theorems of K with no extra axioms. For a set of formulas $\Gamma$, let
$\Gamma \oplus \varphi$ be the least set containing $\Gamma \cup \{\varphi\}$ and closed
under necessitation, modus ponens, and uniform substitution of formulas for proposition
letters. With extensions applied from left to right, the modal logic is defined by
$\mathbf{K4.3} = \mathbf K \oplus (\Box p \to \Box\Box p) \oplus
(\Box(\Box^+p \to q) \vee \Box(\Box^+q \to p))$.
The first added formula is an instance of axiom 4.

Source: M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of
linear Kripke frames in restricted languages", Journal of Logic and Computation 31(5),
1266–1288 (2021), https://doi.org/10.1093/logcom/exab030;
https://arxiv.org/abs/2105.11811v1, Section 6, p. 22; Section 5, p. 21; Section 4, p. 17. -/
def_wanted k43 (Atom : Type*) (p q : Atom) (hpq : p ≠ q) :
    let substitute (σ : Atom → Formula Atom) : Formula Atom → Formula Atom :=
      Formula.rec (motive := fun _ => Formula Atom) σ .bot
        (fun _ _ φ ψ => .imp φ ψ) (fun _ φ => .box φ)
    let extend (Γ : Set (Formula Atom)) (φ : Formula Atom) : Set (Formula Atom) :=
      Set.sInter {S : Set (Formula Atom) |
        Γ ∪ {φ} ⊆ S ∧
        (∀ ψ ∈ S, Formula.box ψ ∈ S) ∧
        (∀ ψ χ, Formula.imp ψ χ ∈ S → ψ ∈ S → χ ∈ S) ∧
        (∀ σ ψ, ψ ∈ S → substitute σ ψ ∈ S)}
    let boxPlus (φ : Formula Atom) := φ.and (.box φ)
    let P : Formula Atom := .atom p
    let Q : Formula Atom := .atom q
    {L : Set (Formula Atom) //
      L = extend (extend {φ | Derivable Axioms.K φ} (Formula.axiomFour P))
        ((Formula.box (.imp (boxPlus P) Q)).or (.box (.imp (boxPlus Q) P)))}

end WantedExt.Logic.K43Wanted

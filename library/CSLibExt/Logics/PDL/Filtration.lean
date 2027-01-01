/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.FischerLadnerClosure
public import CSLibExt.Logics.PDL.NonstandardInterpretation

/-!
# The Fischer–Ladner filtration of a PDL interpretation

The filtration of a nonstandard PDL interpretation is a standard model on the quotient by
agreement on the Fischer–Ladner closure of a formula.
-/

@[expose] public section

namespace Cslib.PDL

variable {World Atom Label : Type*} [DecidableEq (Formula Atom Label)]

-- Worlds are equivalent when their truth assignments agree on the Fischer–Ladner closure.
@[nolint docBlame]
def filtrationSetoid (truth : Formula Atom Label → Set World) (φ : Formula Atom Label) :
    Setoid World where
  r u v := ∀ ψ ∈ fischerLadnerClosure.1 φ, u ∈ truth ψ ↔ v ∈ truth ψ
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h ψ hψ => (h ψ hψ).symm,
    fun h₁ h₂ ψ hψ => (h₁ ψ hψ).trans (h₂ ψ hψ)⟩

/-- **The Fischer–Ladner filtration of a PDL interpretation.** Let `truth` and `rel` be the
truth assignment and program relations of a nonstandard PDL interpretation $N$, and let
$S = \operatorname{FL}(\varphi)$ be the Fischer–Ladner closure of a formula $\varphi$. The
worlds of the standard model $N/S$ are the quotient by the setoid of agreement on truth of
every formula in $S$. An atom is true at a class iff it is true at some representative.
An atomic action relates two classes iff it relates some pair of their representatives in $N$.
The definition bundles the model with these direct-image equations, using `ProgRel` for the
atomic program equation. All composite relations also use `ProgRel`: in particular iteration
is reflexive-transitive closure and a test is the identity restricted to classes satisfying its
formula in $N/S$. The finite closure uses decidable equality on formulas, not on worlds.
The hypothesis that `truth` and `rel` form a nonstandard interpretation records the setting;
the construction itself does not use it.

Source: [D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000
(§6.2, pp. 195–196; §6.3, p. 200)][harel2000dynamic] (not read; unverified). -/
def filtration (truth : Formula Atom Label → Set World)
    (rel : Program Atom Label → World → World → Prop)
    (_hN : (NonstandardInterpretationWanted.nonstandardInterpretation World Atom Label).1
      truth rel) (φ : Formula Atom Label) :
    { M : Model (Quotient (filtrationSetoid truth φ)) Atom Label //
      (∀ c p, M.valuation c p ↔ ∃ u, Quotient.mk _ u = c ∧ u ∈ truth (.atom p)) ∧
      (∀ a c d, ProgRel M (.atomic a) c d ↔
        ∃ u v, Quotient.mk _ u = c ∧ Quotient.mk _ v = d ∧ rel (.atomic a) u v) } :=
  ⟨{ valuation := fun c p => ∃ u, Quotient.mk _ u = c ∧ u ∈ truth (.atom p)
     rel := fun a c d =>
       ∃ u v, Quotient.mk _ u = c ∧ Quotient.mk _ v = d ∧ rel (.atomic a) u v },
    fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

end Cslib.PDL

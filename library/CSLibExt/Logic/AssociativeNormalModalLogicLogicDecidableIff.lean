/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logic.AssociativeNormalModalLogicEffectiveEquivalence

/-!
# Decidability of an associative modal logic and its equational theory

Decidability on natural-number codes of formulas and equations, and the equivalence
`logicDecidable_iff` between decidability of an associative normal modal logic `L` and decidability
of the equational theory of its variety `V_L`.

A decision procedure for either side, composed with a computable translation from
`effectiveEquivalence_of_isAssociativeNormal`, decides the other side. The source states the
equivalence without proof; this proof is derived here.

## References

* [S. B. Knudstorp, *Diamonds and Dominoes: Impossibility Results for Associative Modal Logics*
  (Proposition 2.3, final sentence, p. 4 of arXiv:2506.16366v2)][knudstorp2026diamonds]. Published
  edition: The Journal of Symbolic Logic (2026), pp. 1–26,
  https://doi.org/10.1017/jsl.2026.10256 (not read; unverified).
-/

@[expose] public section

namespace AssociativeModalLogic.Wanted

/-- **Decidable logic.** Decidability means a total computable Boolean test on formula codes,
correct on all formulas; behavior on codes that do not encode formulas is immaterial. -/
def LogicDecidable (L : Set (Formula ℕ)) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧ ∀ φ, d (formulaCode φ) = true ↔ φ ∈ L

/-- **Decidable equational theory.** Decidability of the equational theory means a total computable
test on equation codes. -/
def EquationalTheoryDecidable (L : Set (Formula ℕ)) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧
    ∀ e, d (equationCode e) = true ↔ EquationalTheory L e

/-- **Decidability of an associative logic and of its equational theory.** An associative
normal modal logic `L` is decidable exactly when the equational theory of its variety `V_L` is
decidable, both on natural-number codes.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Proposition 2.3 (the final sentence), numbered as in
https://arxiv.org/abs/2506.16366v2. -/
public theorem logicDecidable_iff (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L) :
    LogicDecidable L ↔ EquationalTheoryDecidable L := by
  obtain ⟨f, g, hf, hg, hfCode, hgCode, hFormula, hEquation⟩ :=
    effectiveEquivalence_of_isAssociativeNormal L hL
  constructor
  · rintro ⟨d, hd, hdec⟩
    exact ⟨d ∘ g, hd.comp hg, fun e => by rw [Function.comp_apply, hgCode, hdec, hEquation]⟩
  · rintro ⟨d, hd, hdec⟩
    exact ⟨d ∘ f, hd.comp hf, fun φ => by rw [Function.comp_apply, hfCode, hdec, hFormula]⟩

end AssociativeModalLogic.Wanted

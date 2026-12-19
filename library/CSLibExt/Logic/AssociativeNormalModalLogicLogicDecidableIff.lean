/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logic.AssociativeNormalModalLogicAk2IsLeast
public import Mathlib.Computability.Partrec

/-!
# Decidability of an associative modal logic and its equational theory

Equations, structural natural-number codes for formulas and equations, decidability on codes, and
the equivalence `logicDecidable_iff` between decidability of an associative normal modal logic `L`
and decidability of the equational theory of its variety `V_L`.

The proof reduces formula membership to equational validity via the primitive recursive code map for
`φ ↦ (φ, ¬⊥)` and reduces equational validity to formula membership via the primitive recursive code
map for `(s, t) ↦ (s ↔ t)`, using algebraic completeness (`mem_iff_varietyValid`) and the Boolean
algebra characterization of equality by bi-implication. The source states the equivalence without
proof; this proof is derived here.

## References

* [S. B. Knudstorp, *Diamonds and Dominoes: Impossibility Results for Associative Modal Logics*
  (Proposition 2.3, final sentence, p. 4)][knudstorp2026diamonds]. Published edition: The Journal of
  Symbolic Logic (2026), pp. 1–26, https://doi.org/10.1017/jsl.2026.10256 (not read; unverified).
-/

@[expose] public section

namespace AssociativeModalLogic.Wanted

open Cslib.Logic.Modal (Proposition)

/-- **Equations.** An equation is a pair of terms in the Boolean-algebra-with-operator language.
Truth and meet are derived from falsehood, complement, and join. -/
abbrev Equation := Formula ℕ × Formula ℕ

/-- **Equational theory of the variety of a logic.** The equational theory of `V_L`, with both terms
evaluated under the same valuation. -/
def EquationalTheory (L : Set (Formula ℕ)) (e : Equation) : Prop :=
  ∀ (A : Type) [BooleanAlgebra A] (B : BooleanSemigroup A), InVariety L B →
    ∀ v : ℕ → A, algebraEval B v e.1 = algebraEval B v e.2

/-- **Formula codes.** A structural natural-number encoding of formulas, with distinct constructor
tags. -/
def formulaCode : Formula ℕ → ℕ
  | .atom n => Nat.pair 0 n
  | .false => Nat.pair 1 0
  | .not φ => Nat.pair 2 (formulaCode φ)
  | .or φ ψ => Nat.pair 3 (Nat.pair (formulaCode φ) (formulaCode ψ))
  | .triangle _ args => Nat.pair 4 (Nat.pair (formulaCode (args false))
      (formulaCode (args true)))

/-- **Equation codes.** Encode an equation by pairing the codes of its two terms. -/
def equationCode (e : Equation) : ℕ := Nat.pair (formulaCode e.1) (formulaCode e.2)

/-- **Decidable logic.** Decidability means a total computable Boolean test on formula codes,
correct on all formulas; behavior on codes that do not encode formulas is immaterial. -/
def LogicDecidable (L : Set (Formula ℕ)) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧ ∀ φ, d (formulaCode φ) = true ↔ φ ∈ L

/-- **Decidable equational theory.** Decidability of the equational theory means a total computable
test on equation codes. -/
def EquationalTheoryDecidable (L : Set (Formula ℕ)) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧
    ∀ e, d (equationCode e) = true ↔ EquationalTheory L e

-- Code-level constructors mirroring `Proposition.not`, `Proposition.or`, `Proposition.imp`,
-- `Proposition.and`, and `Proposition.iff`.
private def codeNot (a : ℕ) : ℕ := Nat.pair 2 a

private def codeOr (a b : ℕ) : ℕ := Nat.pair 3 (Nat.pair a b)

private def codeImp (a b : ℕ) : ℕ := codeOr (codeNot a) b

private def codeAnd (a b : ℕ) : ℕ := codeNot (codeOr (codeNot a) (codeNot b))

private def codeIff (a b : ℕ) : ℕ := codeAnd (codeImp a b) (codeImp b a)

-- Translate an equation code `(c₁, c₂)` to the code of the bi-implication of its two terms.
private def eqCodeToIffCode (c : ℕ) : ℕ := codeIff c.unpair.1 c.unpair.2

-- Translate a formula code `c` to the code of the equation `(φ, ¬⊥)`.
private def formulaCodeToTopEqCode (c : ℕ) : ℕ := Nat.pair c (formulaCode (.not .false))

private theorem primrec_eqCodeToIffCode : Primrec eqCodeToIffCode := by
  have hnot : Primrec codeNot := Primrec₂.natPair.comp (Primrec.const 2) Primrec.id
  have hor : Primrec₂ codeOr :=
    (Primrec₂.natPair.comp (Primrec.const 3)
      (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).to₂
  have himp : Primrec₂ codeImp :=
    hor.comp (hnot.comp Primrec.fst) Primrec.snd |>.to₂
  have hand : Primrec₂ codeAnd :=
    (hnot.comp (hor.comp (hnot.comp Primrec.fst) (hnot.comp Primrec.snd))).to₂
  have hiff : Primrec₂ codeIff :=
    (hand.comp (himp.comp Primrec.fst Primrec.snd) (himp.comp Primrec.snd Primrec.fst)).to₂
  exact hiff.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

private theorem primrec_formulaCodeToTopEqCode : Primrec formulaCodeToTopEqCode :=
  Primrec₂.natPair.comp Primrec.id (Primrec.const _)

-- In any Boolean semigroup, `s ↔ t` evaluates to `⊤` iff `s` and `t` have the same value.
private theorem algebraEval_iff_eq_top_iff {A : Type} [BooleanAlgebra A]
    (B : BooleanSemigroup A) (v : ℕ → A) (s t : Formula ℕ) :
    algebraEval B v (Proposition.iff s t) = ⊤ ↔ algebraEval B v s = algebraEval B v t := by
  change (((algebraEval B v s)ᶜ ⊔ algebraEval B v t)ᶜ ⊔
      ((algebraEval B v t)ᶜ ⊔ algebraEval B v s)ᶜ)ᶜ = ⊤ ↔
    algebraEval B v s = algebraEval B v t
  rw [compl_sup, compl_compl, compl_compl, inf_eq_top_iff, sup_comm (algebraEval B v s)ᶜ,
    sup_comm (algebraEval B v t)ᶜ, ← himp_eq, ← himp_eq, himp_eq_top_iff, himp_eq_top_iff,
    le_antisymm_iff]

/-- **Decidability of an associative logic and of its equational theory.** An associative
normal modal logic `L` is decidable exactly when the equational theory of its variety `V_L` is
decidable, both on natural-number codes.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Proposition 2.3 (the final sentence), numbered as in
https://arxiv.org/abs/2506.16366v2. -/
public theorem logicDecidable_iff (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L) :
    LogicDecidable L ↔ EquationalTheoryDecidable L := by
  constructor
  · rintro ⟨d, hd, hspec⟩
    refine ⟨fun c => d (eqCodeToIffCode c),
      hd.comp primrec_eqCodeToIffCode.to_comp, fun e => ?_⟩
    have hcode : eqCodeToIffCode (equationCode e) = formulaCode (Proposition.iff e.1 e.2) := by
      simp only [eqCodeToIffCode, equationCode, Nat.unpair_pair]
      rfl
    dsimp only
    rw [hcode, hspec, mem_iff_varietyValid L hL]
    refine forall₄_congr fun A _ B _ => forall_congr' fun v => ?_
    exact algebraEval_iff_eq_top_iff B v e.1 e.2
  · rintro ⟨d, hd, hspec⟩
    refine ⟨fun c => d (formulaCodeToTopEqCode c),
      hd.comp primrec_formulaCodeToTopEqCode.to_comp, fun φ => ?_⟩
    have hcode : formulaCodeToTopEqCode (formulaCode φ) = equationCode (φ, .not .false) := rfl
    dsimp only
    rw [hcode, hspec, mem_iff_varietyValid L hL]
    simp only [EquationalTheory, VarietyValid, AlgebraValid, algebraEval, compl_bot]

end AssociativeModalLogic.Wanted

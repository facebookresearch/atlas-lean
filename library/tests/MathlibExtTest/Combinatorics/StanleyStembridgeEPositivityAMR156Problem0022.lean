/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.StanleyStembridgeEPositivityAMR156Problem0022
import MathlibExt.Combinatorics.StanleyStembridge.Bicolored
import MathlibExt.Combinatorics.StanleyStembridge.Integrality
import MathlibExt.Combinatorics.StanleyStembridge.MayaModular
import MathlibExt.Combinatorics.StanleyStembridge.ModularChains
import MathlibExt.Combinatorics.StanleyStembridge.ShapeWeights
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite checks for matching probabilities, elementary coordinates, and rational Maya weights
-/

open StanleyStembridge.Maya StanleyStembridge.Bicolored MvPolynomial

-- Only the identity injection of `Fin 2` contains the specified single edge.
private theorem hits_one_edge {M : Fin 2 ↪ Fin 2} :
    hits {(0, 0)} M = 1 ↔ M = Function.Embedding.refl (Fin 2) := by
  have hf : Finset.univ.filter (fun i : Fin 2 => (i, M i) ∈ ({(0, 0)} : Finset (Fin 2 × Fin 2))) =
      if M 0 = 0 then {0} else ∅ := by
    ext i
    by_cases h : M 0 = 0 <;> fin_cases i <;> simp [h]
  rw [hits, hf]
  by_cases h : M 0 = 0
  · simp only [h, ↓reduceIte, Finset.card_singleton, true_iff]
    apply DFunLike.ext
    intro i
    fin_cases i
    · exact h
    · have hn : M 1 ≠ 0 := fun he => (by decide : (1 : Fin 2) ≠ 0) (M.injective (he.trans h.symm))
      change M 1 = 1
      omega
  · simp only [h, ↓reduceIte, Finset.card_empty, Nat.zero_ne_one, false_iff]
    exact fun he => h (by rw [he]; rfl)

example : matchingProbability ({(0, 0)} : Finset (Fin 2 × Fin 2)) 1 = 1 / 2 := by
  have hf : Finset.univ.filter (fun M : Fin 2 ↪ Fin 2 => hits {(0, 0)} M = 1) =
      {Function.Embedding.refl (Fin 2)} := Finset.ext fun M => by simp [hits_one_edge]
  rw [matchingProbability, hf, Finset.card_singleton, Fintype.card_embedding_eq]
  norm_num [Nat.descFactorial]

-- The adjacent generator has multiplier two; the unrestricted three-site weights split equally.
example : weight {0, 1} 2 * weight {0, 1, 2} 3 =
    (2 : ℚ) * weight {0, 1, 3} 2 * weight {0, 1, 2} 3 := by decide +kernel

example : mixedWeight {0, 2} 2 1 3 = -(1 / 4) ∧ mixedWeight {0, 2} 2 3 1 = 1 / 4 := by
  decide +kernel

-- Half an elementary basis element cannot be hidden in an integer polynomial.
example (f : MvPolynomial (Fin 1) ℤ) :
    map (Int.castRingHom ℚ) f ≠ ∑ p : Nat.Partition 1,
      C (1 / 2 : ℚ) * (p.parts.map (esymm (Fin 1) ℚ)).prod := by
  intro h
  obtain ⟨c, hc, _⟩ := exists_nat_esymm_expansion_of_rat f (fun _ => 1 / 2) (by intro; norm_num) h
  let p := Nat.Partition.indiscrete 1
  have he : (c p : ℚ) * 2 = 1 := (eq_div_iff (by decide)).mp (hc p)
  have hn : c p * 2 = 1 := by exact_mod_cast he
  omega

open StanleyStembridge

section FrozenStatement

open MathlibExt.Combinatorics.StanleyStembridgeEPositivityAMR156Problem0022Wanted

-- The four-vertex diamond has an incomparable middle pair. The promoted theorem applies to
-- its actual integer coloring polynomial, without an intermediate rational hypothesis.
example : IsEPositive (chromaticSymmetricPoly (incomparabilityGraph (Fin 2 × Fin 2))) := by
  apply stanleyStembridge_holds
  rintro ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨c₁,c₂⟩,⟨d₁,d₂⟩, ha,hb,hd,_,_⟩
  simp only [lt_iff_le_not_ge, Prod.le_def, Fin.le_def] at ha hb hd
  omega

-- The empty graph on no vertices has one empty coloring, contributing the constant one.
example : chromaticSymmetricPoly (incomparabilityGraph (Fin 0)) = 1 := by
  classical
  simp [chromaticSymmetricPoly]

end FrozenStatement

-- A stage change starts again in column one, rather than at the global entry index.
example : ∃ T : GrowthTableau 2, T.word = [1, 1] ∧
    GrowthTableau.run id 2 = Finsupp.single T 1 := by
  obtain ⟨T, hw, h₁⟩ := GrowthTableau.parabolic_stage GrowthTableau.empty 1
  obtain ⟨U, hu, h₂⟩ := GrowthTableau.parabolic_stage T 1
  refine ⟨U, ?_, ?_⟩
  · simpa [hw, GrowthTableau.empty] using hu
  · change GrowthTableau.omegaAt 1 (GrowthTableau.omegaAt 0 (Finsupp.single _ 1)) = _
    change GrowthTableau.omegaAt 0 (Finsupp.single _ 1) = _ at h₁
    rw [h₁]
    exact h₂

private def plateauFive : Hessenberg 5 where
  cut i := if i.val < 3 then 0 else 2
  mono i j hij := by change i.val ≤ j.val at hij; dsimp only; split_ifs <;> omega
  bound i := by split_ifs <;> omega

-- This nonparabolic cut has no elementary modular triple with itself as the middle term.
example {lo hi : Hessenberg 5} : ¬ Hessenberg.ModularTriple lo plateauFive hi := by
  intro ht
  cases ht with
  | neighboringInputs i j t _ _ hl hh =>
    have hi := hh.1
    have hj := hl.2.1
    simp only [plateauFive] at hi hj
    split_ifs at hi hj <;> omega
  | consecutiveCuts i a b hb _ hl hh =>
    have hp := hl.2.1
    have hL := hl.1
    have hH := hh.2.1
    by_cases h3 : i.val < 3
    · simp [plateauFive, h3] at hp
    · have hc : plateauFive.cut i = 2 := by simp [plateauFive, h3]
      rw [hc] at hp
      rcases (show i = 3 ∨ i = 4 by omega) with rfl | rfl
      · have hm := hi.mono (show (3 : Fin 5) ≤ 4 by decide)
        rw [← hh.2.2 4 (by decide)] at hm
        change hi.cut 3 ≤ 2 at hm
        omega
      · have hm := lo.mono (show (3 : Fin 5) ≤ 4 by decide)
        rw [hl.2.2 3 (by decide)] at hm
        change 2 ≤ lo.cut 4 at hm
        omega

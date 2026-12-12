/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.SICKrausCriterion

open Matrix PhyslibExt.QuantumInfo.SICKraus

namespace PhyslibExtTest.QuantumInfo.SICKrausCriterion

/-- The three cube roots of unity. -/
private noncomputable def phase : Fin 3 → ℂ :=
  ![1, ⟨-1 / 2, Real.sqrt 3 / 2⟩, ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩]

private lemma phase_norm (b : Fin 3) : Complex.normSq (phase b) = 1 := by
  fin_cases b <;> norm_num [phase, Complex.normSq_apply] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma same_row (b c : Fin 3) (ne : b ≠ c) :
    Complex.normSq (1 + star (phase b) * phase c) = 1 := by
  have sq : (Real.sqrt 3) ^ 4 = 9 := by
    calc _ = ((Real.sqrt 3) ^ 2) ^ 2 := by ring
         _ = 9 := by norm_num
  fin_cases b <;> fin_cases c <;> try contradiction
  all_goals
    norm_num [phase, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring_nf
    norm_num [sq]

/-- The nine Hesse vectors before division by their common norm. -/
private noncomputable def raw (a b : Fin 3) : Fin 3 → ℂ :=
  ![![0, 1, -phase b], ![-phase b, 0, 1], ![1, -phase b, 0]] a

private lemma energy (a b : Fin 3) : ∑ i, ‖raw a b i‖ ^ 2 = 2 := by
  fin_cases a <;> norm_num [raw, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, phase_norm]

private lemma raw_overlap (a b c e : Fin 3) (ne : (a, b) ≠ (c, e)) :
    Complex.normSq (∑ i, star (raw a b i) * raw c e i) = 1 := by
  fin_cases a <;> fin_cases c
  all_goals simp only [Fin.sum_univ_three, raw]
  all_goals first | simpa [add_comm] using same_row b e (by rintro rfl; exact ne rfl)
                  | simp [phase_norm]

/-- A normalized ket for each vector in the nine-line configuration. -/
private noncomputable def hesse (p : Fin 3 × Fin 3) : Ket (Fin 3) where
  vec i := raw p.1 p.2 i / (Real.sqrt 2 : ℂ)
  normalized' := by
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      div_pow, ← Finset.sum_div, energy, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma pair_overlap (p q : Fin 3 × Fin 3) (ne : p ≠ q) :
    ‖∑ i, star (hesse p i) * hesse q i‖ ^ 2 = 1 / 4 := by
  have e (i) : star (hesse p i) * hesse q i =
      (star (raw p.1 p.2 i) * raw q.1 q.2 i) / 2 := by
    change (starRingEnd ℂ) (_ / _) * (_ / _) = _
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm]
    congr 1; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp_rw [e]; rw [← Finset.sum_div, ← Complex.normSq_eq_norm_sq, Complex.normSq_div,
    raw_overlap _ _ _ _ ne]; norm_num

-- An actual complex SIC gives nine rank-one Kraus operators for the qutrit channel.
example : ∃ K : Fin 9 → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, (K i).rank = 1) ∧
    ∀ X, ∑ i, K i * X * (K i)ᴴ = (channel 3).map X := by
  apply (exists_rankOne_kraus_iff (d := 3) (by decide)).mpr
  let e := (finProdFinEquiv (m := 3) (n := 3)).symm
  refine ⟨fun i ↦ hesse (e i), fun i j hij ↦ ?_⟩
  convert pair_overlap (e i) (e j) (e.injective.ne hij) using 1; norm_num

-- The trace contribution is present on a diagonal matrix unit, absent on a coherence.
example : (channel 3).map (single 0 0 1) 2 2 = (1 / 4 : ℂ) ∧
    (channel 3).map (single 0 1 1) 0 1 = (1 / 4 : ℂ) := by
  norm_num [channel_apply, Matrix.single, Matrix.one_apply, Matrix.trace, Fin.sum_univ_three]

end PhyslibExtTest.QuantumInfo.SICKrausCriterion

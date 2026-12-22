/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.ChannelCapacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Quadratic distortion for a fair sign and a balanced binary report -/

namespace InformationTheory

open scoped BigOperators ENNReal

private abbrev SignBit := Fin 2

private theorem crossover_le_one {q : ℝ} (hq : q ≤ 1) : ENNReal.ofReal q ≤ 1 := by
  simpa using ENNReal.ofReal_le_ofReal hq

private noncomputable def signTable (q : ℝ) (hq : q ≤ 1) : PMF (SignBit × SignBit) :=
  bscJoint (ENNReal.ofReal q) (crossover_le_one hq) (PMF.uniformFintype SignBit)

private theorem fair_mass (x : SignBit) :
    ((PMF.uniformFintype SignBit) x).toReal = 1 / 2 := by
  norm_num [PMF.uniformFintype_apply, SignBit]

private theorem table_atom (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : SignBit) :
    ((signTable q hq1) (x, y)).toReal =
      (1 / 2 : ℝ) * (if y = x then 1 - q else q) := by
  rw [signTable, bscJoint_apply_uniform, ENNReal.toReal_mul]
  by_cases h : y = x
  · simp [h, ENNReal.toReal_sub_of_le (crossover_le_one hq1) ENNReal.one_ne_top,
      ENNReal.toReal_ofReal hq0]
  · simp [h, ENNReal.toReal_ofReal hq0]

private theorem table_information (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    finiteMutualInformation (signTable q hq1) = 1 - Real.binEntropy q / Real.log 2 := by
  simpa [signTable, ENNReal.toReal_ofReal hq0] using
    bsc_finiteMutualInformation_uniform (δ := ENNReal.ofReal q) (crossover_le_one hq1)

private theorem table_marginals (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (signTable q hq1).map Prod.fst = PMF.uniformFintype SignBit ∧
      (signTable q hq1).map Prod.snd = PMF.uniformFintype SignBit := by
  constructor
  · apply PMF.ext
    intro x
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ x)).mp
    rw [PMF.toReal_map_fst_apply, Fin.sum_univ_two, table_atom q hq0 hq1,
      table_atom q hq0 hq1, fair_mass]
    fin_cases x <;> norm_num <;> ring
  · apply PMF.ext
    intro y
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ y)).mp
    rw [PMF.toReal_map_snd_apply, Fin.sum_univ_two, table_atom q hq0 hq1,
      table_atom q hq0 hq1, fair_mass]
    fin_cases y <;> norm_num <;> ring

-- The equal row and column sums force the two off-diagonal masses to agree.
-- Crossovers greater than 1/2 are retained: a decoder may reverse the labels.
private theorem representation_of_fair_marginals (Q : PMF (SignBit × SignBit))
    (hx : Q.map Prod.fst = PMF.uniformFintype SignBit)
    (hy : Q.map Prod.snd = PMF.uniformFintype SignBit) :
    ∃ q : ℝ, ∃ hq : q ∈ Set.Icc (0 : ℝ) 1, Q = signTable q hq.2 := by
  have row (x : SignBit) : (Q (x, 0)).toReal + (Q (x, 1)).toReal = 1 / 2 := by
    have h := congrArg (fun m : PMF SignBit => (m x).toReal) hx
    change ((Q.map Prod.fst) x).toReal = ((PMF.uniformFintype SignBit) x).toReal at h
    rwa [PMF.toReal_map_fst_apply, Fin.sum_univ_two, fair_mass] at h
  have col (y : SignBit) : (Q (0, y)).toReal + (Q (1, y)).toReal = 1 / 2 := by
    have h := congrArg (fun m : PMF SignBit => (m y).toReal) hy
    change ((Q.map Prod.snd) y).toReal = ((PMF.uniformFintype SignBit) y).toReal at h
    rwa [PMF.toReal_map_snd_apply, Fin.sum_univ_two, fair_mass] at h
  let q := 2 * (Q (0, 1)).toReal
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    · dsimp only [q]
      linarith [row 0, ENNReal.toReal_nonneg (a := Q (0, 0))]
  refine ⟨q, hq, ?_⟩
  apply PMF.ext
  rintro ⟨x, y⟩
  apply (ENNReal.toReal_eq_toReal_iff' (Q.apply_ne_top _) (PMF.apply_ne_top _ _)).mp
  rw [table_atom q hq.1 hq.2]
  fin_cases x <;> fin_cases y <;> norm_num [q] <;> linarith [row 0, row 1, col 0]

private theorem table_loss (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z : SignBit → ℝ) :
    (∑ u : SignBit × SignBit, ((signTable q hq1) u).toReal *
      ((if u.1 = 0 then (1 : ℝ) else -1) - z u.2) ^ 2) =
      4 * q * (1 - q) +
        ((z 0 - (1 - 2 * q)) ^ 2 + (z 1 + (1 - 2 * q)) ^ 2) / 2 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, table_atom q hq0 hq1]
  norm_num; ring

-- On the lower half of the unit interval both entropy and q(1-q) increase.
-- Reflecting the crossover about 1/2 leaves both quantities unchanged.
private theorem distortion_order {p q : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (he : Real.binEntropy p ≤ Real.binEntropy q) :
    4 * p * (1 - p) ≤ 4 * q * (1 - q) := by
  have lower (v : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2)
      (h : Real.binEntropy p ≤ Real.binEntropy v) :
      4 * p * (1 - p) ≤ 4 * v * (1 - v) := by
    have hp' : p ∈ Set.Icc (0 : ℝ) (2 : ℝ)⁻¹ := ⟨hp0, by simpa [one_div] using hp⟩
    have hv' : v ∈ Set.Icc (0 : ℝ) (2 : ℝ)⁻¹ := ⟨hv0, by simpa [one_div] using hv⟩
    have hpv := (Real.binEntropy_strictMonoOn.le_iff_le hp' hv').mp h
    have hprod := mul_nonneg (sub_nonneg.mpr hpv) (show 0 ≤ 1 - p - v by linarith)
    nlinarith only [hprod]
  by_cases h : q ≤ 1 / 2
  · exact lower q hq.1 h he
  · have he' : Real.binEntropy p ≤ Real.binEntropy (1 - q) := by
      simpa only [Real.binEntropy_one_sub] using he
    have h' := lower (1 - q) (by linarith [hq.2]) (by linarith) he'
    nlinarith only [h']

/-- **Sharp squared distortion with a balanced binary report.**
A fair source takes values `+1` and `-1`. Its possibly randomized report has two equally likely
labels, and the decoder may assign any real reconstruction to each label. At a mutual information
budget of `1 - h₂(p)` bits, for `0 ≤ p ≤ 1/2`, the smallest expected squared error in this class
is `4p(1-p)`. A symmetric report attains the budget. For that report the excess loss is exactly
the average squared displacement of the two decoder values from `1-2p` and `-(1-2p)`.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.9, p. 546, asks for the rate–distortion function of a fair sign
with real reconstruction and gives the proposed parametric curve. The attaining binary report,
its decoder loss, and the converse within balanced binary reports are proved here. The
converse over arbitrary reports and an operational coding theorem are not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem balanced_sign_squared_distortion {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) :
    let fair := PMF.uniformFintype (Fin 2)
    let balanced := fun Q : PMF (Fin 2 × Fin 2) =>
      Q.map Prod.fst = fair ∧ Q.map Prod.snd = fair
    let loss := fun (Q : PMF (Fin 2 × Fin 2)) (z : Fin 2 → ℝ) =>
      ∑ u : Fin 2 × Fin 2, (Q u).toReal *
        ((if u.1 = 0 then (1 : ℝ) else -1) - z u.2) ^ 2
    let rate := 1 - Real.binEntropy p / Real.log 2
    (∀ Q, balanced Q → finiteMutualInformation Q ≤ rate →
      ∀ z, 4 * p * (1 - p) ≤ loss Q z) ∧
      ∃ Q, balanced Q ∧ finiteMutualInformation Q = rate ∧
        ∀ z, loss Q z = 4 * p * (1 - p) +
          ((z 0 - (1 - 2 * p)) ^ 2 + (z 1 + (1 - 2 * p)) ^ 2) / 2 := by
  intro fair balanced loss rate
  constructor
  · intro Q hQ hI z
    obtain ⟨q, hq, rfl⟩ := representation_of_fair_marginals Q hQ.1 hQ.2
    have hbits := table_information q hq.1 hq.2
    have hdiv : Real.binEntropy p / Real.log 2 ≤ Real.binEntropy q / Real.log 2 := by
      dsimp only [rate] at hI
      linarith only [hI, hbits]
    have hent := (div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)).mp hdiv
    have hmin := distortion_order hp0 hp hq hent
    have hl : loss (signTable q hq.2) z = 4 * q * (1 - q) +
        ((z 0 - (1 - 2 * q)) ^ 2 + (z 1 + (1 - 2 * q)) ^ 2) / 2 :=
      table_loss q hq.1 hq.2 z
    rw [hl]
    exact hmin.trans (le_add_of_nonneg_right (by positivity))
  · have hp1 : p ≤ 1 := by linarith
    exact ⟨signTable p hp1, table_marginals p hp0 hp1, table_information p hp0 hp1,
      table_loss p hp0 hp1⟩

end InformationTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.InformationMeasures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # The mutual-information gap at half agreement on three symbols -/

namespace InformationTheory

open MeasureTheory
open scoped BigOperators ENNReal

private abbrev T := Fin 3

private noncomputable def w (i j : T) : ℝ := if i = j then 1 / 2 else 1 / 4

private theorem wpos (i j : T) : 0 < w i j := by
  unfold w
  split <;> norm_num

private theorem wrow (i : T) : ∑ j, w i j = 1 := by
  fin_cases i <;> norm_num [Fin.sum_univ_three, w]

private noncomputable def reference (u : PMF T) : PMF (T × T) :=
  PMF.ofFintype (fun z => u z.1 * ENNReal.ofReal (w z.1 z.2)) (by
    have hrow (i : T) : (∑ j, ENNReal.ofReal (w i j)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (wpos i j).le), wrow]
      simp
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hrow, mul_one]
    simpa only [tsum_fintype] using u.tsum_coe)

private theorem ref_atom (u : PMF T) (i j : T) :
    (reference u (i,j)).toReal = (u i).toReal * w i j := by
  simp [reference, PMF.ofFintype_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (wpos i j).le]

private theorem log_mass_mul {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) :
    surprisal (a * b) = surprisal a + surprisal b := by
  by_cases h0 : a = 0
  · simp [h0, surprisal_zero]
  by_cases h1 : b = 0
  · simp [h1, surprisal_zero]
  have ar := ENNReal.toReal_ne_zero.mpr ⟨h0, ne_top_of_le_ne_top ENNReal.one_ne_top ha⟩
  have br := ENNReal.toReal_ne_zero.mpr ⟨h1, ne_top_of_le_ne_top ENNReal.one_ne_top hb⟩
  have nn (v : ℝ≥0∞) (hv : v ≤ 1) : 0 ≤ -Real.logb 2 v.toReal := by
    apply neg_nonneg.mpr
    apply Real.logb_nonpos one_lt_two ENNReal.toReal_nonneg
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hv
  rw [surprisal_of_ne_zero (mul_ne_zero h0 h1), surprisal_of_ne_zero h0,
    surprisal_of_ne_zero h1, ENNReal.toReal_mul, Real.logb_mul ar br, neg_add,
    ENNReal.ofReal_add (nn a ha) (nn b hb)]

private theorem row_score (i j : T) :
    surprisal (ENNReal.ofReal (w i j)) = ENNReal.ofReal (if i = j then 1 else 2 : ℝ) := by
  rw [surprisal_of_ne_zero (ENNReal.ofReal_pos.mpr (wpos i j)).ne',
    ENNReal.toReal_ofReal (wpos i j).le]
  apply congrArg ENNReal.ofReal
  by_cases h : i = j
  · rw [w, ite_eq_left h, ite_eq_left h, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    norm_num
  · rw [w, ite_eq_right h, ite_eq_right h, show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num,
      Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num

private theorem total_real {A : Type*} [Fintype A] (p : PMF A) :
    (∑ x, (p x).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x),
    ← tsum_fintype (L := .unconditional A), p.tsum_coe, ENNReal.toReal_one]

private theorem cross_reference (p : PMF (T × T))
    (hd : (∑ i : T, (p (i, i)).toReal) = 1 / 2) :
    crossEntropy p (reference (p.map Prod.fst)) =
      ENNReal.ofReal (shannonEntropy (p.map Prod.fst) + 3 / 2) := by
  classical
  let u := p.map Prod.fst
  have hs (z : T × T) : surprisal (reference u z) =
      surprisal (u z.1) + ENNReal.ofReal (if z.1 = z.2 then 1 else 2 : ℝ) := by
    change surprisal (u z.1 * ENNReal.ofReal (w z.1 z.2)) = _
    rw [log_mass_mul (u.coe_le_one _) (by
      apply ENNReal.ofReal_le_one.mpr
      unfold w
      split <;> norm_num), row_score]
  have first : (∑ z : T × T, p z * surprisal (u z.1)) = ENNReal.ofReal (shannonEntropy u) := by
    calc
      _ = ∑ i : T, (∑ j, p (i,j)) * surprisal (u i) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_mul]
      _ = crossEntropy u u := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (∑ j, p (i,j)) = u i by
          simpa only [tsum_fintype] using (PMF.map_fst_apply p i).symm]
      _ = _ := (crossEntropy_eq_shannonEntropy_iff u u).mpr rfl
  let c := fun z : T × T => if z.1 = z.2 then (1 : ℝ) else 2
  have hc (z) : 0 ≤ c z := by dsimp only [c]; split <;> norm_num
  have hcost : (∑ z : T × T, (p z).toReal * c z) = 3 / 2 := by
    have ht := total_real p
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, c] at ht hd ⊢
    linarith only [ht, hd]
  have second :
      (∑ z : T × T, p z * ENNReal.ofReal (c z)) = ENNReal.ofReal (3 / 2) := by
    rw [← hcost, ENNReal.ofReal_sum_of_nonneg
      (fun z _ => mul_nonneg ENNReal.toReal_nonneg (hc z))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top z)]
  change crossEntropy p (reference u) = _
  simp only [crossEntropy, hs, mul_add, Finset.sum_add_distrib]
  rw [first, second, ← ENNReal.ofReal_add (shannonEntropy_nonneg u) (by norm_num)]

private theorem column_formula (v : T → ℝ) (j : T) :
    (∑ i, v i * w i j) = (∑ i, v i) / 4 + v j / 4 := by
  have h (i : T) : v i * w i j = v i / 4 + (if i = j then v i / 4 else 0) := by
    by_cases he : i = j <;> simp [w, he] <;> ring
  simp_rw [h]
  simp [Finset.sum_add_distrib, Finset.sum_div]

private theorem ref_rigidity (p : PMF (T × T))
    (hy : p.map Prod.snd = PMF.uniformFintype T) :
    reference (p.map Prod.fst) = p ↔
      ∀ i j, (p (i,j)).toReal = if i = j then (1 / 6 : ℝ) else 1 / 12 := by
  let u := p.map Prod.fst
  constructor
  · intro he
    have ha (i j : T) : (p (i,j)).toReal = (u i).toReal * w i j := by
      simpa only [he, u] using ref_atom u i j
    have hm (j : T) : (u j).toReal = 1 / 3 := by
      have col : (∑ i, (p (i,j)).toReal) = 1 / 3 := by
        rw [← PMF.toReal_map_snd_apply, hy]
        norm_num [PMF.uniformFintype_apply, T]
      simp_rw [ha] at col
      rw [column_formula, total_real] at col
      linarith
    intro i j
    rw [ha, hm]
    by_cases h : i = j <;> norm_num [w, h]
  · intro ha
    have hm (i : T) : (u i).toReal = 1 / 3 := by
      change ((p.map Prod.fst) i).toReal = _
      rw [PMF.toReal_map_fst_apply, Fin.sum_univ_three, ha, ha, ha]
      fin_cases i <;> norm_num
    apply PMF.ext
    rintro ⟨i,j⟩
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (p.apply_ne_top _)).mp
    change (reference u (i,j)).toReal = _
    rw [ref_atom, hm, ha]
    by_cases h : i = j <;> norm_num [w, h]

/-- **The least ternary mutual information at half agreement has a unique joint law.**
Assume the second symbol is uniform on three values and the probability of agreement is one
half. Form the reference joint law `Q` from the actual first marginal by repeating its symbol
with probability `1/2` and choosing each other symbol with probability `1/4`. The information
exceeds `log₂ 3 - 3/2` bits by precisely `KL(p‖Q)/ln 2`. Equality forces joint mass `1/6`
at each agreement and `1/12` at each disagreement. The first marginal need not be assumed
uniform, and zero atoms are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.7, p. 546, asks for the best lower and upper information bounds
under these hypotheses. The lower extremum, exact divergence gap and equality classification
are proved here; the upper extremum is not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ternary_agreement_information_gap (p : PMF (Fin 3 × Fin 3))
    (hy : p.map Prod.snd = PMF.uniformFintype (Fin 3))
    (hd : (∑ i : Fin 3, (p (i, i)).toReal) = 1 / 2) :
    let B := Real.logb 2 3 - 3 / 2
    ∃ Q : PMF (Fin 3 × Fin 3),
      (∀ i j, Q (i,j) = (p.map Prod.fst) i *
        ENNReal.ofReal (if i = j then (1 / 2 : ℝ) else 1 / 4)) ∧
      B ≤ finiteMutualInformation p ∧
      ENNReal.ofReal (finiteMutualInformation p - B) =
        klDiv p.toMeasure Q.toMeasure / ENNReal.ofReal (Real.log 2) ∧
      (finiteMutualInformation p = B ↔
        ∀ i j, (p (i,j)).toReal = if i = j then (1 / 6 : ℝ) else 1 / 12) := by
  intro B
  let u := p.map Prod.fst
  let Q := reference u
  have hce : crossEntropy p Q = ENNReal.ofReal (shannonEntropy u + 3 / 2) :=
    cross_reference p hd
  have hn : 0 ≤ shannonEntropy u + 3 / 2 := by linarith [shannonEntropy_nonneg u]
  have hg := shannonEntropy_le_crossEntropy p Q
  rw [hce, ENNReal.ofReal_le_ofReal_iff hn] at hg
  have hY : shannonEntropy (p.map Prod.snd) = Real.logb 2 3 := by
    simpa using (shannonEntropy_eq_logb_card_iff (p.map Prod.snd)).mpr hy
  have hi : finiteMutualInformation p =
      shannonEntropy u + Real.logb 2 3 - shannonEntropy p := by
    rw [finiteMutualInformation_eq, hY]
  have hgap : finiteMutualInformation p - B = shannonEntropy u + 3 / 2 - shannonEntropy p := by
    dsimp only [B]
    linarith only [hi]
  refine ⟨Q, fun _ _ => rfl, ?_, ?_, ?_⟩
  · linarith only [hg, hgap]
  · have h := (crossEntropy_eq_shannonEntropy_add_klDiv p Q).symm.trans hce
    rw [hgap, ENNReal.ofReal_sub _ (shannonEntropy_nonneg p), ← h,
      ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  · rw [← ref_rigidity p hy]
    change finiteMutualInformation p = B ↔ Q = p
    rw [← crossEntropy_eq_shannonEntropy_iff p Q, hce,
      ENNReal.ofReal_eq_ofReal_iff hn (shannonEntropy_nonneg p)]
    constructor <;> intro h <;> linarith only [h, hgap]

end InformationTheory

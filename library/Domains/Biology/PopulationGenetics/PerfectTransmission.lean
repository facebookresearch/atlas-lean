/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.NeutralTransmissionModifier
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perfect transmission at a modifier equilibrium

Diagonal similarity gives a real symmetric matrix for each recombination fraction.
The order of these matrices gives both monotonicity and a lower bound in terms of
the variance of the relative marginal fitnesses.
-/

open scoped MatrixOrder ENNReal
open Matrix Finset
open MathlibExt.Biology.PopulationGenetics.Selection

namespace WantedExt.Biology.NeutralTransmissionModifierWanted

noncomputable section

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι]

private def radius (A : Matrix ι ι ℝ) := spectralRadius ℂ (A.map (algebraMap ℝ ℂ))

private lemma real_spectrum (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    spectrum ℂ (A.map (algebraMap ℝ ℂ)) = (algebraMap ℝ ℂ) '' spectrum ℝ A := by
  have mem (x : ℝ) : algebraMap ℝ ℂ x ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      x ∈ spectrum ℝ A := by
    rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly, charpoly_map,
      Polynomial.IsRoot, Polynomial.eval_map_apply, Polynomial.IsRoot]
    simp
  ext z
  constructor
  · intro hz
    have hc := h.map (algebraMap ℝ ℂ) (fun x => by simp)
    obtain ⟨x, _, rfl⟩ := hc.spectrum_eq_image_range ▸ hz
    exact ⟨x, (mem x).mp hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mem x).mpr hx

private lemma radius_bound [Nonempty ι] {A : Matrix ι ι ℝ} (h : A.PosSemidef) :
    ∃ t : ℝ, 0 ≤ t ∧ radius A = ENNReal.ofReal t ∧
      ∀ c : ℝ, t ≤ c ↔ A ≤ algebraMap ℝ (Matrix ι ι ℝ) c := by
  let f := h.isHermitian.eigenvalues
  obtain ⟨i, _, hi⟩ := univ.exists_max_image f univ_nonempty
  have hn (j : ι) : 0 ≤ f j := h.eigenvalues_nonneg j
  refine ⟨f i, hn i, ?_, ?_⟩
  · rw [radius, spectralRadius_eq_of_unital, real_spectrum A h.isHermitian,
      h.isHermitian.spectrum_real_eq_range_eigenvalues, iSup_image, iSup_range]
    have hnrm (j : ι) : (↑‖algebraMap ℝ ℂ (f j)‖₊ : ℝ≥0∞) = ENNReal.ofReal (f j) := by
      change (↑‖(f j : ℂ)‖₊ : ℝ≥0∞) = _
      rw [Complex.nnNorm_real]
      exact (Real.eNorm_eq_ofReal_abs _).trans (congrArg _ (abs_of_nonneg (hn j)))
    change (⨆ j, (↑‖algebraMap ℝ ℂ (f j)‖₊ : ℝ≥0∞)) = _
    simp_rw [hnrm]
    exact le_antisymm (iSup_le fun j => ENNReal.ofReal_le_ofReal (hi j (mem_univ j)))
      (le_iSup (fun j => ENNReal.ofReal (f j)) i)
  · intro c
    rw [le_algebraMap_iff_spectrum_le h.isHermitian.isSelfAdjoint,
      h.isHermitian.spectrum_real_eq_range_eigenvalues, Set.forall_mem_range]
    exact ⟨fun hc j => (hi j (mem_univ j)).trans hc, fun hc => hc i⟩

private lemma quadratic_bound {A : Matrix ι ι ℝ} (h : A.PosSemidef) {t : ℝ}
    (ht : A ≤ algebraMap ℝ (Matrix ι ι ℝ) t) (x : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ t * (x ⬝ᵥ (A *ᵥ x)) := by
  have hc : Commute (algebraMap ℝ (Matrix ι ι ℝ) t - A) A :=
    Commute.sub_left (Algebra.commutes t A) (Commute.refl A)
  have hp := (hc.mul_nonneg (sub_nonneg.mpr ht) h.nonneg).posSemidef.dotProduct_mulVec_nonneg x
  rw [star_trivial, ← mulVec_mulVec, sub_mulVec, Algebra.algebraMap_eq_smul_one,
    smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_mulVec x A (A *ᵥ x),
    ← mulVec_transpose, h.isHermitian.isSymm.eq] at hp
  exact sub_nonneg.mp hp

omit [DecidableEq ι] in
private lemma radius_mono [Nonempty ι] {A B : Matrix ι ι ℝ} (h : A.PosSemidef)
    (hab : A ≤ B) : radius A ≤ radius B := by
  classical
  obtain ⟨a, _, ha, ea⟩ := radius_bound h
  obtain ⟨b, _, hb, eb⟩ := radius_bound (h.nonneg.trans hab).posSemidef
  rw [ha, hb]
  exact ENNReal.ofReal_le_ofReal ((ea b).mpr (hab.trans ((eb b).mp le_rfl)))

private lemma radius_diagonal [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    radius (diagonal d) = ENNReal.ofReal (univ.sup' univ_nonempty d) := by
  obtain ⟨t, _, ht, h⟩ := radius_bound (posSemidef_diagonal_iff.mpr hd)
  rw [ht]
  congr 1
  apply eq_of_forall_ge_iff
  intro c
  rw [h, Matrix.le_iff, Matrix.algebraMap_eq_diagonal, diagonal_sub,
    posSemidef_diagonal_iff, sup'_le_iff]
  simp

private def weighted (x : ι → ℝ) (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => x i * W i j * x j

private lemma signed_psd {x d : ι → ℝ} {W : Matrix ι ι ℝ}
    (hs : ∀ i j, W i j = W j i) (hw : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, d i = ∑ j, W i j * (x j) ^ 2) {e : ℝ} (he : e ^ 2 = 1) :
    (diagonal d + e • weighted x W).PosSemidef := by
  have sym : (weighted x W).IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    exact IsSymm.ext fun i j => by simp only [weighted, of_apply, hs j i]; ring
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨(isHermitian_diagonal d).add (sym.smul (isSelfAdjoint_iff.mpr (star_trivial e))), ?_⟩
  intro y
  rw [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  have hdiag : y ⬝ᵥ (diagonal d *ᵥ y) = ∑ i, ∑ j, W i j * x j ^ 2 * y i ^ 2 := by
    unfold dotProduct
    apply sum_congr rfl
    intro i _
    rw [mulVec_diagonal, hd, ← sum_mul]
    ring
  have hswap : ∑ i, ∑ j, W i j * x i ^ 2 * y j ^ 2 =
      ∑ i, ∑ j, W i j * x j ^ 2 * y i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  have hp : 0 ≤ ∑ i, ∑ j, (W i j * x j ^ 2 * y i ^ 2 + W i j * x i ^ 2 * y j ^ 2 +
      2 * e * (y i * (weighted x W i j * y j))) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    have hh := mul_nonneg (hw i j) (sq_nonneg (x j * y i + e * x i * y j))
    simp only [add_sq, mul_pow, he] at hh
    simp only [weighted, of_apply]
    linarith only [hh]
  simp only [sum_add_distrib, ← mul_sum] at hp
  rw [hswap, ← hdiag] at hp
  change 0 ≤ _ + e * (∑ i, y i * ∑ j, weighted x W i j * y j)
  linarith only [hp]

private def symmForm (x d : ι → ℝ) (W : Matrix ι ι ℝ) (r : ℝ) : Matrix ι ι ℝ :=
  (1 - r) • diagonal d + r • weighted x W

private def family (Q : Matrix ι ι ℝ) (d : ι → ℝ) (r : ℝ) : Matrix ι ι ℝ :=
  ((1 - r) • (1 : Matrix ι ι ℝ) + r • Q) * diagonal d

private lemma family_radius {x d : ι → ℝ} {W Q : Matrix ι ι ℝ}
    (hx : ∀ i, 0 < x i) (hq : ∀ i j, Q i j * d j = x i ^ 2 * W i j) (r : ℝ) :
    radius (family Q d r) = radius (symmForm x d W r) := by
  let L := diagonal x
  let R := diagonal (fun i => (x i)⁻¹)
  have hr : L * R = 1 := by
    rw [diagonal_mul_diagonal]
    simp [fun i => (hx i).ne', diagonal_one]
  have hl : R * L = 1 := by
    rw [diagonal_mul_diagonal]
    simp [fun i => (hx i).ne', diagonal_one]
  have he : family Q d r * L = L * symmForm x d W r := by
    ext i j
    simp only [family, symmForm, L, mul_diagonal, diagonal_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, weighted, of_apply]
    rw [add_mul, mul_assoc r, hq]
    by_cases h : i = j
    · subst j
      simp
      ring
    · simp [h]
      ring
  have he' : family Q d r = L * (symmForm x d W r * R) := by
    rw [← Matrix.mul_assoc, ← he, Matrix.mul_assoc, hr, Matrix.mul_one]
  rw [he']
  let f : Matrix ι ι ℝ →+* Matrix ι ι ℂ := (algebraMap ℝ ℂ).mapMatrix
  change spectralRadius ℂ (f (L * (symmForm x d W r * R))) = spectralRadius ℂ (f (symmForm x d W r))
  rw [map_mul, Matrix.spectralRadius_mul_comm, ← map_mul, Matrix.mul_assoc, hl, Matrix.mul_one]

private lemma symmForm_psd {x d : ι → ℝ} {W : Matrix ι ι ℝ}
    (hs : ∀ i j, W i j = W j i) (hw : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, d i = ∑ j, W i j * (x j) ^ 2)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2)) : (symmForm x d W r).PosSemidef := by
  have h := signed_psd hs hw hd (e := 1) (by norm_num)
  rw [one_smul] at h
  have hD : (diagonal d).PosSemidef := posSemidef_diagonal_iff.mpr fun i => by
    rw [hd]
    exact sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _)
  have eq : symmForm x d W r =
      (1 - 2 * r) • diagonal d + r • (diagonal d + weighted x W) := by
    rw [symmForm, smul_add, ← add_assoc, ← add_smul, show 1 - 2 * r + r = 1 - r by ring]
  rw [eq]
  exact (hD.smul (show 0 ≤ 1 - 2 * r by linarith [hr.2])).add (h.smul hr.1)

private lemma symmForm_anti {x d : ι → ℝ} {W : Matrix ι ι ℝ}
    (hs : ∀ i j, W i j = W j i) (hw : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, d i = ∑ j, W i j * (x j) ^ 2) :
    Antitone (symmForm x d W) := by
  intro r s hrs
  have h := signed_psd hs hw hd (e := -1) (by norm_num)
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  rw [Matrix.le_iff]
  convert h.smul (sub_nonneg.mpr hrs) using 1
  rw [symmForm, symmForm, add_sub_add_comm, ← sub_smul, ← sub_smul, smul_sub,
    show 1 - r - (1 - s) = s - r by ring, ← neg_sub s r, neg_smul]
  exact (sub_eq_add_neg _ _).symm

private lemma symmForm_lower [Nonempty ι] {x d : ι → ℝ} {W : Matrix ι ι ℝ} {r : ℝ}
    (hd : ∀ i, d i = ∑ j, W i j * (x j) ^ 2) (hmean : ∑ i, x i ^ 2 * d i = 1)
    (h : (symmForm x d W r).PosSemidef) :
    ENNReal.ofReal (∑ i, x i ^ 2 * d i ^ 2) ≤ radius (symmForm x d W r) := by
  have hK : weighted x W *ᵥ x = diagonal d *ᵥ x := by
    funext i
    rw [mulVec_diagonal, hd, sum_mul]
    exact sum_congr rfl fun j _ => by simp only [weighted, of_apply]; ring
  have hx : symmForm x d W r *ᵥ x = diagonal d *ᵥ x := by
    rw [symmForm, add_mulVec, smul_mulVec, smul_mulVec, hK, ← add_smul,
      sub_add_cancel, one_smul]
  have h1 : x ⬝ᵥ (diagonal d *ᵥ x) = 1 := by
    rw [← hmean]
    exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  obtain ⟨t, _, ht, hb⟩ := radius_bound h
  have hk := quadratic_bound h ((hb t).mp le_rfl) x
  rw [hx, h1, mul_one] at hk
  rw [ht]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) hk
  exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

variable [Fintype μ] {m : NeutralModifierModel ι μ}

private lemma omega_eq (eq : ModifierEquilibrium m) (a : μ)
    (ht : ∀ i j b k, m.transmission a i j b k = if i = j then 1 else 0)
    (hr : ∀ i j b k, m.recombinedTransmission a i j b k = if i = j then 1 else 0) :
    omega m eq a = (1 - m.recombination) • (1 : Matrix ι ι ℝ) + m.recombination •
      Matrix.of (fun i j => selectedFrequencies eq.frequencies i * m.viability i j /
        modifierMarginalFitness m eq.frequencies j) := by
  ext i j
  let g (c : μ) (k : ι) := eq.frequencies c k *
    (m.viability j k / modifierMarginalFitness m eq.frequencies j)
  have hall : ∑ c, ∑ k, g c k = 1 := by
    rw [sum_comm]
    simp only [g, ← sum_mul, ← mul_div_assoc, ← sum_div]
    apply (div_eq_one_iff_eq (eq.marginal_pos j).ne').mpr
    rw [modifierMarginalFitness, marginalFitness_of_symm m.viability_symm]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have hi : ∑ c, g c i = selectedFrequencies eq.frequencies i * m.viability i j /
      modifierMarginalFitness m eq.frequencies j := by
    simp only [g, ← sum_mul, selectedFrequencies, m.viability_symm j i, mul_div_assoc]
  have hr' (c : μ) : (∑ k, g c k * (m.recombination * (if i = k then 1 else 0))) =
      g c i * m.recombination := by simp [mul_ite]
  simp only [omega, ht, hr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
    Matrix.one_apply, mul_add, sum_add_distrib]
  change (∑ c, ∑ k, g c k * _) + (∑ c, ∑ k, g c k * _) = _
  simp_rw [hr', ← sum_mul, hall, hi, one_mul]
  rw [mul_comm _ m.recombination]

omit [DecidableEq ι] in
private lemma relative_max [Nonempty ι] (f : ι → ℝ) {b : ℝ} (hb : 0 < b) :
    univ.sup' univ_nonempty f / b = univ.sup' univ_nonempty (fun i => f i / b) := by
  apply eq_of_forall_ge_iff
  intro c
  simp only [div_le_iff₀ hb, sup'_le_iff]

omit [DecidableEq ι] in
private lemma variance_eq (v f : ι → ℝ) {b : ℝ} (hb : 0 < b) (hv : ∑ i, v i = 1) :
    1 + (b ^ 2)⁻¹ * (∑ i, v i * (f i ^ 2 - b ^ 2)) = ∑ i, v i * (f i / b) ^ 2 := by
  calc
    _ = ∑ i, (v i + (b ^ 2)⁻¹ * (v i * (f i ^ 2 - b ^ 2))) := by
      rw [sum_add_distrib, hv, mul_sum]
    _ = _ := sum_congr rfl fun i _ => by field_simp; ring

omit [DecidableEq ι] in
private lemma strict_moment [Nonempty ι] {v d : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hs : ∑ i, v i = 1) (hm : ∑ i, v i * d i = 1)
    (hn : univ.sup' univ_nonempty d ≠ 1) : 1 < ∑ i, v i * d i ^ 2 := by
  obtain ⟨i, hi, hmax⟩ := univ.exists_mem_eq_sup' univ_nonempty d
  have hp : 0 < ∑ j, v j * (d j - 1) ^ 2 :=
    sum_pos' (fun j _ => mul_nonneg (hv j).le (sq_nonneg _))
      ⟨i, hi, mul_pos (hv i) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hmax ▸ hn)))⟩
  have h (j : ι) : v j * (d j - 1) ^ 2 = v j * d j ^ 2 - 2 * (v j * d j) + v j := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs, hm] at hp
  linarith

/-- At a neutral modifier equilibrium with positive marginal fitnesses and all selected
haplotypes present, suppose allele `a` transmits the selected haplotype perfectly, both
with and without recombination. The result covers a new allele with zero frequency
as well as a resident allele. Its matrix is $(1-r)I+rQ$ with $Q_{ij}=v_i w_{ij}/f_j$,
where $v$ gives the selected frequencies and $f$ the marginal fitnesses.

With frequencies and viabilities fixed, let $ρ(r)$ be the spectral radius after right
multiplication by the relative fitness diagonal. For $0 ≤ r ≤ 1/2$ it exceeds one if
selection potential $V$ is nonzero, is bounded below by one plus the variance of relative
marginal fitnesses, and is nonincreasing in $r$. At zero it equals $1+V$, the largest
relative marginal fitness. The variance is at most $V$.

Source: L. Altenberg and M. W. Feldman, *Selection, generalized transmission and the
evolution of modifier genes. I. The reduction principle*, Genetics 117 (1987), 559–572,
<https://doi.org/10.1093/genetics/117.3.559>, PMC1203230, p. 563 (14), p. 564, generic
assumptions, Case 1 and Result 2 (a)–(e) with Remarks (i) and (ii), p. 565, Case 2, and
Appendix, p. 571, proof of Result 2, (32) and (33), including the statements of Theorem
5.1, Corollary F.2, and Theorem 5.2 of S. Karlin, Evol. Biol. 14 (1982), 61–204,
as cited there (not read; unverified). -/
public theorem perfectTransmission_bounds [Nonempty ι] [Nonempty μ]
    (m : NeutralModifierModel ι μ) (eq : ModifierEquilibrium m) (a : μ)
    (hv : ∀ i, 0 < selectedFrequencies eq.frequencies i)
    (ht : ∀ i j b k, m.transmission a i j b k = if i = j then 1 else 0)
    (hr : ∀ i j b k, m.recombinedTransmission a i j b k = if i = j then 1 else 0) :
    let v := selectedFrequencies eq.frequencies
    let f := modifierMarginalFitness m eq.frequencies
    let b := modifierMeanFitness m eq.frequencies
    let Q := Matrix.of fun i j => v i * m.viability i j / f j
    let V := (externalLocalStability m eq a).val.selectionPotential
    let variance := (b ^ 2)⁻¹ * ∑ i, v i * (f i ^ 2 - b ^ 2)
    let ρ := fun r : ℝ => spectralRadius ℂ
      ((((1 - r) • (1 : Matrix ι ι ℝ) + r • Q) * fitnessDiagonal m eq).map (algebraMap ℝ ℂ))
    omega m eq a = (1 - m.recombination) • (1 : Matrix ι ι ℝ) + m.recombination • Q ∧
    (externalLocalStability m eq a).val.radius = ρ m.recombination ∧
    (V ≠ 0 → ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), 1 < ρ r) ∧
    (ρ 0 = ENNReal.ofReal (1 + V) ∧ 1 + V = univ.sup' univ_nonempty (fun i => f i / b)) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), ENNReal.ofReal (1 + variance) ≤ ρ r) ∧
    AntitoneOn ρ (Set.Icc 0 (1 / 2)) ∧ variance ≤ V := by
  intro v f b Q V variance ρ
  have homega := omega_eq eq a ht hr
  refine ⟨homega, ?_, ?_⟩
  · rw [(externalLocalStability m eq a).property.2.1,
      (externalLocalStability m eq a).property.1, homega]
  let d (i : ι) := f i / b
  let x (i : ι) := Real.sqrt (v i)
  let W := Matrix.of fun i j => m.viability i j / b
  have hb : 0 < b := eq.mean_pos
  have hf (i : ι) : 0 < f i := eq.marginal_pos i
  have hd (i : ι) : 0 ≤ d i := div_nonneg (hf i).le hb.le
  have hx (i : ι) : 0 < x i := Real.sqrt_pos.mpr (hv i)
  have hx2 (i : ι) : x i ^ 2 = v i := Real.sq_sqrt (hv i).le
  have hw (i j : ι) : 0 ≤ W i j := div_nonneg (m.viability_nonneg i j) hb.le
  have hsym (i j : ι) : W i j = W j i := congrArg (· / b) (m.viability_symm i j)
  have hq (i j : ι) : Q i j * d j = x i ^ 2 * W i j := by
    simp only [Q, d, W, of_apply, hx2]
    field_simp [(hf j).ne', hb.ne']
  have hrow (i : ι) : d i = ∑ j, W i j * x j ^ 2 := by
    rw [show d i = marginalFitness v m.viability i / b from rfl,
      marginalFitness_of_symm m.viability_symm, sum_div]
    exact sum_congr rfl fun j _ => by
      simp only [W, of_apply, hx2, div_mul_eq_mul_div]
  have hv1 : ∑ i, v i = 1 := by
    simp only [v, selectedFrequencies]
    rw [sum_comm, eq.frequencies_sum]
  have hm : ∑ i, v i * d i = 1 := by
    simp only [d, ← mul_div_assoc]
    exact sum_diploidSelect (p := v) (w := m.viability) hb.ne'
  have hV : 1 + V = univ.sup' univ_nonempty d := by
    rw [show V = univ.sup' univ_nonempty f / b - 1 from rfl,
      relative_max f hb, add_sub_cancel]
  have hvar : 1 + variance = ∑ i, v i * d i ^ 2 := variance_eq v f hb hv1
  have he (r : ℝ) : ρ r = radius (symmForm x d W r) := family_radius hx hq r
  have hl (r : ℝ) (hr' : r ∈ Set.Icc (0 : ℝ) (1 / 2)) :
      ENNReal.ofReal (1 + variance) ≤ ρ r := by
    rw [he, hvar]
    simpa only [hx2] using symmForm_lower hrow
      (by simpa only [hx2] using hm) (symmForm_psd hsym hw hrow hr')
  have hz : ρ 0 = ENNReal.ofReal (1 + V) := by
    rw [he, hV]
    simpa [symmForm] using radius_diagonal hd
  refine ⟨?_, ⟨hz, hV⟩, hl, ?_, ?_⟩
  · intro hn r hr'
    have hh : 1 < 1 + variance := by
      rw [hvar]
      exact strict_moment hv hv1 hm (by rw [← hV]; simpa using hn)
    apply lt_of_lt_of_le _ (hl r hr')
    rw [← ENNReal.ofReal_one, lt_iff_not_ge, ENNReal.ofReal_le_ofReal_iff zero_le_one]
    exact hh.not_ge
  · intro r _ s hs hrs
    rw [he, he]
    exact radius_mono (symmForm_psd hsym hw hrow hs) (symmForm_anti hsym hw hrow hrs)
  · have hp : 0 ≤ 1 + V := by
      rw [hV]
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact (hd i).trans (le_sup' d (mem_univ i))
    have h := hl 0 (by constructor <;> norm_num)
    rw [hz, ENNReal.ofReal_le_ofReal_iff hp] at h
    exact le_of_add_le_add_left h

end

end WantedExt.Biology.NeutralTransmissionModifierWanted

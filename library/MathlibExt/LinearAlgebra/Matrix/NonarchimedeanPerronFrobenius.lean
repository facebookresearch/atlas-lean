/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Nonarchimedean Perron–Frobenius theorem

For a square matrix `A` over a complete nonarchimedean normed field with
`‖A i j - 1‖ ≤ δ` for all `i, j`, where `0 ≤ δ < ‖(n : K)‖ ^ 2` with `n` the cardinality of the
index type, `Matrix.nonarchimedean_perron_frobenius` gives a simple dominant eigenvalue, a corresponding
eigenvector close to the all-ones vector, and convergence of the normalized matrix powers.

The proof is adapted from an upstream formalization of Robert Costa, Patrick Dynes, and
Clayton Petsche, *A p-adic Perron-Frobenius theorem* (2015), arXiv:1509.01702v2 (7 April 2016), Theorem 6.
The source is the `Main` module of the `PadicPerronFrobenius` development.
-/

open Filter Topology

namespace Matrix

universe u

private theorem mulVec_bound {K ι : Type*} [NormedField K] [IsUltrametricDist K] [Fintype ι]
    (A : Matrix ι ι K) {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ i j, ‖A i j‖ ≤ r) (v : ι → K) : ‖A *ᵥ v‖ ≤ r * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr (norm_nonneg v))).2
  intro i
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr (norm_nonneg v))
  intro j _
  rw [norm_mul]
  exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) hr

private theorem dotProduct_near_card {K ι : Type*} [NormedField K] [IsUltrametricDist K] [Fintype ι]
    {u v : ι → K} {δ r : ℝ}
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hδr : δ ≤ r)
    (hu : ∀ j, ‖u j - 1‖ ≤ δ)
    (hv : ∀ j, ‖v j - 1‖ ≤ r) (hr1 : r ≤ 1) :
    ‖u ⬝ᵥ v - (Fintype.card ι : K)‖ ≤ r := by
  have he : u ⬝ᵥ v - (Fintype.card ι : K) =
      ∑ j, ((u j - 1) * v j + (v j - 1)) := by
    simp only [dotProduct]
    rw [show (Fintype.card ι : K) = ∑ _ : ι, (1 : K) by simp]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr
  intro j _
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  refine max_le ?_ (hv j)
  rw [norm_mul]
  have hv1 : ‖v j‖ ≤ 1 := calc
    ‖v j‖ = ‖v j - 1 + 1‖ := by rw [sub_add_cancel]
    _ ≤ max ‖v j - 1‖ ‖(1 : K)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le ((hv j).trans hr1) norm_one.le
  exact (mul_le_mul (hu j) hv1 (norm_nonneg _) hδ).trans (by simpa using hδr)

private theorem real_parameters {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hsmall : δ < a ^ 2) :
    0 ≤ δ / a ∧ δ ≤ δ / a ∧ δ / a < a ∧ δ / a < 1 ∧
      0 ≤ δ / a ^ 2 ∧ δ / a ^ 2 < 1 ∧ δ / a ≤ δ / a ^ 2 := by
  have hr : 0 ≤ δ / a := div_nonneg hδ ha.le
  have hrδ : δ ≤ δ / a := (le_div_iff₀ ha).2 (mul_le_of_le_one_right hδ ha1)
  have hra : δ / a < a := (div_lt_iff₀ ha).2 (by simpa [pow_two] using hsmall)
  have hq : 0 ≤ δ / a ^ 2 := div_nonneg hδ (sq_nonneg a)
  refine ⟨hr, hrδ, hra, hra.trans_le ha1, hq, (div_lt_one (sq_pos_of_pos ha)).2 hsmall, ?_⟩
  exact div_le_div_of_nonneg_left hδ (sq_pos_of_pos ha)
    (by simpa only [pow_two] using mul_le_of_le_one_right ha.le ha1)

private theorem div_diff_bound {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖x / a - y / b‖ ≤
      max (‖x - y‖ / ‖a‖) (‖y‖ * ‖b - a‖ / (‖a‖ * ‖b‖)) := by
  have he : x / a - y / b = (x - y) / a + y * (b - a) / (a * b) := by
    field_simp [ha, hb]
    ring
  rw [he]
  simpa only [norm_div, norm_mul] using IsUltrametricDist.norm_add_le_max
    ((x - y) / a) (y * (b - a) / (a * b))

private theorem exists_eigenvector {K ι : Type*} [NormedField K] [IsUltrametricDist K] [Fintype ι]
    [CompleteSpace K] [Nonempty ι]
    (A : Matrix ι ι K) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : δ < ‖(Fintype.card ι : K)‖ ^ 2)
    (hA : ∀ i j, ‖A i j - 1‖ ≤ δ) :
    ∃ (lam : K) (x : ι → K), ‖lam‖ = ‖(Fintype.card ι : K)‖ ∧
      ‖lam - (Fintype.card ι : K)‖ ≤ δ / ‖(Fintype.card ι : K)‖ ∧
      x ≠ 0 ∧ A *ᵥ x = lam • x ∧
      (∀ i, ‖x i - 1‖ ≤ δ / ‖(Fintype.card ι : K)‖) := by
  classical
  let a : ℝ := ‖(Fintype.card ι : K)‖
  have ha : 0 < a := by
    have hne : a ≠ 0 := by
      intro h
      have : δ < 0 := by simpa [a, h] using hsmall
      exact (not_lt_of_ge hδ) this
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  have ha1 : a ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
  obtain ⟨hr, hδr, hra, hr1, hq, hq1, hrq⟩ := real_parameters hδ ha ha1 hsmall
  let r : ℝ := δ / a
  let q : NNReal := ⟨δ / a ^ 2, hq⟩
  -- Normalize by one fixed row on the closed ball around the all-ones vector.
  let o : ι := Classical.choice inferInstance
  let d : (ι → K) → K := fun v => (A *ᵥ v) o
  let f : (ι → K) → (ι → K) := fun v => (d v)⁻¹ • (A *ᵥ v)
  let s : Set (ι → K) := Metric.closedBall (fun _ => 1) r
  have mem_s (v : ι → K) : v ∈ s ↔ ∀ i, ‖v i - 1‖ ≤ r := by
    change dist v (fun _ => 1) ≤ r ↔ _
    rw [dist_pi_le_iff hr]
    simp only [dist_eq_norm, r]
  have vnorm {v : ι → K} (hv : v ∈ s) : ‖v‖ = 1 := by
    have hv' : ‖v - (fun _ : ι => (1 : K))‖ ≤ r :=
      (pi_norm_le_iff_of_nonneg hr).2 ((mem_s v).mp hv)
    have hone : ‖(fun _ : ι => (1 : K))‖ = 1 := norm_one
    have he := IsUltrametricDist.dist_eq_max_of_dist_ne_dist v (fun _ : ι => (1 : K)) 0
      (by simpa only [dist_zero_right, dist_eq_norm, sub_zero, hone] using (hv'.trans_lt hr1).ne)
    rwa [dist_zero_right, dist_zero_right, dist_eq_norm, hone, max_eq_right (hv'.trans hr1.le)] at he
  have dclose {v : ι → K} (hv : v ∈ s) : ‖d v - (Fintype.card ι : K)‖ ≤ r := by
    exact dotProduct_near_card hδ hr hδr (hA o) ((mem_s v).mp hv) hr1.le
  have dnorm {v : ι → K} (hv : v ∈ s) : ‖d v‖ = a := by
    change ‖d v‖ = ‖(Fintype.card ι : K)‖
    rw [← norm_neg (Fintype.card ι : K)]
    apply IsUltrametricDist.norm_eq_of_add_norm_lt_max
    rw [← sub_eq_add_neg, norm_neg]
    exact ((dclose hv).trans_lt hra).trans_le (le_max_right _ _)
  have dne {v : ι → K} (hv : v ∈ s) : d v ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [dnorm hv]; exact ha.ne')
  have Anorm (i j : ι) : ‖A i j‖ ≤ 1 := calc
    ‖A i j‖ = ‖A i j - 1 + 1‖ := by rw [sub_add_cancel]
    _ ≤ max ‖A i j - 1‖ ‖(1 : K)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le ((hA i j).trans (hδr.trans hr1.le)) norm_one.le
  have diffnorm (v : ι → K) (i : ι) :
      ‖(A *ᵥ v) i - d v‖ ≤ δ * ‖v‖ := by
    change ‖(A *ᵥ v) i - (A *ᵥ v) o‖ ≤ _
    let B : Matrix ι ι K := fun _ j => A o j
    change ‖(A *ᵥ v) i - (B *ᵥ v) i‖ ≤ _
    rw [← Pi.sub_apply, ← sub_mulVec]
    refine (norm_le_pi_norm _ i).trans (mulVec_bound _ hδ (fun j k => ?_) v)
    have h := dist_triangle_max (A j k) 1 (A o k)
    rw [dist_comm (1 : K), dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
    exact h.trans (max_le (hA j k) (hA o k))
  have fclose {v : ι → K} (hv : v ∈ s) (i : ι) :
      f v i - 1 = ((A *ᵥ v) i - d v) / d v := by
    dsimp [f]
    field_simp [dne hv]
  have maps : Set.MapsTo f s s := by
    intro v hv
    apply (mem_s _).2
    intro i
    rw [fclose hv, norm_div, dnorm hv]
    have h : ‖(A *ᵥ v) i - d v‖ ≤ δ := by simpa [vnorm hv] using diffnorm v i
    exact div_le_div_of_nonneg_right h ha.le
  have lip (v w : ι → K) (hv : v ∈ s) (hw : w ∈ s) :
      ‖f v - f w‖ ≤ (q : ℝ) * ‖v - w‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg _))).2
    intro i
    have hrepr : f v i - f w i =
        ((A *ᵥ v) i - d v) / d v - ((A *ᵥ w) i - d w) / d w := by
      rw [← fclose hv, ← fclose hw]
      ring
    change ‖f v i - f w i‖ ≤ _
    rw [hrepr]
    apply (div_diff_bound (dne hv) (dne hw)).trans
    rw [dnorm hv, dnorm hw]
    have hnum : ‖((A *ᵥ v) i - d v) - ((A *ᵥ w) i - d w)‖ ≤ δ * ‖v - w‖ := by
      convert diffnorm (v - w) i using 1
      simp only [d, Matrix.mulVec_sub, Pi.sub_apply]
      congr 1
      ring
    have hden : ‖d w - d v‖ ≤ ‖v - w‖ := by
      have hh := (norm_le_pi_norm (A *ᵥ (w - v)) o).trans
        (mulVec_bound A zero_le_one Anorm (w - v))
      simpa only [Matrix.mulVec_sub, Pi.sub_apply, one_mul, norm_sub_rev, d] using hh
    have hnumw : ‖(A *ᵥ w) i - d w‖ ≤ δ := by simpa [vnorm hw] using diffnorm w i
    refine max_le ?_ ?_
    · calc
        _ ≤ (δ * ‖v - w‖) / a := div_le_div_of_nonneg_right hnum ha.le
        _ = (δ / a) * ‖v - w‖ := by ring
        _ ≤ (q : ℝ) * ‖v - w‖ := mul_le_mul_of_nonneg_right hrq (norm_nonneg _)
    · calc
        _ ≤ (δ * ‖v - w‖) / (a * a) :=
          div_le_div_of_nonneg_right (mul_le_mul hnumw hden (norm_nonneg _) hδ)
            (mul_nonneg ha.le ha.le)
        _ = (q : ℝ) * ‖v - w‖ := by
          change (δ * ‖v - w‖) / (a * a) = (δ / a ^ 2) * ‖v - w‖
          ring
  have contr : ContractingWith q (maps.restrict f s s) := by
    refine ⟨hq1, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (f v.val) (f w.val) ≤ (q : ℝ) * dist v.val w.val
    simpa only [dist_eq_norm] using lip v.val w.val v.property w.property
  have hscomplete : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hsone : (fun _ : ι => (1 : K)) ∈ s := Metric.mem_closedBall_self hr
  obtain ⟨x, hx, hfix, _, _⟩ := contr.exists_fixedPoint' hscomplete maps hsone (edist_ne_top _ _)
  have hxe : A *ᵥ x = d x • x := by
    have h := congrArg (fun v : ι → K => d x • v) hfix
    simpa only [f, smul_smul, mul_inv_cancel₀ (dne hx), one_smul] using h
  refine ⟨d x, x, dnorm hx, dclose hx, ?_, hxe, (mem_s x).mp hx⟩
  intro hx0
  have := vnorm hx
  simp only [hx0, norm_zero, zero_ne_one] at this

private theorem exists_pair {K ι : Type*} [NormedField K] [IsUltrametricDist K] [Fintype ι]
    [CompleteSpace K] [Nonempty ι]
    (A : Matrix ι ι K) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : δ < ‖(Fintype.card ι : K)‖ ^ 2)
    (hA : ∀ i j, ‖A i j - 1‖ ≤ δ) :
    ∃ (lam : K) (x y : ι → K), ‖lam‖ = ‖(Fintype.card ι : K)‖ ∧
      ‖lam - (Fintype.card ι : K)‖ ≤ δ / ‖(Fintype.card ι : K)‖ ∧
      x ≠ 0 ∧ A *ᵥ x = lam • x ∧
      (∀ i, ‖x i - 1‖ ≤ δ / ‖(Fintype.card ι : K)‖) ∧
      Aᵀ *ᵥ y = lam • y ∧
      (∀ i, ‖y i - 1‖ ≤ δ / ‖(Fintype.card ι : K)‖) ∧
      ‖y ⬝ᵥ x‖ = ‖(Fintype.card ι : K)‖ := by
  obtain ⟨lam, x, hlam, hclose, hx0, hx, hxclose⟩ := exists_eigenvector A hδ hsmall hA
  obtain ⟨mu, y, _, _, _, hy, hyclose⟩ := exists_eigenvector Aᵀ hδ hsmall (fun i j => hA j i)
  have ha : 0 < ‖(Fintype.card ι : K)‖ := by
    by_contra h
    have hz : ‖(Fintype.card ι : K)‖ = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    rw [hz, pow_two, zero_mul] at hsmall
    exact (not_lt_of_ge hδ) hsmall
  obtain ⟨hr, _, hra, hr1, _, _, _⟩ := real_parameters hδ ha
    (IsUltrametricDist.norm_natCast_le_one K _) hsmall
  have ht : ‖y ⬝ᵥ x‖ = ‖(Fintype.card ι : K)‖ := by
    rw [← norm_neg (Fintype.card ι : K)]
    apply IsUltrametricDist.norm_eq_of_add_norm_lt_max
    rw [← sub_eq_add_neg, norm_neg]
    have hpair := dotProduct_near_card hr hr le_rfl hyclose hxclose hr1.le
    exact (hpair.trans_lt hra).trans_le (le_max_right _ _)
  have ht0 : y ⬝ᵥ x ≠ 0 := norm_ne_zero_iff.mp (ht.trans_ne ha.ne')
  have hmul : mu * (y ⬝ᵥ x) = lam * (y ⬝ᵥ x) := by
    simpa only [hy, hx, dotProduct_smul, dotProduct_comm x y, smul_eq_mul] using
      dotProduct_transpose_mulVec A x y
  have he : mu = lam := mul_right_cancel₀ ht0 hmul
  exact ⟨lam, x, y, hlam, hclose, hx0, hx, hxclose, he ▸ hy, hyclose, ht⟩

private theorem kernel_bound {K ι : Type*} [NormedField K] [IsUltrametricDist K] [Fintype ι]
    {A : Matrix ι ι K} {y : ι → K} {δ r : ℝ}
    (hr : 0 ≤ r) (hδr : δ ≤ r)
    (hA : ∀ i j, ‖A i j - 1‖ ≤ δ) (hy : ∀ j, ‖y j - 1‖ ≤ r)
    {v : ι → K} (hv : y ⬝ᵥ v = 0) : ‖A *ᵥ v‖ ≤ r * ‖v‖ := by
  let C : Matrix ι ι K := fun _ j => y j
  let B := A - C
  have hB : ∀ i j, ‖B i j‖ ≤ r := by
    intro i j
    have h := dist_triangle_max (A i j) 1 (y j)
    rw [dist_comm (1 : K), dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
    exact h.trans (max_le ((hA i j).trans hδr) (hy j))
  have he : B *ᵥ v = A *ᵥ v := by
    ext i
    rw [sub_mulVec]
    change (A *ᵥ v) i - (y ⬝ᵥ v) = (A *ᵥ v) i
    rw [hv, sub_zero]
  rw [← he]
  exact mulVec_bound B hr hB v

private theorem eigen_norm_bound {K ι : Type*} [NormedField K] [Fintype ι]
    {A : Matrix ι ι K} {v : ι → K} {mu : K} {r : ℝ}
    (hv : v ≠ 0) (he : A *ᵥ v = mu • v) (hb : ‖A *ᵥ v‖ ≤ r * ‖v‖) : ‖mu‖ ≤ r := by
  rw [he, norm_smul] at hb
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp hb

private theorem eigen_zero {K ι : Type*} [NormedField K] [Fintype ι]
    {A : Matrix ι ι K} {y : ι → K} {lam : K} {r : ℝ}
    (hrlam : r < ‖lam‖)
    (hc : ∀ v : ι → K, y ⬝ᵥ v = 0 → ‖A *ᵥ v‖ ≤ r * ‖v‖)
    {v : ι → K} (hv : y ⬝ᵥ v = 0) (he : A *ᵥ v = lam • v) : v = 0 := by
  by_contra h
  exact (not_le_of_gt hrlam) (eigen_norm_bound h he (hc v hv))

private theorem dominant {K ι : Type*} [NormedField K] [Fintype ι]
    {A : Matrix ι ι K} {y : ι → K} {lam : K} {r : ℝ}
    (hy : Aᵀ *ᵥ y = lam • y) (hrlam : r < ‖lam‖)
    (hc : ∀ v : ι → K, y ⬝ᵥ v = 0 → ‖A *ᵥ v‖ ≤ r * ‖v‖)
    {mu : K} (hmu : Module.End.HasEigenvalue A.mulVecLin mu) (hne : mu ≠ lam) : ‖mu‖ < ‖lam‖ := by
  obtain ⟨v, hv, hv0⟩ := hmu.exists_hasEigenvector
  have he : A *ᵥ v = mu • v := Module.End.mem_eigenspace_iff.mp hv
  have heq : (lam - mu) * (y ⬝ᵥ v) = 0 := by
    rw [sub_mul, sub_eq_zero]
    simpa only [hy, he, dotProduct_smul, dotProduct_comm v y, smul_eq_mul] using
      dotProduct_transpose_mulVec A v y
  have hyv : y ⬝ᵥ v = 0 := (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hne.symm)
  exact (eigen_norm_bound hv0 he (hc v hyv)).trans_lt hrlam

private theorem eigen_mem_span {K ι : Type*} [NormedField K] [Fintype ι]
    {A : Matrix ι ι K} {x y : ι → K} {lam : K} {r : ℝ}
    (hx : A *ᵥ x = lam • x) (ht : y ⬝ᵥ x ≠ 0) (hrlam : r < ‖lam‖)
    (hc : ∀ v : ι → K, y ⬝ᵥ v = 0 → ‖A *ᵥ v‖ ≤ r * ‖v‖)
    {v : ι → K} (hv : A *ᵥ v = lam • v) : v ∈ Submodule.span K {x} := by
  let c : K := (y ⬝ᵥ v) / (y ⬝ᵥ x)
  have hker : y ⬝ᵥ (v - c • x) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    dsimp [c]
    rw [div_mul_cancel₀ _ ht, sub_self]
  have he : A *ᵥ (v - c • x) = lam • (v - c • x) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv, hx, smul_sub, smul_comm c lam]
  have hz := eigen_zero hrlam hc hker he
  exact Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp hz).symm⟩

private theorem simple {K ι : Type*} [NormedField K] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι K} {x y : ι → K} {lam : K} {r : ℝ}
    (hx0 : x ≠ 0) (hx : A *ᵥ x = lam • x) (hy : Aᵀ *ᵥ y = lam • y)
    (ht : y ⬝ᵥ x ≠ 0) (hrlam : r < ‖lam‖)
    (hc : ∀ v : ι → K, y ⬝ᵥ v = 0 → ‖A *ᵥ v‖ ≤ r * ‖v‖) :
    A.charpoly.rootMultiplicity lam = 1 := by
  classical
  let T : Module.End K (ι → K) := A.mulVecLin - lam • 1
  have Tker (v : ι → K) : y ⬝ᵥ T v = 0 := by
    change y ⬝ᵥ (A *ᵥ v - lam • v) = 0
    rw [dotProduct_sub, ← dotProduct_transpose_mulVec, hy, dotProduct_smul,
      dotProduct_smul, dotProduct_comm v y, sub_self]
  have span_zero {v : ι → K} (hv : v ∈ Submodule.span K {x}) (hker : y ⬝ᵥ v = 0) : v = 0 := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [dotProduct_smul, smul_eq_mul] at hker
    rw [(mul_eq_zero.mp hker).resolve_right ht, zero_smul]
  -- A generalized eigenvector chain cannot enter the eigenline through the pairing kernel.
  have hstable : LinearMap.ker (T ^ (1 : ℕ)) = LinearMap.ker (T ^ (1 : ℕ).succ) := by
    rw [pow_one, Nat.succ_eq_add_one, one_add_one_eq_two, pow_two]
    refine le_antisymm ?_ ?_
    · rw [Module.End.mul_eq_comp]
      exact LinearMap.ker_le_ker_comp _ _
    · intro v hv
      have hp : T (T v) = 0 := by simpa only [LinearMap.mem_ker, mul_apply_eq_comp] using hv
      exact LinearMap.mem_ker.mpr
        (span_zero (eigen_mem_span hx ht hrlam hc (sub_eq_zero.mp hp)) (Tker v))
  have heq : Module.End.maxGenEigenspace A.mulVecLin lam = Submodule.span K {x} := by
    apply le_antisymm
    · intro v hv
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
      cases k with
      | zero =>
        have hv0 : v = 0 := hk
        exact hv0 ▸ Submodule.zero_mem _
      | succ k =>
        have hvk : v ∈ LinearMap.ker (T ^ (1 + k)) :=
          LinearMap.mem_ker.mpr (by simpa only [Nat.one_add] using hk)
        rw [← Module.End.ker_pow_constant hstable k, pow_one] at hvk
        exact eigen_mem_span hx ht hrlam hc (sub_eq_zero.mp (LinearMap.mem_ker.mp hvk))
    · apply Submodule.span_le.mpr
      intro v hv
      have he : v = x := Set.mem_singleton_iff.mp hv
      rw [he]
      exact Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.mpr (show A.mulVecLin x = lam • x from hx))
  rw [← Matrix.charpoly_mulVecLin, ← LinearMap.finrank_maxGenEigenspace_eq, heq]
  exact finrank_span_singleton hx0

private theorem projection_limit {K ι : Type*} [NormedField K] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι K} {x y : ι → K}
    {lam : K} {r : ℝ} (hr : 0 ≤ r)
    (hx : A *ᵥ x = lam • x) (hy : Aᵀ *ᵥ y = lam • y)
    (ht : y ⬝ᵥ x ≠ 0) (hrlam : r < ‖lam‖)
    (hc : ∀ v : ι → K, y ⬝ᵥ v = 0 → ‖A *ᵥ v‖ ≤ r * ‖v‖) :
    ∃ P : Matrix ι ι K,
      Tendsto (fun k : ℕ => (lam⁻¹ • A) ^ k) atTop (𝓝 P) ∧ P * P = P ∧
      LinearMap.range P.mulVecLin = Module.End.eigenspace A.mulVecLin lam := by
  let P : Matrix ι ι K := (y ⬝ᵥ x)⁻¹ • vecMulVec x y
  let B : Matrix ι ι K := lam⁻¹ • A
  let q : ℝ := r / ‖lam‖
  have hlam : 0 < ‖lam‖ := hr.trans_lt hrlam
  have hlam0 : lam ≠ 0 := norm_pos_iff.mp hlam
  have hq : 0 ≤ q := div_nonneg hr hlam.le
  have hq1 : q < 1 := (div_lt_one hlam).mpr hrlam
  have Pvec (v : ι → K) : P *ᵥ v = ((y ⬝ᵥ v) / (y ⬝ᵥ x)) • x := by
    simp only [P, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    congr 1
    exact (div_eq_inv_mul _ _).symm
  have Bbound (v : ι → K) (hv : y ⬝ᵥ v = 0) : ‖B *ᵥ v‖ ≤ q * ‖v‖ := by
    rw [show B = lam⁻¹ • A from rfl, smul_mulVec, norm_smul, norm_inv]
    calc
      _ ≤ ‖lam‖⁻¹ * (r * ‖v‖) := mul_le_mul_of_nonneg_left (hc v hv) (inv_nonneg.mpr hlam.le)
      _ = q * ‖v‖ := by dsimp [q]; ring
  have hyt : Module.End.HasEigenvector Bᵀ.toLin' 1 y := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => ht (by simp [h])⟩
    rw [toLin'_apply, show B = lam⁻¹ • A from rfl, transpose_smul, smul_mulVec, hy,
      smul_smul, inv_mul_cancel₀ hlam0]
  have Bpowdot (k : ℕ) (v : ι → K) : y ⬝ᵥ ((B ^ k) *ᵥ v) = y ⬝ᵥ v := by
    have hfix := hyt.pow_apply k
    rw [← toLin'_pow, toLin'_apply, ← transpose_pow, one_pow, one_smul] at hfix
    rw [← dotProduct_transpose_mulVec, hfix, dotProduct_comm v y]
  have Bpowbound (k : ℕ) (v : ι → K) (hv : y ⬝ᵥ v = 0) :
      ‖(B ^ k) *ᵥ v‖ ≤ q ^ k * ‖v‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec]
        calc
          _ ≤ q * ‖(B ^ k) *ᵥ v‖ := Bbound _ (by rw [Bpowdot, hv])
          _ ≤ q * (q ^ k * ‖v‖) := mul_le_mul_of_nonneg_left ih hq
          _ = q ^ (k + 1) * ‖v‖ := by rw [pow_succ']; ring
  have Px : P *ᵥ x = x := by rw [Pvec, div_self ht, one_smul]
  have PP : P * P = P := by
    dsimp only [P]
    rw [smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ ht, mul_one]
  have hxb : Module.End.HasEigenvector B.toLin' 1 x := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => ht (by simp [h])⟩
    rw [toLin'_apply, show B = lam⁻¹ • A from rfl, smul_mulVec, hx, smul_smul, inv_mul_cancel₀ hlam0]
  have BpowP (k : ℕ) (v : ι → K) : (B ^ k) *ᵥ (P *ᵥ v) = P *ᵥ v := by
    rw [Pvec, Matrix.mulVec_smul]
    congr 1
    simpa only [← toLin'_pow, toLin'_apply, one_pow, one_smul] using hxb.pow_apply k
  -- The error lies in the pairing kernel, where the normalized matrix is a contraction.
  have limvec (v : ι → K) : Tendsto (fun k : ℕ => (B ^ k) *ᵥ v) atTop (𝓝 (P *ᵥ v)) := by
    let w : ι → K := v - P *ᵥ v
    have hw : y ⬝ᵥ w = 0 := by
      dsimp [w]
      rw [dotProduct_sub, Pvec, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ht, sub_self]
    have herr (k : ℕ) : (B ^ k) *ᵥ v - P *ᵥ v = (B ^ k) *ᵥ w := by
      change (B ^ k) *ᵥ v - P *ᵥ v = (B ^ k) *ᵥ (v - P *ᵥ v)
      rw [Matrix.mulVec_sub, BpowP]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (g := fun k : ℕ => q ^ k * ‖w‖) (fun _ => norm_nonneg _)
    · intro k
      rw [herr]
      exact Bpowbound k w hw
    · simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const ‖w‖
  have limmat : Tendsto (fun k : ℕ => B ^ k) atTop (𝓝 P) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hl := (limvec (Pi.single j 1)).apply_nhds i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hl
  refine ⟨P, limmat, PP, ?_⟩
  apply le_antisymm
  · rintro v ⟨w, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change A *ᵥ (P *ᵥ w) = lam • (P *ᵥ w)
    rw [Pvec, Matrix.mulVec_smul, hx, smul_comm]
  · intro v hv
    have hv' : A *ᵥ v = lam • v := Module.End.mem_eigenspace_iff.mp hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (eigen_mem_span hx ht hrlam hc hv')
    refine ⟨c • x, ?_⟩
    change P *ᵥ (c • x) = c • x
    rw [Matrix.mulVec_smul, Px]

private theorem dominant_extension {K ι : Type*} [NormedField K] [IsUltrametricDist K] [Fintype ι]
    {L : Type*} [NormedField L] [NormedAlgebra K L]
    {A : Matrix ι ι K} {y : ι → K} {lam : K} {δ r : ℝ}
    (hr : 0 ≤ r) (hδr : δ ≤ r) (hrlam : r < ‖lam‖)
    (hA : ∀ i j, ‖A i j - 1‖ ≤ δ) (hy : ∀ j, ‖y j - 1‖ ≤ r)
    (hye : Aᵀ *ᵥ y = lam • y)
    {mu : L} (hmu : Module.End.HasEigenvalue (A.map (algebraMap K L)).mulVecLin mu)
    (hne : mu ≠ algebraMap K L lam) : ‖mu‖ < ‖lam‖ := by
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  let f : K →+* L := algebraMap K L
  have hAm : ∀ i j, ‖(A.map f) i j - 1‖ ≤ δ := by
    intro i j
    simpa only [Matrix.map_apply, ← map_one f, ← map_sub, f, norm_algebraMap'] using hA i j
  have hym : ∀ j, ‖(f ∘ y) j - 1‖ ≤ r := by
    intro j
    simpa only [Function.comp_apply, ← map_one f, ← map_sub, f, norm_algebraMap'] using hy j
  have hyme : (A.map f)ᵀ *ᵥ (f ∘ y) = f lam • (f ∘ y) := by
    ext i
    have he := congrArg f (congrFun hye i)
    simpa only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.map_mulVec, Matrix.transpose_map,
      Function.comp_apply] using he
  have hc : ∀ v : ι → L, (f ∘ y) ⬝ᵥ v = 0 → ‖(A.map f) *ᵥ v‖ ≤ r * ‖v‖ :=
    fun _ hv => kernel_bound hr hδr hAm hym hv
  have hh := dominant hyme (by simpa only [f, norm_algebraMap'] using hrlam) hc hmu hne
  simpa only [f, norm_algebraMap'] using hh

/-- Write `n` for the cardinality of the index type. Over a complete nonarchimedean normed field,
with the ultrametric norm, if `0 ≤ δ`, every entry of `A` is within distance `δ` of one and
`δ < ‖n‖ ^ 2`, then `A` has a simple eigenvalue of norm `‖n‖` that strictly
dominates every distinct eigenvalue over any normed field extension in the universe of `K`.
The eigenvalue lies within `δ / ‖n‖` of `n` in the base field, and a corresponding eigenvector has every
entry within that distance of one. The normalized powers converge to an idempotent with range the eigenspace. -/
public theorem nonarchimedean_perron_frobenius
    {K : Type u} {ι : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : δ < ‖(Fintype.card ι : K)‖ ^ 2) (hA : ∀ i j, ‖A i j - 1‖ ≤ δ) :
    ∃ lam : K,
      Module.End.HasEigenvalue A.mulVecLin lam ∧
      A.charpoly.rootMultiplicity lam = 1 ∧
      (∀ {L : Type u} [NormedField L] [NormedAlgebra K L] {mu : L},
        Module.End.HasEigenvalue (A.map (algebraMap K L)).mulVecLin mu →
          mu ≠ algebraMap K L lam → ‖mu‖ < ‖lam‖) ∧
      ‖lam‖ = ‖(Fintype.card ι : K)‖ ∧
      ‖lam - (Fintype.card ι : K)‖ ≤ δ / ‖(Fintype.card ι : K)‖ ∧
      (∃ x : ι → K, Module.End.HasEigenvector A.mulVecLin lam x ∧
        ∀ i, ‖x i - 1‖ ≤ δ / ‖(Fintype.card ι : K)‖) ∧
      ∃ P : Matrix ι ι K,
        Tendsto (fun k : ℕ => (lam⁻¹ • A) ^ k) atTop (𝓝 P) ∧
        P * P = P ∧
        LinearMap.range P.mulVecLin = Module.End.eigenspace A.mulVecLin lam := by
  have ha : 0 < ‖(Fintype.card ι : K)‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg (Fintype.card ι : K))
    simpa [hz] using hδ.trans_lt hsmall
  have hcard : 0 < Fintype.card ι := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ha
  let : Nonempty ι := Fintype.card_pos_iff.mp hcard
  obtain ⟨lam, x, y, hlam, hclose, hx0, hx, hxclose, hy, hyclose, ht⟩ :=
    exists_pair A hδ hsmall hA
  obtain ⟨hr, hδr, hra, _, _, _, _⟩ := real_parameters hδ ha
    (IsUltrametricDist.norm_natCast_le_one K _) hsmall
  have hrlam : δ / ‖(Fintype.card ι : K)‖ < ‖lam‖ := by rwa [hlam]
  have ht0 : y ⬝ᵥ x ≠ 0 := norm_ne_zero_iff.mp (ht.trans_ne ha.ne')
  have hc : ∀ v : ι → K, y ⬝ᵥ v = 0 →
      ‖A *ᵥ v‖ ≤ (δ / ‖(Fintype.card ι : K)‖) * ‖v‖ :=
    fun _ hv => kernel_bound hr hδr hA hyclose hv
  have hxe : Module.End.HasEigenvector A.mulVecLin lam x :=
    ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩
  refine ⟨lam, Module.End.hasEigenvalue_of_hasEigenvector hxe, simple hx0 hx hy ht0 hrlam hc, ?_,
    hlam, hclose, ⟨x, hxe, hxclose⟩, projection_limit hr hx hy ht0 hrlam hc⟩
  intro L _ _ mu hmu hne
  exact dominant_extension hr hδr hrlam hA hyclose hy hmu hne

end Matrix

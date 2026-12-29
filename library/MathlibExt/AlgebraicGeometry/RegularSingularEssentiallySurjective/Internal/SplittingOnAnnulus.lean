/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularConnections
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.Cutoffs
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.MatrixEntries
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.SplittingNearIdentity
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.SplittingOnConvex
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import MathlibExt.Analysis.Runge
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Gluing matrix functions across an annulus

A holomorphic, invertible matrix function `G` on the annulus `R < |z| < R + 5` satisfies `Φ = H F G`
on `R + 2 < |z| < R + 3`, with `Φ` holomorphic and invertible on `|z| < R + 3`, `F` holomorphic,
bounded and with bounded inverse on `|z| > R + 2`, and `H` a rational matrix that is holomorphic and
invertible there (`exists_annulus_gluing`). By Runge's theorem `G` is a factor near the identity,
which splits, times a rational matrix; the zeros of the determinant of the latter in the disc are
removed one at a time by dividing a combination of its rows by a linear factor.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open Polynomial Set Filter
open scoped Topology Matrix
open MathlibExt.Analysis.Complex.HartogsWanted
open MathlibExt.AlgebraicGeometry.RegularSingularConnections

variable {r : ℕ}

/-- Evaluation of a polynomial matrix. -/
private def evalMatrix (Q : Matrix (Fin r) (Fin r) ℂ[X]) (z : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (evalRingHom z).mapMatrix Q

private theorem evalMatrix_apply (Q : Matrix (Fin r) (Fin r) ℂ[X]) (z : ℂ) (i j : Fin r) :
    evalMatrix Q z i j = (Q i j).eval z := rfl

private theorem det_evalMatrix (Q : Matrix (Fin r) (Fin r) ℂ[X]) (z : ℂ) :
    (evalMatrix Q z).det = Q.det.eval z := ((evalRingHom z).map_det Q).symm

private theorem evalMatrix_mul (P Q : Matrix (Fin r) (Fin r) ℂ[X]) (z : ℂ) :
    evalMatrix (P * Q) z = evalMatrix P z * evalMatrix Q z := map_mul _ _ _

private theorem entriesAnalyticAt_evalMatrix (Q : Matrix (Fin r) (Fin r) ℂ[X]) (a : ℂ) :
    EntriesAnalyticAt (evalMatrix Q) a := fun i j => (Q i j).differentiable.analyticAt a

/-! ### Splitting with a rational matrix -/

/-- **Runge's theorem for matrices**, with a common denominator. -/
private theorem exists_rational_approx {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {G : ℂ → Matrix (Fin r) (Fin r) ℂ} (hG : ∀ z ∈ U, EntriesAnalyticAt G z)
    {ε : ℝ} (hε : 0 < ε) : ∃ (q : ℂ[X]) (Q : Matrix (Fin r) (Fin r) ℂ[X]), (∀ z ∈ K, q.eval z ≠ 0) ∧
      ∀ z ∈ K, ∀ i j, ‖(G z - (q.eval z)⁻¹ • evalMatrix Q z) i j‖ < ε := by
  choose p q hq hpq using fun x : Fin r × Fin r =>
    MathlibExt.Analysis.RungeWanted.ComplexAnalysis.runge K hK U hU hKU
      (fun z => G z x.1 x.2) (fun z hz => hG z hz x.1 x.2) ε hε
  refine ⟨∏ x, q x, Matrix.of fun i j => p (i, j) * ∏ x ∈ Finset.univ.erase (i, j), q x,
    fun z hz => ?_, fun z hz i j => ?_⟩
  · rw [eval_prod, Finset.prod_ne_zero_iff]
    exact fun x _ => hq x z hz
  · have e : (∏ x, q x).eval z =
        (q (i, j)).eval z * (∏ x ∈ Finset.univ.erase (i, j), q x).eval z := by
      rw [← eval_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ (i, j))]
    have h0 : (∏ x ∈ Finset.univ.erase (i, j), q x).eval z ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      exact fun x _ => hq x z hz
    have h1 := hpq (i, j) z hz
    have h2 := hq (i, j) z hz
    rw [Matrix.sub_apply, Matrix.smul_apply, evalMatrix_apply, Matrix.of_apply, e, eval_mul,
      smul_eq_mul]
    set E := (∏ x ∈ Finset.univ.erase (i, j), q x).eval z
    have e2 : ((q (i, j)).eval z * E)⁻¹ * ((p (i, j)).eval z * E) =
        (p (i, j)).eval z / (q (i, j)).eval z := by
      field_simp
    rw [e2]
    exact h1

/-- `F₁ Q = q F₂ G` on an annulus, with `F₁` holomorphic and invertible inside, `F₂` outside. -/
private theorem exists_annulus_splitting {R : ℝ} {G : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hG : ∀ z, R < ‖z‖ → ‖z‖ < R + 5 → ∀ i j, DifferentiableAt ℂ (fun w => G w i j) z)
    (hdet : ∀ z, R < ‖z‖ → ‖z‖ < R + 5 → (G z).det ≠ 0) :
    ∃ (q : ℂ[X]) (Q : Matrix (Fin r) (Fin r) ℂ[X]) (F₁ F₂ : ℂ → Matrix (Fin r) (Fin r) ℂ),
      (∀ z, R + 2 < ‖z‖ → ‖z‖ < R + 3 → q.eval z ≠ 0 ∧ Q.det.eval z ≠ 0) ∧
      (∀ i j, DifferentiableOn ℂ (fun z => F₁ z i j) (Metric.ball 0 (R + 3))) ∧
      (∀ i j, DifferentiableOn ℂ (fun z => F₂ z i j) {z | R + 2 < ‖z‖}) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (R + 3), (F₁ z).det ≠ 0) ∧
      (∀ z, R + 2 < ‖z‖ → (F₂ z).det ≠ 0) ∧
      (∃ C : ℝ, ∀ z i j, ‖F₂ z i j‖ ≤ C ∧ ‖(F₂ z)⁻¹ i j‖ ≤ C) ∧
      ∀ z, R + 2 < ‖z‖ → ‖z‖ < R + 3 → F₁ z * evalMatrix Q z = q.eval z • (F₂ z * G z) := by
  have hgt : ∀ a : ℝ, IsOpen {z : ℂ | a < ‖z‖} := fun a =>
    isOpen_lt continuous_const continuous_norm
  have hlt : ∀ a : ℝ, IsOpen {z : ℂ | ‖z‖ < a} := fun a =>
    isOpen_lt continuous_norm continuous_const
  have hge : ∀ a : ℝ, IsClosed {z : ℂ | a ≤ ‖z‖} := fun a =>
    isClosed_le continuous_const continuous_norm
  have hle : ∀ a : ℝ, IsClosed {z : ℂ | ‖z‖ ≤ a} := fun a =>
    isClosed_le continuous_norm continuous_const
  let A : Set ℂ := {z | R < ‖z‖} ∩ {z | ‖z‖ < R + 5}
  have hA : IsOpen A := (hgt _).inter (hlt _)
  let K : Set ℂ := {z | R + 1 ≤ ‖z‖} ∩ {z | ‖z‖ ≤ R + 4}
  have hKR : K ⊆ Metric.closedBall 0 (R + 4) := fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) (R + 4)).of_isClosed_subset ((hge _).inter (hle _)) hKR
  have hKA : K ⊆ A := fun z hz =>
    ⟨by change R < ‖z‖; linarith [show R + 1 ≤ ‖z‖ from hz.1],
      by change ‖z‖ < R + 5; linarith [show ‖z‖ ≤ R + 4 from hz.2]⟩
  let s : Set ℂ := {z | R + 2 ≤ ‖z‖} ∩ {z | ‖z‖ ≤ R + 3}
  have hsK : s ⊆ interior K := by
    refine Set.Subset.trans ?_ (interior_maximal (s := K)
      (t := {z | R + 1 < ‖z‖} ∩ {z | ‖z‖ < R + 4}) ?_ ((hgt _).inter (hlt _)))
    · intro z hz
      exact ⟨by change R + 1 < ‖z‖; linarith [show R + 2 ≤ ‖z‖ from hz.1],
        by change ‖z‖ < R + 4; linarith [show ‖z‖ ≤ R + 3 from hz.2]⟩
    · intro z hz
      exact ⟨(show R + 1 < ‖z‖ from hz.1).le, (show ‖z‖ < R + 4 from hz.2).le⟩
  let U₁ : Set ℂ := Metric.ball 0 (R + 3)
  let U₂ : Set ℂ := {z | R + 2 < ‖z‖}
  have hU₁ : IsOpen U₁ := Metric.isOpen_ball
  have hU₂ : IsOpen U₂ := hgt _
  have hU : ∀ z ∈ U₁ ∩ U₂, z ∈ s := fun z hz =>
    ⟨(show R + 2 < ‖z‖ from hz.2).le, (mem_ball_zero_iff.1 hz.1).le⟩
  have hUK : ∀ z ∈ U₁ ∩ U₂, z ∈ K := fun z hz => interior_subset (hsK (hU z hz))
  obtain ⟨κ, -, hκ, hκK, hκM, hκ1, -⟩ := exists_compact_cutoff hK ((hge _).inter (hle _)) hsK
  obtain ⟨χ₀, M, hχ₀, hχ₀K, hχ₀M, hχ₀1, hdχ₀⟩ :=
    exists_compact_cutoff (isCompact_closedBall (0 : ℂ) (R + 8 / 3))
      (Metric.isClosed_closedBall (x := (0 : ℂ)) (ε := R + 7 / 3))
      ((Metric.closedBall_subset_ball (by linarith)).trans Metric.ball_subset_interior_closedBall)
  let χ : ℂ → ℂ := fun z => 1 - χ₀ z
  have hχ : ContDiff ℝ 2 χ := contDiff_const.sub hχ₀
  have hχM : ∀ z, ‖χ z‖ ≤ max 2 M := fun z => by
    refine le_trans ((norm_sub_le _ _).trans ?_) (le_max_left _ _)
    rw [norm_one]
    linarith [hχ₀M z]
  have hdχM : ∀ z, ‖barDeriv χ z‖ ≤ max 2 M := fun z => by
    have e : barDeriv χ z = -barDeriv χ₀ z := by
      unfold barDeriv
      rw [fderiv_const_sub]
      simp only [neg_apply]
      ring
    rw [e, norm_neg]
    exact (hdχ₀ z).trans (le_max_right _ _)
  obtain ⟨ε, hε, hsplit⟩ := exists_splitting_near_one r hK hU₁ hU₂ hUK hχ
    (hκ.of_le (by norm_num)) hκK hχM hdχM hκM (fun z hz => hκ1 z (hU z hz))
    (fun z hz => by
      by_cases h : R + 2 < ‖z‖
      · exact Or.inl h
      · refine Or.inr ?_
        filter_upwards [(hlt (R + 7 / 3)).mem_nhds (by change ‖z‖ < R + 7 / 3; linarith)] with w hw
        have hw' : χ₀ w = 1 :=
          hχ₀1 w (mem_closedBall_zero_iff.2 (show ‖w‖ < R + 7 / 3 from hw).le)
        simp only [χ, hw', sub_self])
    (fun z hz => by
      by_cases h : ‖z‖ < R + 3
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · refine Or.inr ?_
        filter_upwards [(hgt (R + 8 / 3)).mem_nhds (by change R + 8 / 3 < ‖z‖; linarith)] with w hw
        have hw' : χ₀ w = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
          absurd (mem_closedBall_zero_iff.1 (hχ₀K hmem)) (not_le.2 hw)
        simp only [χ, hw', sub_zero])
  have hGan : ∀ z ∈ A, EntriesAnalyticAt G z := fun z hz =>
    entriesAnalyticAt_of_differentiableOn hA
      (fun i j w hw => (hG w hw.1 hw.2 i j).differentiableWithinAt) hz
  have hGc : ContinuousOn G K := fun z hz => ContinuousAt.continuousWithinAt
    (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hGan z (hKA hz) i j).continuousAt)
  have hGu : ∀ z ∈ K, IsUnit (G z) := fun z hz => (Matrix.isUnit_iff_isUnit_det (G z)).2
    (isUnit_iff_ne_zero.2 (hdet z (hKA hz).1 (hKA hz).2))
  obtain ⟨δ, hδ, hclose⟩ := exists_mul_inv_near_one hK hGc hGu hε
  obtain ⟨q, Q, hq, hQ⟩ := exists_rational_approx hK hA hKA hGan hδ
  let E : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z => (q.eval z)⁻¹ • evalMatrix Q z
  have hE := fun z (hz : z ∈ K) => hclose z hz (E z) fun i j => (hQ z hz i j).le
  obtain ⟨F₁, F₂, hF₁, hF₂, hd₁, hd₂, hF, hbd⟩ := hsplit G E (fun z hz => hGan z (hKA hz))
    (fun z hz => EntriesAnalyticAt.smul ((q.differentiable.analyticAt z).inv (hq z hz))
      (entriesAnalyticAt_evalMatrix Q z)) hE
  have hmem : ∀ z, R + 2 < ‖z‖ → ‖z‖ < R + 3 → z ∈ U₁ ∩ U₂ := fun z h1 h2 =>
    ⟨mem_ball_zero_iff.2 h2, h1⟩
  refine ⟨q, Q, F₁, F₂, fun z h1 h2 => ⟨hq z (hUK z (hmem z h1 h2)), fun h0 => ?_⟩, hF₁, hF₂, hd₁,
    hd₂, hbd, fun z h1 h2 => ?_⟩
  · refine (hE z (hUK z (hmem z h1 h2))).1 ?_
    change ((q.eval z)⁻¹ • evalMatrix Q z).det = 0
    rw [Matrix.det_smul, det_evalMatrix, h0, mul_zero]
  · have hz := hmem z h1 h2
    have hqz := hq z (hUK z hz)
    have hEQ : evalMatrix Q z = q.eval z • E z := by
      change _ = q.eval z • ((q.eval z)⁻¹ • evalMatrix Q z)
      rw [smul_smul, mul_inv_cancel₀ hqz, one_smul]
    rw [hEQ, Matrix.mul_smul, hF z hz]

/-! ### Clearing the zeros of a determinant -/

/-- A non-zero polynomial splits into factors with roots inside and outside a given set. -/
private theorem exists_mul_of_roots {q : ℂ[X]} (hq : q ≠ 0) (s : Set ℂ) :
    ∃ q₁ q₂ : ℂ[X], q = q₁ * q₂ ∧ (∀ z, q₁.eval z = 0 → z ∈ s ∧ q.eval z = 0) ∧
      ∀ z, q₂.eval z = 0 → z ∉ s := by
  classical
  let f : ℂ → ℂ[X] := fun a => X - C a
  have hroot : ∀ (m : Multiset ℂ) (z : ℂ), ((m.map f).prod).eval z = 0 → z ∈ m := by
    intro m z h
    rw [eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
    obtain ⟨a, ha, haz⟩ := h
    have : z = a := by simpa [f, sub_eq_zero] using haz
    rwa [this]
  have hsplit := (IsAlgClosed.splits q).eq_prod_roots
  have hprod : (q.roots.map f).prod =
      ((q.roots.filter (· ∈ s)).map f).prod * ((q.roots.filter fun a => ¬a ∈ s).map f).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
  have hlead : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
  refine ⟨((q.roots.filter (· ∈ s)).map f).prod,
    C q.leadingCoeff * ((q.roots.filter fun a => ¬a ∈ s).map f).prod, ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · conv_lhs => rw [hsplit]
    change _ * (q.roots.map f).prod = _
    rw [hprod]
    ring
  · obtain ⟨hz1, hz2⟩ := Multiset.mem_filter.1 (hroot _ z hz)
    exact ⟨hz2, (mem_roots hq).1 hz1⟩
  · rw [eval_mul, eval_C, mul_eq_zero, or_iff_right hlead] at hz
    exact (Multiset.mem_filter.1 (hroot _ z hz)).2

/-- One step: if `det N` vanishes at `z₀ ∈ D`, a row of `N` may be replaced so that the determinant
loses the factor `z - z₀`. -/
private theorem exists_clear_one {D : Set ℂ} (hD : IsOpen D) {N : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hN : ∀ i j, DifferentiableOn ℂ (fun z => N z i j) D) {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (h0 : (N z₀).det = 0) : ∃ (N₁ : ℂ → Matrix (Fin r) (Fin r) ℂ)
      (P₀ : Matrix (Fin r) (Fin r) ℂ[X]) (c : ℂ), c ≠ 0 ∧
        (∀ i j, DifferentiableOn ℂ (fun z => N₁ z i j) D) ∧
        (∀ z, (z - z₀) * (N₁ z).det = c * (N z).det) ∧ (∀ z, z ≠ z₀ → P₀.det.eval z ≠ 0) ∧
        ∀ z, (z - z₀) • N₁ z = evalMatrix P₀ z * N z := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  let g : ℂ → (Fin r → ℂ) := fun z => v ᵥ* N z
  let w : ℂ → (Fin r → ℂ) := dslope g z₀
  have hw : ∀ z, (z - z₀) • w z = v ᵥ* N z := fun z => by
    have h : (z - z₀) • dslope g z₀ z = g z - g z₀ := sub_smul_dslope g z₀ z
    have h' : g z₀ = 0 := hv
    rw [h', sub_zero] at h
    exact h
  have hgd : DifferentiableOn ℂ g D := by
    refine differentiableOn_pi.2 fun j => ?_
    change DifferentiableOn ℂ (fun z => ∑ k, v k * N z k j) D
    exact DifferentiableOn.fun_sum fun k _ => (hN k j).const_mul _
  have hwd : DifferentiableOn ℂ w D :=
    (Complex.differentiableOn_dslope (hD.mem_nhds hz₀)).2 hgd
  let N₁ : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z => (N z).updateRow i (w z)
  let P₀ : Matrix (Fin r) (Fin r) ℂ[X] :=
    ((X - C z₀) • (1 : Matrix (Fin r) (Fin r) ℂ[X])).updateRow i fun k => C (v k)
  have hP₀ : ∀ z, evalMatrix P₀ z = ((z - z₀) • (1 : Matrix (Fin r) (Fin r) ℂ)).updateRow i v := by
    intro z
    ext k l
    rw [evalMatrix_apply]
    simp only [P₀, Matrix.updateRow_apply]
    split_ifs with hk
    · exact eval_C
    · rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
  refine ⟨N₁, P₀, v i, hi, fun k j => ?_, fun z => ?_, fun z hz => ?_, fun z => ?_⟩
  · simp only [N₁, Matrix.updateRow_apply]
    split_ifs
    · exact differentiableOn_pi.1 hwd j
    · exact hN k j
  · rw [← Matrix.det_updateRow_smul, hw z, Matrix.vecMul_eq_sum, Matrix.det_updateRow_sum,
      smul_eq_mul]
  · have hzz : z - z₀ ≠ 0 := sub_ne_zero.2 hz
    rw [← det_evalMatrix, hP₀ z]
    set A : Matrix (Fin r) (Fin r) ℂ := (z - z₀) • 1 with hA
    have hsum : v = ∑ k, (v k * (z - z₀)⁻¹) • A k := by
      funext l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · rw [Pi.smul_apply, hA, Matrix.smul_apply, Matrix.one_apply_eq]
        simp only [smul_eq_mul, mul_one]
        rw [mul_assoc, inv_mul_cancel₀ hzz, mul_one]
      · intro k _ hkl
        rw [Pi.smul_apply, hA, Matrix.smul_apply, Matrix.one_apply_ne hkl, smul_zero, smul_zero]
      · exact fun h => absurd (Finset.mem_univ l) h
    conv_lhs => rw [hsum]
    rw [Matrix.det_updateRow_sum, hA, Matrix.det_smul, Matrix.det_one, mul_one, smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero hi (inv_ne_zero hzz)) (pow_ne_zero _ hzz)
  · rw [hP₀ z]
    ext k j
    rw [Matrix.smul_apply, Matrix.mul_apply]
    simp only [N₁, Matrix.updateRow_apply]
    split_ifs with hk
    · exact congrFun (hw z) j
    · rw [Finset.sum_eq_single k]
      · rw [Matrix.smul_apply, Matrix.one_apply_eq]
        simp
      · intro l _ hl
        rw [Matrix.smul_apply, Matrix.one_apply_ne hl.symm, smul_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ k) h

/-- **Clearing the zeros of a determinant.** -/
private theorem exists_clear_zeros {D : Set ℂ} (hD : IsOpen D) (n : ℕ) :
    ∀ (d : ℂ[X]) (N : ℂ → Matrix (Fin r) (Fin r) ℂ) (f : ℂ → ℂ), d ≠ 0 → d.natDegree = n →
      (∀ i j, DifferentiableOn ℂ (fun z => N z i j) D) → ContinuousOn f D →
      (∀ z ∈ D, f z ≠ 0) → (∀ z ∈ D, (N z).det = d.eval z * f z) →
      ∃ (N' : ℂ → Matrix (Fin r) (Fin r) ℂ) (p : ℂ[X]) (P : Matrix (Fin r) (Fin r) ℂ[X]),
        (∀ i j, DifferentiableOn ℂ (fun z => N' z i j) D) ∧ (∀ z ∈ D, (N' z).det ≠ 0) ∧
        (∀ z, p.eval z = 0 → z ∈ D ∧ d.eval z = 0) ∧ (∀ z, p.eval z ≠ 0 → P.det.eval z ≠ 0) ∧
        ∀ z ∈ D, p.eval z • N' z = evalMatrix P z * N z := by
  have hbase : ∀ (d : ℂ[X]) (N : ℂ → Matrix (Fin r) (Fin r) ℂ) (f : ℂ → ℂ),
      (∀ i j, DifferentiableOn ℂ (fun z => N z i j) D) → (∀ z ∈ D, f z ≠ 0) →
      (∀ z ∈ D, (N z).det = d.eval z * f z) → (∀ z ∈ D, d.eval z ≠ 0) →
      ∃ (N' : ℂ → Matrix (Fin r) (Fin r) ℂ) (p : ℂ[X]) (P : Matrix (Fin r) (Fin r) ℂ[X]),
        (∀ i j, DifferentiableOn ℂ (fun z => N' z i j) D) ∧ (∀ z ∈ D, (N' z).det ≠ 0) ∧
        (∀ z, p.eval z = 0 → z ∈ D ∧ d.eval z = 0) ∧ (∀ z, p.eval z ≠ 0 → P.det.eval z ≠ 0) ∧
        ∀ z ∈ D, p.eval z • N' z = evalMatrix P z * N z := by
    intro d N f hN hf hdet hd
    refine ⟨N, 1, 1, hN, fun z hz => ?_, fun z h => ?_, fun z _ => ?_, fun z _ => ?_⟩
    · rw [hdet z hz]
      exact mul_ne_zero (hd z hz) (hf z hz)
    · rw [eval_one] at h
      exact absurd h one_ne_zero
    · rw [Matrix.det_one, eval_one]
      exact one_ne_zero
    · have e : evalMatrix (1 : Matrix (Fin r) (Fin r) ℂ[X]) z = 1 := map_one _
      rw [e, eval_one, one_smul, one_mul]
  induction n with
  | zero =>
    intro d N f hd0 hdeg hN _ hf hdet
    refine hbase d N f hN hf hdet fun z _ => ?_
    rw [eq_C_of_natDegree_eq_zero hdeg, eval_C]
    intro h
    exact hd0 (by rw [eq_C_of_natDegree_eq_zero hdeg, h, C_0])
  | succ n ih =>
    intro d N f hd0 hdeg hN hfc hf hdet
    by_cases hroot : ∃ z₀ ∈ D, d.eval z₀ = 0
    · obtain ⟨z₀, hz₀, hdz₀⟩ := hroot
      obtain ⟨d', hd'⟩ := dvd_iff_isRoot.2 hdz₀
      have hd'0 : d' ≠ 0 := by
        rintro rfl
        exact hd0 (by rw [hd', mul_zero])
      have hdeg' : d'.natDegree = n := by
        rw [hd', natDegree_mul (X_sub_C_ne_zero z₀) hd'0, natDegree_X_sub_C] at hdeg
        omega
      have hdev : ∀ z, d.eval z = (z - z₀) * d'.eval z := fun z => by
        conv_lhs => rw [hd']
        rw [eval_mul, eval_sub, eval_X, eval_C]
      obtain ⟨N₁, P₀, c, hc, hN₁, hdet₁, hP₀, hrel⟩ := exists_clear_one hD hN hz₀ (by
        rw [hdet z₀ hz₀, hdz₀, zero_mul])
      have hoff : ∀ z ∈ D, z ≠ z₀ → (N₁ z).det = d'.eval z * (c * f z) := fun z hz hzz => by
        have h1 := hdet₁ z
        rw [hdet z hz, hdev z] at h1
        have h2 : z - z₀ ≠ 0 := sub_ne_zero.2 hzz
        refine mul_left_cancel₀ h2 (h1.trans ?_)
        ring
      have hall : ∀ z ∈ D, (N₁ z).det = d'.eval z * (c * f z) := fun z hz => by
        by_cases hzz : z = z₀
        · subst hzz
          have c1 : ContinuousAt (fun w => (N₁ w).det) z :=
            (DifferentiableAt.matrix_det fun i j =>
              (hN₁ i j).differentiableAt (hD.mem_nhds hz)).continuousAt
          have c2 : ContinuousAt (fun w => d'.eval w * (c * f w)) z :=
            d'.continuous.continuousAt.mul
              (continuousAt_const.mul (hfc.continuousAt (hD.mem_nhds hz)))
          have hev : (fun w => (N₁ w).det) =ᶠ[𝓝[≠] z] fun w => d'.eval w * (c * f w) := by
            filter_upwards [nhdsWithin_le_nhds (hD.mem_nhds hz), self_mem_nhdsWithin] with w hw hwz
            exact hoff w hw hwz
          exact tendsto_nhds_unique
            ((c1.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
            (c2.tendsto.mono_left nhdsWithin_le_nhds)
        · exact hoff z hz hzz
      obtain ⟨N', p, P, hN', hN'd, hp, hP, hpP⟩ := ih d' N₁ (fun z => c * f z) hd'0 hdeg' hN₁
        (continuousOn_const.mul hfc) (fun z hz => mul_ne_zero hc (hf z hz)) hall
      refine ⟨N', p * (X - C z₀), P * P₀, hN', hN'd, fun z h => ?_, fun z h => ?_, fun z hz => ?_⟩
      · rw [eval_mul, mul_eq_zero] at h
        rcases h with h | h
        · obtain ⟨h1, h2⟩ := hp z h
          exact ⟨h1, by rw [hdev z, h2, mul_zero]⟩
        · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h
          rw [h]
          exact ⟨hz₀, hdz₀⟩
      · rw [eval_mul, mul_ne_zero_iff, eval_sub, eval_X, eval_C] at h
        rw [Matrix.det_mul, eval_mul]
        exact mul_ne_zero (hP z h.1) (hP₀ z (sub_ne_zero.1 h.2))
      · rw [evalMatrix_mul, mul_assoc, ← hrel z, Matrix.mul_smul, ← hpP z hz, smul_smul, eval_mul,
          eval_sub, eval_X, eval_C, mul_comm]
    · exact hbase d N f hN hf hdet fun z hz h => hroot ⟨z, hz, h⟩

/-! ### Gluing -/

private theorem eval_div_algebraMap (n d : ℂ[X]) {z : ℂ} (hd : d.eval z ≠ 0) :
    RatFunc.eval (RingHom.id ℂ) z (algebraMap ℂ[X] RationalFunctions n /
      algebraMap ℂ[X] RationalFunctions d) = n.eval z / d.eval z := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd eval_zero
  have hdK : algebraMap ℂ[X] RationalFunctions d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] RationalFunctions)).2 hd0
  set f := algebraMap ℂ[X] RationalFunctions n /
    algebraMap ℂ[X] RationalFunctions d with hf
  have h1 : f.denom.eval₂ (RingHom.id ℂ) z ≠ 0 := by
    rw [eval₂_id]
    exact fun h => hd (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd n d) h)
  have h2 : (algebraMap ℂ[X] RationalFunctions d).denom.eval₂ (RingHom.id ℂ) z ≠ 0 := by
    rw [RatFunc.denom_algebraMap]
    simp
  have key := RatFunc.eval_mul (RingHom.id ℂ) z h1 h2
  rw [hf, div_mul_cancel₀ _ hdK, RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at key
  simp only [Algebra.algebraMap_self, RingHom.id_apply, eval₂_id] at key
  rw [eq_div_iff hd]
  exact key.symm

/-- Gluing across an annulus: `Φ = H F G` there, with `H` rational and `F` bounded outside. -/
theorem exists_annulus_gluing {R : ℝ} (hR : 0 < R) {G : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hG : ∀ z, R < ‖z‖ → ‖z‖ < R + 5 → ∀ i j, DifferentiableAt ℂ (fun w => G w i j) z)
    (hdet : ∀ z, R < ‖z‖ → ‖z‖ < R + 5 → (G z).det ≠ 0) :
    ∃ (Φ F : ℂ → Matrix (Fin r) (Fin r) ℂ) (H : Matrix (Fin r) (Fin r) RationalFunctions) (C : ℝ),
      IsUnit H.det ∧
      (∀ i j, DifferentiableOn ℂ (fun z => Φ z i j) (Metric.ball 0 (R + 3))) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (R + 3), (Φ z).det ≠ 0) ∧
      (∀ i j, DifferentiableOn ℂ (fun z => F z i j) {z | R + 2 < ‖z‖}) ∧
      (∀ z, R + 2 < ‖z‖ → (F z).det ≠ 0) ∧ (∀ z i j, ‖F z i j‖ ≤ C ∧ ‖(F z)⁻¹ i j‖ ≤ C) ∧
      (∀ i j, DifferentiableOn ℂ (fun z => evaluated H z i j) {z | R + 2 < ‖z‖}) ∧
      (∀ z, R + 2 < ‖z‖ → (evaluated H z).det ≠ 0) ∧
      ∀ z, R + 2 < ‖z‖ → ‖z‖ < R + 3 → Φ z = evaluated H z * F z * G z := by
  obtain ⟨q, Q, F₁, F, hq, hF₁, hF, hd₁, hd, ⟨C, hC⟩, hrel⟩ := exists_annulus_splitting hG hdet
  let D : Set ℂ := Metric.ball 0 (R + 3)
  let E : Set ℂ := {z | R + 2 < ‖z‖}
  have hDo : IsOpen D := Metric.isOpen_ball
  have hEo : IsOpen E := isOpen_lt continuous_const continuous_norm
  have hDE : ∀ z ∈ D, z ∈ E → q.eval z ≠ 0 ∧ Q.det.eval z ≠ 0 := fun z hzD hzE =>
    hq z hzE (mem_ball_zero_iff.1 hzD)
  -- the polynomials are non-zero: they do not vanish at a point of the annulus
  let z₁ : ℂ := ((R + 5 / 2 : ℝ) : ℂ)
  have hz₁ : ‖z₁‖ = R + 5 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hz₁E : z₁ ∈ E := show R + 2 < ‖z₁‖ by rw [hz₁]; linarith
  have hz₁q := hDE z₁ (mem_ball_zero_iff.2 (by rw [hz₁]; linarith)) hz₁E
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hz₁q.1 eval_zero
  have hQ0 : Q.det ≠ 0 := fun h => hz₁q.2 (by rw [h, eval_zero])
  let N : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z => F₁ z * evalMatrix Q z
  have hNd : ∀ i j, DifferentiableOn ℂ (fun z => N z i j) D := fun i j => by
    simp only [N, Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun k _ => (hF₁ i k).mul (Q k j).differentiable.differentiableOn
  obtain ⟨N', p, P, hN', hN'd, hp, hP, hpP⟩ := exists_clear_zeros hDo _ Q.det N
    (fun z => (F₁ z).det) hQ0 rfl hNd
    (fun z hz => (DifferentiableAt.matrix_det fun i j =>
      (hF₁ i j).differentiableAt (hDo.mem_nhds hz)).continuousAt.continuousWithinAt) hd₁
    (fun z _ => by
      simp only [N]
      rw [Matrix.det_mul, det_evalMatrix, mul_comm])
  obtain ⟨q₁, q₂, hq₁₂, hq₁, hq₂⟩ := exists_mul_of_roots hq0 D
  have hqe : ∀ z, q.eval z = q₁.eval z * q₂.eval z := fun z => by rw [hq₁₂, eval_mul]
  have hq₂D : ∀ z ∈ D, q₂.eval z ≠ 0 := fun z hz h => hq₂ z h hz
  have hq₁E : ∀ z ∈ E, q₁.eval z ≠ 0 := fun z hz h => (hDE z (hq₁ z h).1 hz).1 (hq₁ z h).2
  have hpE : ∀ z ∈ E, p.eval z ≠ 0 := fun z hz h => (hDE z (hp z h).1 hz).2 (hp z h).2
  let H : Matrix (Fin r) (Fin r) RationalFunctions := Matrix.of fun i j =>
    algebraMap ℂ[X] RationalFunctions (q₁ * P i j) / algebraMap ℂ[X] RationalFunctions p
  have hinjK : Function.Injective (algebraMap ℂ[X] RationalFunctions) :=
    IsFractionRing.injective ℂ[X] RationalFunctions
  have hHdet : IsUnit H.det := by
    have hp0 : p ≠ 0 := fun h => hpE z₁ hz₁E (by rw [h, eval_zero])
    have hq₁0 : q₁ ≠ 0 := fun h => hq₁E z₁ hz₁E (by rw [h, eval_zero])
    have hP0 : P.det ≠ 0 := fun h => hP z₁ (hpE z₁ hz₁E) (by rw [h, eval_zero])
    have e : H = (algebraMap ℂ[X] RationalFunctions q₁ / algebraMap ℂ[X] RationalFunctions p) •
        (algebraMap ℂ[X] RationalFunctions).mapMatrix P := by
      ext i j
      rw [Matrix.smul_apply]
      simp only [H, Matrix.of_apply, map_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
        smul_eq_mul]
      ring
    rw [e, Matrix.det_smul, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (div_ne_zero
      ((map_ne_zero_iff _ hinjK).2 hq₁0) ((map_ne_zero_iff _ hinjK).2 hp0)))
      ((map_ne_zero_iff _ hinjK).2 hP0))
  have hHe : ∀ z ∈ E, evaluated H z = (q₁.eval z / p.eval z) • evalMatrix P z := fun z hz => by
    ext i j
    change RatFunc.eval (RingHom.id ℂ) z (algebraMap ℂ[X] RationalFunctions (q₁ * P i j) /
      algebraMap ℂ[X] RationalFunctions p) = _
    rw [eval_div_algebraMap _ _ (hpE z hz), Matrix.smul_apply, evalMatrix_apply, eval_mul,
      smul_eq_mul]
    ring
  refine ⟨fun z => (q₂.eval z)⁻¹ • N' z, F, H, C, hHdet, fun i j =>
    (q₂.differentiable.differentiableOn.inv hq₂D).mul (hN' i j), fun z hz => ?_, hF, hd, hC,
    fun i j => ?_, fun z hz => ?_, fun z hzE hzD => ?_⟩
  · change ((q₂.eval z)⁻¹ • N' z).det ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hq₂D z hz))) (hN'd z hz)
  · refine DifferentiableOn.congr (f := fun z => q₁.eval z / p.eval z * (P i j).eval z)
      ((q₁.differentiable.differentiableOn.div p.differentiable.differentiableOn hpE).mul
        (P i j).differentiable.differentiableOn) fun z hz => ?_
    rw [hHe z hz, Matrix.smul_apply, evalMatrix_apply, smul_eq_mul]
  · rw [hHe z hz, Matrix.det_smul, det_evalMatrix]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (hq₁E z hz) (hpE z hz))) (hP z (hpE z hz))
  · have hzD' : z ∈ D := mem_ball_zero_iff.2 hzD
    have hqz := (hDE z hzD' hzE).1
    have hFG : F z * G z = (q.eval z)⁻¹ • N z := by
      have h := hrel z hzE hzD
      change N z = _ at h
      rw [h, smul_smul, inv_mul_cancel₀ hqz, one_smul]
    change (q₂.eval z)⁻¹ • N' z = _
    rw [hHe z hzE, mul_assoc, hFG, Matrix.mul_smul, Matrix.smul_mul, ← hpP z hzD', smul_smul,
      smul_smul, hqe]
    congr 1
    have h1 := hq₁E z hzE
    have h2 := hq₂D z hzD'
    have h3 := hpE z hzE
    field_simp

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

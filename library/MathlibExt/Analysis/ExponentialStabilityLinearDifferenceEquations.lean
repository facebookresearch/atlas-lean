/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly


/-!
# Exponential stability of linear difference equations

This module proves the equivalence of the complex eigenvalue condition, exponential
bounds in any separating real matrix seminorm, convergence of every trajectory, and
convergence of every solution. Gelfand's formula gives every positive rate below one
that strictly exceeds all eigenvalue moduli; finite-dimensional norm comparison
transfers the bounds to arbitrary matrix norms.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998, Appendix C.5, Proposition C.5.1(2),
Definition C.5.2, pp. 491–492.
-/

@[expose] public section

namespace MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations

open Filter
open scoped Topology

private theorem seminorm_upper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : Seminorm ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, p x ≤ C * ‖x‖ := by
  let q : AddGroupSeminorm (ULift.{0} E) :=
    p.toAddGroupSeminorm.comp (AddEquiv.ulift : ULift E ≃+ E).toAddMonoidHom
  let : SeminormedAddCommGroup (ULift E) := q.toSeminormedAddCommGroup
  let : TopologicalSpace (ULift E) :=
    q.toSeminormedAddCommGroup.toSeminormedAddGroup.toUniformSpace.toTopologicalSpace
  let : NormedSpace ℝ (ULift E) :=
    ⟨fun r x => le_of_eq (map_smul_eq_mul p r x.down)⟩
  let f : E →ₗ[ℝ] ULift E := ULift.moduleEquiv.symm.toLinearMap
  exact SemilinearMapClass.bound_of_continuous f f.continuous_of_finiteDimensional

private theorem seminorm_lower {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : Seminorm ℝ E)
    (hp : ∀ x : E, p x = 0 → x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, ‖x‖ ≤ C * p x := by
  let q : AddGroupNorm (ULift.{0} E) :=
    ⟨p.toAddGroupSeminorm.comp (AddEquiv.ulift : ULift E ≃+ E).toAddMonoidHom,
      fun x hx => ULift.ext (hp x.down hx)⟩
  let : NormedAddCommGroup (ULift E) := q.toNormedAddCommGroup
  let : MetricSpace (ULift E) := q.toNormedAddCommGroup.toMetricSpace
  let : SeminormedAddCommGroup (ULift E) :=
    q.toNormedAddCommGroup.toSeminormedAddCommGroup
  let : TopologicalSpace (ULift E) :=
    q.toNormedAddCommGroup.toNormedAddGroup.toUniformSpace.toTopologicalSpace
  let : NormedSpace ℝ (ULift E) :=
    ⟨fun r x => le_of_eq (map_smul_eq_mul p r x.down)⟩
  let f : ULift E →ₗ[ℝ] E := ULift.moduleEquiv.toLinearMap
  obtain ⟨C, hC, h⟩ :=
    SemilinearMapClass.bound_of_continuous f f.continuous_of_finiteDimensional
  exact ⟨C, hC, fun x => h (ULift.up x)⟩

private noncomputable def complexEmbedding (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ := by
  classical
  exact if h : (RCLike.I : 𝕜) = 0 then
    Complex.ofRealHom.comp (RCLike.realRingEquiv h).toRingHom
  else (RCLike.complexRingEquiv
    ((RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left h)).toRingHom

private theorem complexEmbedding_apply (𝕜 : Type*) [RCLike 𝕜] (z : 𝕜) :
    complexEmbedding 𝕜 z = RCLike.map 𝕜 ℂ z := by
  classical
  unfold complexEmbedding
  split
  · rename_i h
    simp [RingHom.comp_apply, RCLike.realRingEquiv_apply, RCLike.map_apply,
      RCLike.im_eq_zero h]
  · rfl

private noncomputable def retractMatrices (𝕜 : Type*) [RCLike 𝕜] (n : Type*) :
    Matrix n n ℂ →ₗ[ℝ] Matrix n n 𝕜 where
  toFun B := B.map (RCLike.map ℂ 𝕜)
  map_add' B C := by ext i j; exact map_add (RCLike.map ℂ 𝕜) _ _
  map_smul' r B := by ext i j; exact map_smul (RCLike.map ℂ 𝕜) r _

private theorem retract_complex (𝕜 : Type*) [RCLike 𝕜] {n : Type*}
    (B : Matrix n n 𝕜) :
    retractMatrices 𝕜 n (B.map (RCLike.map 𝕜 ℂ)) = B := by
  ext i j
  simp [retractMatrices, RCLike.map_apply]

private theorem complex_pow {𝕜 : Type*} [RCLike 𝕜] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) (k : ℕ) :
    (A.map (RCLike.map 𝕜 ℂ)) ^ k = (A ^ k).map (RCLike.map 𝕜 ℂ) := by
  have h := map_pow (complexEmbedding 𝕜).mapMatrix A k
  have he : (complexEmbedding 𝕜 : 𝕜 → ℂ) = RCLike.map 𝕜 ℂ :=
    funext (complexEmbedding_apply 𝕜)
  simpa only [RingHom.mapMatrix_apply, he] using h.symm

private theorem geometric_bound {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] (a : E) (r : ℝ) (hr : 0 < r)
    (hρ : spectralRadius ℂ a < ENNReal.ofReal r) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖a ^ k‖ ≤ M * r ^ k := by
  have hev :=
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually_lt_const hρ
  have hev' : ∀ᶠ k : ℕ in atTop, ‖a ^ k‖ ≤ r ^ k := by
    filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
    have hroot : ‖a ^ k‖ ^ (1 / (k : ℝ)) < r :=
      (ENNReal.ofReal_lt_ofReal_iff hr).mp hk
    have hk0 : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk1
    have hpow := Real.rpow_lt_rpow
      (Real.rpow_nonneg (norm_nonneg _) (1 / (k : ℝ))) hroot (Nat.cast_pos.mpr hk0)
    rw [← Real.rpow_mul (norm_nonneg _),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hk0)), Real.rpow_one,
      Real.rpow_natCast] at hpow
    exact hpow.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev'
  let M := 1 + ∑ k ∈ Finset.range N, ‖a ^ k‖ / r ^ k
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, ‖a ^ k‖ / r ^ k :=
    Finset.sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, fun k => ?_⟩
  by_cases hk : N ≤ k
  · exact (hN k hk).trans (le_mul_of_one_le_left (pow_nonneg hr.le _) (by
      dsimp [M]; linarith))
  · have hsingle : ‖a ^ k‖ / r ^ k ≤ ∑ j ∈ Finset.range N, ‖a ^ j‖ / r ^ j :=
      Finset.single_le_sum (f := fun j => ‖a ^ j‖ / r ^ j)
        (fun j _ => div_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hk))
    exact (div_le_iff₀ (pow_pos hr k)).mp (hsingle.trans (by dsimp [M]; linarith))

open scoped Matrix.Norms.Operator in
private theorem prescribed_bound {𝕜 : Type*} [RCLike 𝕜] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    (p : Seminorm ℝ (Matrix n n 𝕜)) (r : ℝ) (hr : 0 < r)
    (he : ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toLin' (A.map (RCLike.map 𝕜 ℂ))) μ →
      ‖μ‖ < r) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, p (A ^ k) ≤ M * r ^ k := by
  classical
  cases isEmpty_or_nonempty n with
  | inl hn =>
    let : IsEmpty n := hn
    refine ⟨1, zero_lt_one, fun k => ?_⟩
    rw [Subsingleton.elim (A ^ k) 0, map_zero]
    positivity
  | inr hn =>
    let : Nonempty n := hn
    let B := A.map (RCLike.map 𝕜 ℂ)
    have hρ : spectralRadius ℂ B < ENNReal.ofReal r := by
      refine spectrum.spectralRadius_lt_of_forall_lt_of_nonempty (r := ENNReal.ofReal r)
        (spectrum.nonempty B) (fun μ hμ => ?_)
      have hμ' : Module.End.HasEigenvalue B.toLin' μ :=
        Module.End.HasEigenvalue.of_mem_spectrum (by simpa using hμ)
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).2 (he μ hμ')
    obtain ⟨M, hM, hbound⟩ := geometric_bound B r hr hρ
    obtain ⟨C, hC, hcomp⟩ := seminorm_upper (p.comp (retractMatrices 𝕜 n))
    refine ⟨C * M, mul_pos hC hM, fun k => ?_⟩
    have hrecover : retractMatrices 𝕜 n (B ^ k) = A ^ k := by
      rw [complex_pow, retract_complex]
    calc
      p (A ^ k) = p.comp (retractMatrices 𝕜 n) (B ^ k) := by
        rw [Seminorm.comp_apply, hrecover]
      _ ≤ C * ‖B ^ k‖ := hcomp _
      _ ≤ C * (M * r ^ k) := mul_le_mul_of_nonneg_left (hbound k) hC.le
      _ = C * M * r ^ k := (mul_assoc _ _ _).symm

private theorem eigen_rate {n : Type*} [Finite n] (f : Module.End ℂ (n → ℂ))
    (he : ∀ μ : ℂ, f.HasEigenvalue μ → ‖μ‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ μ : ℂ, f.HasEigenvalue μ → ‖μ‖ < r := by
  classical
  let : Fintype n := Fintype.ofFinite n
  let s := insert 0 (f.finite_spectrum.toFinset.image (fun μ : ℂ => ‖μ‖))
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s id (by simp [s])
  have hm0 : 0 ≤ m := hmax 0 (by simp [s])
  have hm1 : m < 1 := by
    rcases Finset.mem_insert.mp hm with hm | hm
    · rw [hm]; exact zero_lt_one
    · obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hm
      exact he μ (Module.End.HasEigenvalue.of_mem_spectrum
        (f.finite_spectrum.mem_toFinset.mp hμ))
  obtain ⟨r, hmr, hr1⟩ := exists_between hm1
  refine ⟨r, hm0.trans_lt hmr, hr1, fun μ hμ => ?_⟩
  apply lt_of_le_of_lt (hmax ‖μ‖ ?_) hmr
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨μ, f.finite_spectrum.mem_toFinset.mpr hμ.mem_spectrum, rfl⟩)

private theorem matrix_trajectory_limit {𝕜 : Type*} [RCLike 𝕜] {n : Type*}
    [Fintype n] (B : ℕ → Matrix n n 𝕜)
    (hB : Tendsto B atTop (𝓝 0)) (x : n → 𝕜) :
    Tendsto (fun k => (B k).mulVec x) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    ((continuous_id.matrix_mulVec continuous_const).tendsto 0).comp hB

private theorem powers_limit_of_trajectories {𝕜 : Type*} [RCLike 𝕜] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    (ht : ∀ x : n → 𝕜, Tendsto (fun k => (A ^ k).mulVec x) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := tendsto_pi_nhds.mp (ht (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply,
    Matrix.zero_apply] using h

open scoped Matrix.Norms.Elementwise in
private theorem powers_limit_of_bound {𝕜 : Type*} [RCLike 𝕜] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    (p : Seminorm ℝ (Matrix n n 𝕜)) (hp : ∀ B, p B = 0 → B = 0)
    (hb : ∃ M r : ℝ, 0 < M ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ k : ℕ, p (A ^ k) ≤ M * r ^ k) :
    Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0) := by
  obtain ⟨M, r, _, hr0, hr1, hbound⟩ := hb
  obtain ⟨C, hC, hcomp⟩ := seminorm_lower p hp
  have hp0 : Tendsto (fun k : ℕ => p (A ^ k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => apply_nonneg p _) hbound
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun k => norm_nonneg _) (fun k => hcomp (A ^ k))
  simpa using tendsto_const_nhds.mul hp0

private theorem schur_of_powers_limit {𝕜 : Type*} [RCLike 𝕜] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    (hA : Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0)) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (A.map (RCLike.map 𝕜 ℂ))) μ →
      ‖μ‖ < 1 := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hB : Tendsto (fun k : ℕ => (A.map (RCLike.map 𝕜 ℂ)) ^ k) atTop (𝓝 0) := by
    simp_rw [complex_pow]
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [Function.comp_def] using (RCLike.map 𝕜 ℂ).continuous.tendsto 0 |>.comp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) j)
  have ht := matrix_trajectory_limit _ hB v
  have heq (k : ℕ) : (A.map (RCLike.map 𝕜 ℂ) ^ k).mulVec v = μ ^ k • v := by
    have h := hv.pow_apply k
    change (Matrix.toLinAlgEquiv' (A.map (RCLike.map 𝕜 ℂ)) ^ k) v = μ ^ k • v at h
    rw [← map_pow Matrix.toLinAlgEquiv'] at h
    exact h
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv.2
  have hnorm := ht.norm.div_const ‖v‖
  have htμ : Tendsto (fun k : ℕ => ‖μ‖ ^ k) atTop (𝓝 0) := by
    simpa only [heq, norm_smul, norm_pow, norm_zero, mul_div_cancel_right₀ _ hn,
      zero_div] using hnorm
  exact (abs_of_nonneg (norm_nonneg μ)) ▸ tendsto_pow_atTop_nhds_zero_iff.mp htμ

private theorem recurrence_orbit {𝕜 : Type*} [RCLike 𝕜] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) (ξ : ℕ → n → 𝕜)
    (hξ : ∀ k : ℕ, ξ (k + 1) = A.mulVec (ξ k)) (k : ℕ) :
    ξ k = (A ^ k).mulVec (ξ 0) := by
  induction k with
  | zero => simp
  | succ k ih => rw [hξ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- **Exponential stability of linear difference equations.** For a finite square matrix
over the real or complex numbers, the following are equivalent: every complex eigenvalue
has modulus less than one; the powers have a uniform exponential bound in any fixed
matrix norm; every trajectory `A ^ k * x` tends to zero; and every solution of
`ξ (k + 1) = A * ξ k` tends to zero. The exponential-bound condition is independent of
the norm. Every positive rate below one and strictly above all eigenvalue moduli is
admissible.

Sontag, Proposition C.5.1(2), states that every solution of the real or complex
difference equation tends to zero if and only if every eigenvalue has modulus less than
one; the exponential bound, its independence of the norm and the admissible rates are
refinements of that equivalence.

`RCLike` covers both scalar fields; eigenvalues are taken after the canonical embedding
into `ℂ`, including for real matrices. A real seminorm separating zero represents an
arbitrary matrix norm, without requiring submultiplicativity. The eigenvalue-wise rate
condition also covers empty matrices, with no nonemptiness assumption.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998, Appendix C.5, Proposition C.5.1(2) and its proof,
Definition C.5.2, pp. 491–492. The bound comes from Gelfand's spectral radius
formula in Mathlib. -/
public theorem exponential_stability_linear_difference_equations
    {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (p : Seminorm ℝ (Matrix n n 𝕜))
    (hp : ∀ B : Matrix n n 𝕜, p B = 0 → B = 0) :
    let f : Module.End ℂ (n → ℂ) := Matrix.toLin' (A.map (RCLike.map 𝕜 ℂ))
    let schur := ∀ μ : ℂ, f.HasEigenvalue μ → ‖μ‖ < 1
    let exponential := fun q : Seminorm ℝ (Matrix n n 𝕜) ↦
      ∃ M r : ℝ, 0 < M ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, q (A ^ k) ≤ M * r ^ k
    let trajectories := ∀ x : n → 𝕜,
      Tendsto (fun k : ℕ ↦ (A ^ k).mulVec x) atTop (𝓝 0)
    let solutions := ∀ ξ : ℕ → n → 𝕜,
      (∀ k : ℕ, ξ (k + 1) = A.mulVec (ξ k)) → Tendsto ξ atTop (𝓝 0)
    (schur ↔ exponential p) ∧
      (exponential p ↔ trajectories) ∧
      (trajectories ↔ solutions) ∧
      (∀ q : Seminorm ℝ (Matrix n n 𝕜),
        (∀ B : Matrix n n 𝕜, q B = 0 → B = 0) → (exponential p ↔ exponential q)) ∧
      (schur → ∀ r : ℝ, 0 < r → r < 1 →
        (∀ μ : ℂ, f.HasEigenvalue μ → ‖μ‖ < r) →
        ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, p (A ^ k) ≤ M * r ^ k) := by
  let f : Module.End ℂ (n → ℂ) := Matrix.toLin' (A.map (RCLike.map 𝕜 ℂ))
  let S := ∀ μ : ℂ, f.HasEigenvalue μ → ‖μ‖ < 1
  let E := fun q : Seminorm ℝ (Matrix n n 𝕜) =>
    ∃ M r : ℝ, 0 < M ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, q (A ^ k) ≤ M * r ^ k
  let T := ∀ x : n → 𝕜, Tendsto (fun k : ℕ => (A ^ k).mulVec x) atTop (𝓝 0)
  let U := ∀ ξ : ℕ → n → 𝕜,
    (∀ k : ℕ, ξ (k + 1) = A.mulVec (ξ k)) → Tendsto ξ atTop (𝓝 0)
  change (S ↔ E p) ∧ (E p ↔ T) ∧ (T ↔ U) ∧
    (∀ q : Seminorm ℝ (Matrix n n 𝕜),
      (∀ B : Matrix n n 𝕜, q B = 0 → B = 0) → (E p ↔ E q)) ∧
    (S → ∀ r : ℝ, 0 < r → r < 1 →
      (∀ μ : ℂ, f.HasEigenvalue μ → ‖μ‖ < r) →
      ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, p (A ^ k) ≤ M * r ^ k)
  have forward (q : Seminorm ℝ (Matrix n n 𝕜)) (hS : S) : E q := by
    obtain ⟨r, hr, hr1, he⟩ := eigen_rate f hS
    obtain ⟨M, hM, hb⟩ := prescribed_bound A q r hr he
    exact ⟨M, r, hM, hr.le, hr1, hb⟩
  have backward (q : Seminorm ℝ (Matrix n n 𝕜))
      (hq : ∀ B : Matrix n n 𝕜, q B = 0 → B = 0) (hE : E q) : S :=
    schur_of_powers_limit A (powers_limit_of_bound A q hq hE)
  have from_trajectories (hT : T) : S :=
    schur_of_powers_limit A (powers_limit_of_trajectories A hT)
  refine ⟨⟨forward p, backward p hp⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro hE x
    exact matrix_trajectory_limit _ (powers_limit_of_bound A p hp hE) x
  · intro hT
    exact forward p (from_trajectories hT)
  · intro hT ξ hξ
    have heq : ξ = fun k => (A ^ k).mulVec (ξ 0) :=
      funext (recurrence_orbit A ξ hξ)
    rw [heq]
    exact hT (ξ 0)
  · intro hU x
    apply hU (fun k => (A ^ k).mulVec x)
    intro k
    rw [pow_succ', Matrix.mulVec_mulVec]
  · intro q hq
    exact ⟨fun hE => forward q (backward p hp hE),
      fun hE => forward p (backward q hq hE)⟩
  · intro _ r hr _ he
    exact prescribed_bound A p r hr he

end MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.Lines
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting

/-!
# The Lie algebra of one-parameter subgroups

A locally compact group without small subgroups acts by conjugation on the vector space of its
one-parameter subgroups. This adjoint action is continuous, and its derivative along one-parameter
subgroups makes the space a real Lie algebra.
-/

public section

open Filter Topology MathlibExt.Analysis.Normed.Algebra

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

/-! ### One-parameter groups in Banach algebras -/

private theorem exists_eq_exp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {f : ℝ → A} (h0 : f 0 = 1) (h : ∀ s t, f (s + t) = f s * f t) (hc : Continuous f) :
    ∃ D : A, ∀ t, f t = NormedSpace.exp (t • D) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let F : ℝ → A := fun t => ∫ r in (0 : ℝ)..t, f r
  have hF (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  obtain ⟨e, u, hu⟩ : ∃ e, IsUnit (F e) := by
    have h1 := (hF 0).tendsto_slope
    rw [h0] at h1
    obtain ⟨t, ht, ht0⟩ :=
      ((h1.eventually (Units.isOpen.mem_nhds isUnit_one)).and self_mem_nhdsWithin).exists
    have ht0 : t ≠ 0 := ht0
    exact ⟨t, by simpa [slope_def_module, F, smul_smul, ht0] using ht.smul (Units.mk0 t ht0)⟩
  have hshift (s : ℝ) : f s = (F (s + e) - F s) * (↑u⁻¹ : A) := by
    have h1 : f s * F e = ∫ r in (0 : ℝ)..e, f (s + r) := by
      simp only [F, h]
      exact ((ContinuousLinearMap.mul ℝ A (f s)).intervalIntegral_comp_comm
        (hc.intervalIntegrable 0 e)).symm
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), Units.eq_mul_inv_iff_mul_eq, hu, h1,
      intervalIntegral.integral_comp_add_left, add_zero]
  let D := (f e - 1) * (↑u⁻¹ : A)
  have hd (s : ℝ) : HasDerivAt f (f s * D) s := by
    have h1 := (((hF (s + e)).comp_add_const s e).sub (hF s)).mul_const (↑u⁻¹ : A)
    rw [show (f (s + e) - f s) * (↑u⁻¹ : A) = f s * D by rw [h, ← mul_assoc, mul_sub, mul_one]]
      at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hshift)
  refine ⟨D, fun t => ?_⟩
  have hg (t : ℝ) : HasDerivAt (fun t => f t * NormedSpace.exp (t • (-D))) 0 t :=
    ((hd t).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-D) t)).congr_deriv (by
      rw [neg_mul, mul_neg, mul_assoc, add_neg_cancel])
  have h1 := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) t 0
  have h2 : NormedSpace.exp (t • (-D)) * NormedSpace.exp (t • D) = 1 := by
    rw [← NormedSpace.exp_add_of_commute, smul_neg, neg_add_cancel, NormedSpace.exp_zero]
    exact ((Commute.refl D).neg_left.smul_left t).smul_right t
  simp only [h0, zero_smul, NormedSpace.exp_zero, mul_one] at h1
  rw [← mul_one (f t), ← h2, ← mul_assoc, h1, one_mul]

/-! ### The adjoint action -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [NoSmallSubgroups G]

private lemma exists_add_near (a : Line G) {t : ℝ} (ht : 0 ≤ t) {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ S : ℝ, 0 < S ∧ ∀ c ∈ ball G S, (c + a).fn t * (a.fn t)⁻¹ ∈ V := by
  obtain ⟨V', hV', hVc, hVV⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨k, hk, hw⟩ := exists_line_pow_near a ht hV'
  refine ⟨k, by exact_mod_cast hk, fun c hc => hVV ?_⟩
  refine hVc.mem_of_tendsto ((add_limit c a t).mul (a.limit t).inv) ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop 0)] with n hn
  exact hw n hn _ (one_div_mem_scale hc hn (by push_cast; rfl))

/-- Evaluation at a fixed time is continuous. -/
lemma continuous_fn (t : ℝ) : Continuous fun a : Line G => a.fn t := by
  have key : ∀ t : ℝ, 0 ≤ t → Continuous fun a : Line G => a.fn t := by
    intro t ht
    refine continuous_iff_continuousAt.mpr fun a => ?_
    have h1 : Tendsto (fun b : Line G => b.fn t * (a.fn t)⁻¹) (𝓝 a) (𝓝 1) := by
      refine tendsto_def.mpr fun V hV => ?_
      obtain ⟨S, hS, h⟩ := exists_add_near a ht hV
      filter_upwards [(tendsto_sub_nhds_zero_iff.mpr (tendsto_id (x := 𝓝 a))) (ball_mem_nhds hS)]
        with b hb
      simpa using h _ hb
    simpa [ContinuousAt] using h1.mul_const (a.fn t)
  rcases le_total 0 t with ht | ht
  · exact key t ht
  · simpa [Line.neg] using (key (-t) (by linarith)).inv

/-- The adjoint action: conjugation of one-parameter subgroups. -/
@[expose] noncomputable def Ad (g : G) : Line G →ₗ[ℝ] Line G where
  toFun a := ⟨fun t => g * a.fn t * g⁻¹, fun x y => by rw [a.add]; group,
    (continuous_const.mul a.cont).mul continuous_const⟩
  map_add' a b := by
    apply eq_add_of_smallSeq
    convert (smallSeq_add a b).conj (B := {g}) isCompact_singleton (h := fun _ => g)
      (Eventually.of_forall fun _ => rfl) using 2 with n
    group
  map_smul' r a := rfl

/-- The values of a conjugate. -/
@[simp] lemma Ad_fn (g : G) (a : Line G) (t : ℝ) : (Ad g a).fn t = g * a.fn t * g⁻¹ := rfl

/-- The adjoint action of a product. -/
lemma Ad_mul (g h : G) (a : Line G) : Ad (g * h) a = Ad g (Ad h a) := by
  ext t; simp only [Ad_fn]; group

/-- The adjoint action of `1`. -/
@[simp] lemma Ad_one (a : Line G) : Ad (1 : G) a = a := by ext t; simp

/-- The inverse acts by the inverse. -/
@[simp] lemma Ad_inv_Ad (g : G) (a : Line G) : Ad g⁻¹ (Ad g a) = a := by rw [← Ad_mul]; simp

/-- The inverse acts by the inverse. -/
@[simp] lemma Ad_Ad_inv (g : G) (a : Line G) : Ad g (Ad g⁻¹ a) = a := by rw [← Ad_mul]; simp

private lemma continuous_Ad (a : Line G) : Continuous fun g : G => Ad g a := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  obtain ⟨B, hB, hBg⟩ := exists_compact_mem_nhds g
  obtain ⟨k, hk, hkc⟩ := exists_conj_mem_scale hB
  obtain ⟨R, hR, ha⟩ := exists_mem_ball a
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : (0 : ℝ) < R / k := by positivity
  have hball : ∀ x ∈ B, Ad x ((R / k) • a) ∈ ball G 1 := fun x hx t ht => by
    have h1 : a.fn (R / k * t) ∈ scale G (1 * k) := mem_scale_of_ball ha (by
      rw [one_mul, abs_mul, abs_of_pos hs, ← mul_assoc, mul_div_cancel₀ R hk0.ne']
      exact mul_le_of_le_one_right hR.le ht)
    simpa using hkc 1 x hx _ h1 1 le_rfl
  have h := (tendsto_of_pointwise (hball g (mem_of_mem_nhds hBg)) (eventually_of_mem hBg hball)
    fun t => by
      simp only [Ad_fn]
      exact ((continuous_id.mul continuous_const).mul continuous_inv).tendsto g).const_smul
        (R / k)⁻¹
  simpa only [ContinuousAt, map_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using h

/-! ### Generators -/

variable (G) in
private abbrev Coords : Type := Fin (Module.finrank ℝ (Line G)) → ℝ

variable (G) in
private noncomputable def coords : Line G ≃L[ℝ] Coords G := (Module.finBasis ℝ (Line G)).equivFunL

private lemma ext_coords {S T : Coords G →L[ℝ] Coords G}
    (h : ∀ a, S (coords G a) = T (coords G a)) : S = T := by
  ext1 v
  simpa using h ((coords G).symm v)

private noncomputable def adMat (g : G) : Coords G →L[ℝ] Coords G :=
  (coords G : Line G →L[ℝ] Coords G) ∘L LinearMap.toContinuousLinearMap (Ad g) ∘L
    ((coords G).symm : Coords G →L[ℝ] Line G)

private lemma adMat_coords (g : G) (a : Line G) : adMat g (coords G a) = coords G (Ad g a) := by
  simp [adMat]

private lemma adMat_mul (g h : G) : adMat (g * h) = adMat g * adMat h :=
  ext_coords fun a => by simp only [mul_apply_eq_comp, adMat_coords, Ad_mul]

private lemma adMat_one : adMat (1 : G) = 1 :=
  ext_coords fun a => by rw [adMat_coords, Ad_one]; rfl

private lemma adMat_pow (g : G) (n : ℕ) : adMat (g ^ n) = adMat g ^ n :=
  map_pow (⟨⟨adMat, adMat_one⟩, adMat_mul⟩ : G →* (Coords G →L[ℝ] Coords G)) g n

private lemma continuous_adMat : Continuous (adMat (G := G)) := by
  refine continuous_clm_apply.mpr fun v => ?_
  obtain ⟨a, rfl⟩ := (coords G).surjective v
  simp only [adMat_coords]
  exact (coords G).continuous.comp (continuous_Ad a)

private lemma exists_gen (a : Line G) :
    ∃ D : Coords G →L[ℝ] Coords G, ∀ t : ℝ, adMat (a.fn t) = NormedSpace.exp (t • D) :=
  exists_eq_exp (f := fun t => adMat (a.fn t)) (by rw [a.zero, adMat_one])
    (fun s t => by rw [a.add, adMat_mul]) (continuous_adMat.comp a.cont)

private noncomputable def gen (a : Line G) : Coords G →L[ℝ] Coords G := (exists_gen a).choose

private lemma adMat_fn (a : Line G) (t : ℝ) : adMat (a.fn t) = NormedSpace.exp (t • gen a) :=
  (exists_gen a).choose_spec t

private lemma hasDerivAt_exp_zero (D : Coords G →L[ℝ] Coords G) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • D)) D 0 := by
  simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) D (0 : ℝ)

private lemma hasDerivAt_adMat (a : Line G) :
    HasDerivAt (fun t : ℝ => adMat (a.fn t)) (gen a) 0 := by
  simp only [adMat_fn]
  exact hasDerivAt_exp_zero _

private lemma gen_eq {a : Line G} {D : Coords G →L[ℝ] Coords G}
    (h : ∀ t : ℝ, adMat (a.fn t) = NormedSpace.exp (t • D)) : gen a = D := by
  refine (hasDerivAt_adMat a).unique ?_
  simp only [h]
  exact hasDerivAt_exp_zero _

private lemma gen_add (a b : Line G) : gen (a + b) = gen a + gen b := by
  rcases subsingleton_or_nontrivial (Coords G) with hG | hG
  · exact Subsingleton.elim _ _
  refine gen_eq fun t => ?_
  have h1 := (continuous_adMat.tendsto _).comp (add_limit (t • a) (t • b) 1)
  rw [← smul_add, smul_fn, mul_one] at h1
  have h2 := ExponentialSplitting.tendsto_pow_exp_smul_mul_exp_smul (t • gen a) (t • gen b)
  rw [← smul_add] at h2
  refine tendsto_nhds_unique (h1.congr fun n => ?_) (h2.mono_left Nat.hyperfilter_le_atTop)
  rw [Function.comp_apply, mul_one, Int.floor_natCast, zpow_natCast, adMat_pow, adMat_mul, smul_fn,
    smul_fn, adMat_fn, adMat_fn, one_div, mul_comm t, mul_smul, mul_smul]

private lemma gen_smul (r : ℝ) (a : Line G) : gen (r • a) = r • gen a :=
  gen_eq fun t => by rw [smul_fn, adMat_fn, mul_comm, mul_smul]

private lemma hasDerivAt_orbit (a b : Line G) :
    HasDerivAt (fun t : ℝ => coords G (Ad (a.fn t) b)) (gen a (coords G b)) 0 := by
  have h := (hasDerivAt_adMat a).clm_apply (hasDerivAt_const (0 : ℝ) (coords G b))
  simpa only [map_zero, add_zero, adMat_coords] using h

private lemma gen_self (a : Line G) : gen a (coords G a) = 0 := by
  have h (t : ℝ) : Ad (a.fn t) a = a := by
    ext s; rw [Ad_fn, ← a.add, add_comm, a.add, mul_inv_cancel_right]
  have h1 := hasDerivAt_orbit a a
  simp only [h] at h1
  exact h1.unique (hasDerivAt_const _ _)

private lemma gen_Ad (g : G) (a : Line G) : gen (Ad g a) = adMat g * gen a * adMat g⁻¹ := by
  have h := ((hasDerivAt_adMat a).const_mul (adMat g)).mul_const (adMat g⁻¹)
  simp only [← adMat_mul] at h
  exact (hasDerivAt_adMat (Ad g a)).unique h

/-! ### The Lie bracket -/

/-- The Lie bracket: the derivative of the adjoint action. -/
@[no_expose] noncomputable instance instBracketLine : Bracket (Line G) (Line G) :=
  ⟨fun a b => (coords G).symm (gen a (coords G b))⟩

private lemma coords_lie (a b : Line G) : coords G ⁅a, b⁆ = gen a (coords G b) :=
  (coords G).apply_symm_apply _

private lemma gen_lie (a b : Line G) : gen ⁅a, b⁆ = gen a * gen b - gen b * gen a := by
  let T : Coords G →L[ℝ] Coords G →L[ℝ] Coords G := LinearMap.toContinuousLinearMap
    { toFun := fun v => gen ((coords G).symm v)
      map_add' := fun v w => by rw [map_add, gen_add]
      map_smul' := fun r v => by rw [map_smul, gen_smul]; rfl }
  have h1 : HasDerivAt (fun t : ℝ => gen (Ad (a.fn t) b)) (gen ⁅a, b⁆) 0 := by
    have := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_orbit a b)
    rw [← coords_lie] at this
    simpa [T, Function.comp_def] using this
  have h2 : HasDerivAt (fun t : ℝ => adMat (a.fn t)⁻¹) (-gen a) 0 := by
    rw [show (fun t : ℝ => adMat (a.fn t)⁻¹) = fun t : ℝ => NormedSpace.exp (t • (-gen a)) from
      funext fun t => by rw [← a.neg, adMat_fn]; congr 1; ext1 v; simp]
    exact hasDerivAt_exp_zero _
  simp only [gen_Ad] at h1
  refine h1.unique ((((hasDerivAt_adMat a).mul_const (gen b)).mul h2).congr_deriv ?_)
  rw [a.zero, inv_one, adMat_one, mul_one, one_mul, sub_eq_add_neg]
  congr 1
  ext1 v
  simp

/-- The one-parameter subgroups form a Lie ring. -/
noncomputable instance instLieRingLine : LieRing (Line G) where
  add_lie a b c := by
    apply (coords G).injective
    simp only [map_add, coords_lie, gen_add, add_apply]
  lie_add a b c := by
    apply (coords G).injective
    simp only [map_add, coords_lie]
  lie_self a := by
    apply (coords G).injective
    rw [coords_lie, gen_self, map_zero]
  leibniz_lie a b c := by
    apply (coords G).injective
    simp only [map_add, coords_lie, gen_lie, sub_apply, mul_apply_eq_comp,
      sub_add_cancel]

/-- The one-parameter subgroups form a real Lie algebra. -/
noncomputable instance instLieAlgebraLine : LieAlgebra ℝ (Line G) where
  lie_smul r a b := by
    apply (coords G).injective
    simp only [map_smul, coords_lie]

/-- The adjoint action preserves the bracket. -/
lemma Ad_lie (g : G) (a b : Line G) : Ad g ⁅a, b⁆ = ⁅Ad g a, Ad g b⁆ := by
  apply (coords G).injective
  rw [coords_lie, gen_Ad, ← adMat_coords, ← adMat_coords, coords_lie, mul_apply_eq_comp,
    mul_apply_eq_comp, ← mul_apply_eq_comp (adMat g⁻¹), ← adMat_mul, inv_mul_cancel, adMat_one,
    one_apply_eq_self]

/-- The derivative of the adjoint action along a one-parameter subgroup is the bracket. -/
lemma hasDerivAt_Ad (f : Line G →ₗ[ℝ] ℝ) (x s : Line G) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => f (Ad (x.fn t) s)) (f (Ad (x.fn t₀) ⁅x, s⁆)) t₀ := by
  let g : Coords G →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (f ∘ₗ Ad (x.fn t₀) ∘ₗ (coords G).symm.toLinearMap)
  have hg (z : Line G) : g (coords G z) = f (Ad (x.fn t₀) z) := by simp [g]
  have h1 := g.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_orbit x s)
  rw [← coords_lie, hg] at h1
  rw [← sub_self t₀] at h1
  refine (h1.comp_sub_const t₀ t₀).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change _ = g (coords G (Ad (x.fn (t - t₀)) s))
  rw [hg, ← Ad_mul, ← x.add, add_sub_cancel]

/-- A subspace stable under the adjoint action of `x` is stable under brackets with `x`. -/
lemma lie_mem_of_Ad_mem {S : Submodule ℝ (Line G)} {x s : Line G}
    (h : ∀ t, ∀ s ∈ S, Ad (x.fn t) s ∈ S) (hs : s ∈ S) : ⁅x, s⁆ ∈ S := by
  by_contra hn
  obtain ⟨f, hf, hS⟩ := Submodule.exists_le_ker_of_notMem hn
  have h1 := hasDerivAt_Ad f x s 0
  rw [x.zero, Ad_one] at h1
  refine hf (h1.unique ?_)
  rw [show (fun t : ℝ => f (Ad (x.fn t) s)) = fun _ => 0 from funext fun t => hS (h t s hs)]
  exact hasDerivAt_const _ _

/-- A subspace stable under brackets with `x` is stable under the adjoint action of `x`. -/
lemma Ad_mem_of_lie_mem {S : Submodule ℝ (Line G)} {x s : Line G} (h : ∀ s ∈ S, ⁅x, s⁆ ∈ S)
    (t : ℝ) (hs : s ∈ S) : Ad (x.fn t) s ∈ S := by
  let S' := S.map (coords G).toLinearMap
  have hpow (k : ℕ) : ∀ v ∈ S', ((t • gen x) ^ k) v ∈ S' := by
    induction k with
    | zero => intro v hv; simpa using hv
    | succ k ih =>
      rintro _ ⟨z, hz, rfl⟩
      rw [pow_succ, mul_apply_eq_comp]
      exact ih _ (S'.smul_mem t ⟨⁅x, z⁆, h z hz, coords_lie x z⟩)
  have hsum := (ContinuousLinearMap.apply ℝ (Coords G) (coords G s)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • gen x))
  have hmem : adMat (x.fn t) (coords G s) ∈ S' := by
    rw [adMat_fn]
    exact (Submodule.isClosed_of_finiteDimensional S').mem_of_tendsto hsum
      (Eventually.of_forall fun F => S'.sum_mem fun k _ => S'.smul_mem _ (hpow k _ ⟨s, hs, rfl⟩))
  rw [adMat_coords] at hmem
  obtain ⟨z, hz, he⟩ := hmem
  rwa [← (coords G).injective he]

/-! ### Linear functionals -/

/-- Functionals detect convergence to zero. -/
lemma tendsto_zero_of_functionals {ι : Type*} {l : Filter ι} {u : ι → Line G}
    (h : ∀ f : Line G →ₗ[ℝ] ℝ, Tendsto (fun i => f (u i)) l (𝓝 0)) : Tendsto u l (𝓝 0) := by
  have h1 : Tendsto (fun i => coords G (u i)) l (𝓝 0) :=
    tendsto_pi_nhds.mpr fun k => h ((LinearMap.proj k) ∘ₗ (coords G).toLinearMap)
  have h2 := ((coords G).symm.continuous.tendsto 0).comp h1
  simpa [Function.comp_def] using h2

/-- Families on which all functionals are bounded lie in a ball. -/
lemma exists_ball_of_functionals {ι : Type*} {u : ι → Line G}
    (h : ∀ f : Line G →ₗ[ℝ] ℝ, ∃ C, ∀ i, |f (u i)| ≤ C) : ∃ R : ℝ, 0 < R ∧ ∀ i, u i ∈ ball G R := by
  choose C hC using fun k => h ((LinearMap.proj k) ∘ₗ (coords G).toLinearMap)
  let r := ∑ k, |C k|
  have hu (i : ι) : coords G (u i) ∈ Metric.closedBall 0 r := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun k => ((hC k i).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))
  have h0 : ∀ᶠ t : ℝ in 𝓝 0, ∀ w ∈ Metric.closedBall (0 : Coords G) r,
      t • (coords G).symm w ∈ interior (ball G 1) := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun w _ => ?_
    refine (isOpen_interior.preimage (f := fun z : ℝ × Coords G => z.1 • (coords G).symm z.2)
      (by fun_prop)).mem_nhds ?_
    simpa using mem_interior_iff_mem_nhds.mpr (ball_mem_nhds one_pos)
  obtain ⟨t, ht0, ht⟩ := h0.exists_gt
  refine ⟨t, ht0, fun i s hs => ?_⟩
  have h1 := interior_subset (ht _ (hu i)) (s / t) (by
    rwa [abs_div, abs_of_pos ht0, div_le_one ht0])
  rwa [ContinuousLinearEquiv.symm_apply_apply, smul_fn, mul_div_cancel₀ s ht0.ne'] at h1

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

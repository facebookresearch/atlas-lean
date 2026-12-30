/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AlternatingCurvatureDerivative
public import MathlibExt.AlgebraicGeometry.ConnectionChartCurvature
public import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsRationalCoefficients
public import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsNativeSmoothSingularSource
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# The Chern–Weil form of a smooth connection

The prescribed complex polynomial gives an alternating covector in each
frame. Its real part defines a smooth closed form because locally it can
be computed in a frame normal at the point of differentiation.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
open MathlibExt.AlgebraicGeometry.ManifoldSingularCohomologyModels
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
open MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels
open scoped Manifold ContDiff

namespace MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas

open Filter Equiv Function
open scoped Matrix.Norms.Elementwise Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r j p : ℕ}

private def curvatureBilinear (A : E → E →L[ℝ] Matrices r) (x : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] Matrices r :=
  LinearMap.mk₂ ℝ (localCurvature A x)
    (by intros; simp only [localCurvature, map_add, add_apply, add_mul, mul_add]; abel)
    (by intros; simp only [localCurvature, map_smul, smul_apply, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_add])
    (by intros; simp only [localCurvature, map_add, add_apply, add_mul, mul_add]; abel)
    (by intros; simp only [localCurvature, map_smul, smul_apply, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_add])

private theorem pair_update (F : Fin j → E →ₗ[ℝ] E →ₗ[ℝ] ℂ) (v : Fin (2 * j) → E)
    (i : Fin (2 * j)) :
    ∃ L : E →ₗ[ℝ] ℂ, ∀ u,
      (∏ t, F t (update v i u (pairFirst t)) (update v i u (pairSecond t))) = L u := by
  let t : Fin j := ⟨i.val / 2, by omega⟩
  have hi : i = pairFirst t ∨ i = pairSecond t := by
    simp only [pairFirst, pairSecond, Fin.ext_iff, t]
    omega
  let c := ∏ m ∈ Finset.univ.erase t, F m (v (pairFirst m)) (v (pairSecond m))
  have he (u : E) :
      (∏ m, F m (update v i u (pairFirst m)) (update v i u (pairSecond m))) =
        c * F t (update v i u (pairFirst t)) (update v i u (pairSecond t)) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ t)]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hn := (Finset.mem_erase.mp hm).1
    have h1 : pairFirst m ≠ i := by
      rcases hi with h|h <;> rw [h] <;> simp [pairFirst, pairSecond, Fin.ext_iff] <;> omega
    have h2 : pairSecond m ≠ i := by
      rcases hi with h|h <;> rw [h] <;> simp [pairFirst, pairSecond, Fin.ext_iff] <;> omega
    rw [update_of_ne h1, update_of_ne h2]
  have hn : pairFirst t ≠ pairSecond t := by simp [pairFirst, pairSecond]
  rcases hi with h|h
  · refine ⟨c • (F t).flip (v (pairSecond t)), fun u => ?_⟩
    rw [he, h, update_self, update_of_ne hn.symm]
    rfl
  · refine ⟨c • F t (v (pairFirst t)), fun u => ?_⟩
    rw [he, h, update_self, update_of_ne hn]
    rfl

private def pairProduct (F : Fin j → E →ₗ[ℝ] E →ₗ[ℝ] ℂ) :
    (Fin (2 * j) → E) →ₘₗ[ℝ] ℂ :=
  MultilinearMap.mk' (fun v => ∏ t, F t (v (pairFirst t)) (v (pairSecond t)))
    (by
      intro v i a b
      obtain ⟨L, h⟩ := pair_update F v i
      rw [h, h, h, map_add])
    (by
      intro v i c a
      obtain ⟨L, h⟩ := pair_update F v i
      rw [h, h, map_smul]
      rfl)

private theorem exists_polynomial_form [FiniteDimensional ℝ E]
    (F : E →ₗ[ℝ] E →ₗ[ℝ] Matrices r) (hp : 2 * j = p) :
    ∃ α : E [⋀^Fin p]→L[ℝ] ℝ, ∀ v, α v =
      (chernWeilPolynomial r j (fun u w => F u w) (v ∘ Fin.cast hp)).re := by
  subst p
  let L (f : Fin j ↪ Fin r) (τ : Perm (Fin j)) (t : Fin j) : E →ₗ[ℝ] E →ₗ[ℝ] ℂ :=
    F.compr₂ (Matrix.entryLinearMap ℝ ℂ (f t) (f (τ t)))
  let c := (Complex.I / (2 * (Real.pi : ℂ))) ^ j / ((2 : ℂ) ^ j * (Nat.factorial j : ℂ))
  let β : E [⋀^Fin (2 * j)]→ₗ[ℝ] ℂ := c •
    ∑ f : Fin j ↪ Fin r, ∑ τ : Perm (Fin j), ((τ.sign : ℤ) : ℂ) •
      (pairProduct (L f τ)).alternatization
  let α := Complex.reCLM.toLinearMap.compAlternatingMap β
  have he (v : Fin (2 * j) → E) :
      α v = (chernWeilPolynomial r j (fun u w => F u w) v).re := by
    simp only [α, β, LinearMap.compAlternatingMap_apply, smul_apply,
      sum_apply, MultilinearMap.alternatization_apply,
      MultilinearMap.domDomCongr_apply, Units.smul_def, zsmul_eq_mul, smul_eq_mul,
      chernWeilPolynomial, chernWeilSum, Finset.mul_sum, mul_assoc]
    rfl
  have hc : Continuous α := by
    rw [funext he]
    let B : E →L[ℝ] E →L[ℝ] Matrices r :=
      LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp F)
    apply Complex.continuous_re.comp
    unfold chernWeilPolynomial chernWeilSum
    refine continuous_const.mul (continuous_finsetSum _ fun f _ =>
      continuous_finsetSum _ fun τ _ => continuous_finsetSum _ fun σ _ =>
        continuous_const.mul (continuous_finsetProd _ fun m _ => ?_))
    let e : Matrices r →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ (f m) (f (τ m)))
    exact e.continuous.comp ((B.continuous.comp (continuous_apply (σ (pairFirst m)))).clm_apply
      (continuous_apply (σ (pairSecond m))))
  exact ⟨⟨⟨α.toMultilinearMap, hc⟩, α.map_eq_zero_of_eq'⟩, he⟩

-- The values on basis tuples give an injective linear coordinate map.
-- Any linear left inverse on the finite coordinate space is continuous.
private theorem smooth_of_evaluations [FiniteDimensional ℝ E]
    {α : E → E [⋀^Fin p]→L[ℝ] ℝ} {x : E}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun y => α y v) x) : ContDiffAt ℝ ∞ α x := by
  let ι := Fin (Module.finrank ℝ E)
  let b : Module.Basis ι ℝ E := Module.finBasis ℝ E
  let T : (E [⋀^Fin p]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin p → ι) → ℝ) :=
    { toFun := fun β v => β (fun i => b (v i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective T := by
    intro β γ hβ
    have he : β.toContinuousMultilinearMap.toMultilinearMap =
        γ.toContinuousMultilinearMap.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ => b) (fun v => congrFun hβ v)
    exact ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun he v
  obtain ⟨S, hs⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hc : ContDiffAt ℝ ∞ (T ∘ α) x :=
    contDiffAt_pi.mpr fun v => h (fun i => b (v i))
  have he : (LinearMap.toContinuousLinearMap S) ∘ (T ∘ α) = α :=
    funext fun y => DFunLike.congr_fun hs (α y)
  rw [← he]
  exact (LinearMap.toContinuousLinearMap S).contDiff.contDiffAt.comp x hc

private theorem regular_in_frame [FiniteDimensional ℝ E] {x : E}
    {α : E → E [⋀^Fin p]→L[ℝ] ℝ} {A : E → E →L[ℝ] Matrices r}
    (hj : 0 < j) (hp : 2 * j = p) (hA : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y)
    (he : ∀ᶠ y in 𝓝 x, ∀ v, α y v =
      (chernWeilPolynomial r j (localCurvature A y) (v ∘ Fin.cast hp)).re) :
    ContDiffAt ℝ ∞ α x ∧ extDeriv α x = 0 := by
  subst p
  obtain ⟨B, Q, h0, _, hB⟩ := exists_normal_connection hA
  have h (v : Fin (2 * j) → E) :
      (fun y => α y v) =ᶠ[𝓝 x] fun y => (chernWeilPolynomial r j (localCurvature B y) v).re := by
    filter_upwards [he, hB] with y hy hb
    rw [hy, chernWeilPolynomial_intertwine hb.2.2.1 hb.2.2.2.2]
    rfl
  obtain ⟨hs, hc⟩ := chernWeilPolynomial_normal hj hB.self_of_nhds.1 h0
  have hd : ContDiffAt ℝ ∞ α x :=
    smooth_of_evaluations fun v => (hs v).congr_of_eventuallyEq (h v)
  refine ⟨hd, ContinuousAlternatingMap.ext fun v => ?_⟩
  rw [extDeriv_apply (hd.differentiableAt (by simp))]
  simp only [(h _).fderiv_eq]
  exact hc v


variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] {B : SmoothComplexBundle n M r} (C : SmoothConnection B)

local notation "V" => Coordinates n
local notation "𝕀" => 𝓘(ℝ, V)
local notation "χ" => chartAt V (M := M)

private theorem exists_covector (q : ℕ) (x : M) :
    ∃ α : V [⋀^Fin ((2 * q + 1) + 1)]→L[ℝ] ℝ,
      ∀ i, x ∈ B.core.baseSet i → ∀ v,
        α v = (chernWeilValue B C (q + 1) i x (evenVectors q v)).re := by
  let k := B.core.indexAt x
  have hk := B.core.mem_baseSet_at x
  let A := chartConnectionMatrix B C.matrix k x
  obtain ⟨α, h⟩ := exists_polynomial_form (curvatureBilinear A (χ x x))
    (show 2 * (q + 1) = (2 * q + 1) + 1 by omega)
  refine ⟨α, fun i hi v => ?_⟩
  rw [chernWeilValue_eq_of_mem C (i := k) ⟨hk, hi⟩, chernWeilValue_eq_chernWeilPolynomial]
  have he : curvatureValue B C.value k x = localCurvature A (χ x x) :=
    funext fun u => funext fun w => curvatureValue_center C hk u w
  rw [he]
  exact h v

private theorem regular_chart (q : ℕ) (α : RoughForm ℝ V M ⊤ ((2 * q + 1) + 1))
    (he : ∀ x i, x ∈ B.core.baseSet i → ∀ v,
      α ⟨x, trivial⟩ v = (chernWeilValue B C (q + 1) i x (evenVectors q v)).re)
    (a : M) {z : Coordinates n} (hz : z ∈ (χ a).target) :
    ContDiffAt ℝ ∞ (chartForm ℝ V M α a) z ∧ extDeriv (chartForm ℝ V M α a) z = 0 := by
  let i := B.core.indexAt ((χ a).symm z)
  have hs := chartConnectionMatrix_near C hz (B.core.mem_baseSet_at ((χ a).symm z))
  refine regular_in_frame (Nat.succ_pos q) (by omega) (hs.mono fun _ h => h.2.2) ?_
  filter_upwards [hs] with y hy v
  have hd : y ∈ chartDomain ℝ V M ⊤ a := by simpa [chartDomain, mfld_simps] using hy.1
  simp only [chartForm, dite_eq_left hd, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  let L := mfderiv 𝕀 𝕀 (χ a).symm y
  change α ⟨(χ a).symm y, trivial⟩ (L ∘ v) = _
  rw [he _ i hy.2.1, chernWeilValue_eq_chernWeilPolynomial]
  have hf : (fun u w : V => curvatureValue B C.value i ((χ a).symm y) (L u) (L w)) =
      localCurvature (chartConnectionMatrix B C.matrix i a) y :=
    funext fun u => funext fun w => curvatureValue_chart C hy.1 hy.2.1 u w
  rw [← hf]
  rfl

end MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
  [ExteriorTheory ℝ (Coordinates n) M] [SmoothSingularSource (n := n) (M := M)]

/-- Construct the actual closed form with every prescribed curvature-determinant coefficient. -/
public def native_connection_chernWeil_form {r : ℕ} (B : SmoothComplexBundle n M r)
    (C : SmoothConnection B) (q : ℕ) : ChernWeilFormSource B C q := by
  let α : RoughForm ℝ (Coordinates n) M ⊤ ((2 * q + 1) + 1) :=
    fun x => (exists_covector C q x.val).choose
  have he (x : M) (i : Fin B.count) (hi : x ∈ B.core.baseSet i) (v) :
      α ⟨x, trivial⟩ v = (chernWeilValue B C (q + 1) i x (evenVectors q v)).re :=
    (exists_covector C q x).choose_spec i hi v
  have hs : IsSmooth ℝ (Coordinates n) M α := by
    intro a y hy
    have ht : y ∈ (chartAt (Coordinates n) a).target := by
      simpa [chartDomain, mfld_simps] using hy
    exact (regular_chart C q α he a ht).1.contDiffWithinAt
  refine ⟨⟨⟨α, hs⟩, ?_⟩, fun i x => he x i⟩
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change exteriorDerivative ℝ (Coordinates n) M α = 0
  funext x
  have ht := (chartAt (Coordinates n) x.val).map_source (mem_chart_source (Coordinates n) x.val)
  have hd := (regular_chart C q α he x.val ht).2
  have hm : chartDomain ℝ (Coordinates n) M ⊤ x.val ∈
      nhds (chartAt (Coordinates n) x.val x.val) := by
    simpa [chartDomain, mfld_simps] using (chartAt (Coordinates n) x.val).open_target.mem_nhds ht
  have h := congrArg ContinuousAlternatingMap.alternatizeUncurryFin
    (fderivWithin_of_mem_nhds (𝕜 := ℝ) (f := chartForm ℝ (Coordinates n) M α x.val) hm)
  unfold exteriorDerivative
  rw [show extDerivWithin (chartForm ℝ (Coordinates n) M α x.val)
    (chartDomain ℝ (Coordinates n) M ⊤ x.val)
    (extChartAt 𝓘(ℝ, Coordinates n) x.val x.val) = 0 from h.trans hd]
  rfl

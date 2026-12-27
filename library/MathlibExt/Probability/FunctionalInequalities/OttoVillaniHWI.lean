/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.InformationTheory.ConditionalKLDivergence
import MathlibExt.InformationTheory.VectorGaussianKL
import MathlibExt.MeasureTheory.OptimalTransport.Existence
import MathlibExt.MeasureTheory.Integral.PrekopaLeindler
import MathlibExt.Probability.GaussianLogSobolev
import MathlibExt.Probability.FunctionalInequalities.QuadraticPrekopaLeindler
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Otto–Villani HWI inequality

For a smooth convex potential defining a probability measure on a finite-dimensional real inner
product space, relative entropy is at most the quadratic Wasserstein distance times the square root
of Fisher information for every smooth positive normalized density.

## References

* [M. Ledoux, *Heat flows, geometric and functional inequalities* (Theorem 4.1)][ledoux2014heat].
* [F. Otto and C. Villani, *Generalization of an inequality by Talagrand and links with the
  logarithmic Sobolev inequality* (pp. 361–400)][ottoVillani2000talagrand] (not read; unverified).
-/

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal ContDiff
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.Existence

namespace MathlibExt.Probability.OttoVillaniWanted

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma volume_pl {t : ℝ} (ht : 0 < t) (ht' : t < 1) {u v w : E → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (h : ∀ x y, u x ^ (1 - t) * v y ^ t ≤ w ((1 - t) • x + t • y)) :
    (∫⁻ x, u x) ^ (1 - t) * (∫⁻ x, v x) ^ t ≤ ∫⁻ x, w x := by
  let e := (stdOrthonormalBasis ℝ E).repr.symm
  rw [← e.measurePreserving.lintegral_comp hu, ← e.measurePreserving.lintegral_comp hv,
    ← e.measurePreserving.lintegral_comp hw]
  apply MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler ht ht'
    (hu.comp e.continuous.measurable) (hv.comp e.continuous.measurable)
    (hw.comp e.continuous.measurable)
  intro x y
  simpa only [ENNReal.rpow_eq_pow, Function.comp_apply, map_add, map_smul] using h (e x) (e y)

private lemma posterior_pl {V : E → ℝ} (hV : Continuous V) (hconv : ConvexOn ℝ Set.univ V)
    {τ : ℝ} (hτ : 0 < τ) (a : E) (b : ℝ) :
    QuadraticPrekopaLeindler (volume.withDensity fun x =>
      ENNReal.ofReal (Real.exp (b - V x - ‖x - a‖ ^ 2 / (2 * τ)))) τ := by
  intro t ht ht' u v w hu hv hw h
  let g (x : E) := b - V x - ‖x - a‖ ^ 2 / (2 * τ)
  let p (x : E) := ENNReal.ofReal (Real.exp (g x))
  have hp : Measurable p := by dsimp [p, g]; fun_prop
  have ht₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
  change (∫⁻ x, u x ∂volume.withDensity p) ^ _ * _ ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hp hu,
    lintegral_withDensity_eq_lintegral_mul _ hp hv,
    lintegral_withDensity_eq_lintegral_mul _ hp hw]
  refine volume_pl ht ht' (hp.mul hu) (hp.mul hv) (hp.mul hw) fun x y => ?_
  let z := (1 - t) • x + t • y
  let d := -(t * (1 - t) * ‖x - y‖ ^ 2 / (2 * τ))
  have hvxy := hconv.2 (Set.mem_univ x) (Set.mem_univ y) ht₀ ht.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hvxy
  have hq := GaussianLogSobolevWanted.convex_comb_norm_sq t (x - a) (y - a)
  have hza : (1 - t) • (x - a) + t • (y - a) = z - a := by dsimp [z]; module
  rw [hza, sub_sub_sub_cancel_right] at hq
  have hgxy : g x * (1 - t) + g y * t ≤ g z + d := by
    dsimp [g, d]
    change V z ≤ _ at hvxy
    field_simp [hτ.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hvxy) hτ.le]
  have hpz : p x ^ (1 - t) * p y ^ t ≤ p z * ENNReal.ofReal (Real.exp d) := by
    simp only [p, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ht₀,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ht.le, ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hgxy)
  simp only [Pi.mul_apply]
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht₀, ENNReal.mul_rpow_of_nonneg _ _ ht.le]
  calc _ = (p x ^ (1 - t) * p y ^ t) * (u x ^ (1 - t) * v y ^ t) := by ring
    _ ≤ (p z * ENNReal.ofReal (Real.exp d)) * (u x ^ (1 - t) * v y ^ t) := by gcongr
    _ = p z * (u x ^ (1 - t) * v y ^ t * ENNReal.ofReal (Real.exp d)) := by ring
    _ ≤ p z * w z := mul_le_mul_right (h x y) _
end

private lemma klDiv_comp_le_transportCost {X Y : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] {C : ℝ≥0∞}
    (hκ : ∀ x y, klDiv (κ x) (κ y) ≤ C * edist x y ^ (2 : ℝ))
    (ν μ : ProbabilityMeasure X) : klDiv (κ ∘ₘ (ν : Measure X)) (κ ∘ₘ (μ : Measure X)) ≤
      C * transportCost 2 ν μ := by
  obtain ⟨π, hπ, hc⟩ := exists_isCoupling_lintegral_eq_transportCost 2 ν μ
  let ρ : Measure (X × X) := π
  let K : Kernel (X × X) Y := κ.comap Prod.fst measurable_fst
  let L : Kernel (X × X) Y := κ.comap Prod.snd measurable_snd
  have hproj {g : X × X → X} (hg : Measurable g) :
      κ ∘ₘ (ρ.map g) = ((ρ ⊗ₘ κ.comap g hg).map Prod.snd) := by
    change _ = (ρ ⊗ₘ κ.comap g hg).snd
    rw [Measure.snd_compProd, ← Measure.deterministic_comp_eq_map hg, Measure.comp_assoc,
      Kernel.comp_deterministic_eq_comap]
  rw [hπ.1, hπ.2, hproj measurable_fst, hproj measurable_snd]
  calc klDiv ((ρ ⊗ₘ K).map Prod.snd) ((ρ ⊗ₘ L).map Prod.snd)
      ≤ klDiv (ρ ⊗ₘ K) (ρ ⊗ₘ L) := klDiv_map_le _ _ measurable_snd
    _ = ∫⁻ z, klDiv (κ z.1) (κ z.2) ∂ρ := klDiv_compProd_eq_lintegral ρ K L
    _ ≤ ∫⁻ z, C * edist z.1 z.2 ^ (2 : ℝ) ∂ρ := lintegral_mono fun z => hκ z.1 z.2
    _ = C * transportCost 2 ν μ := by rw [lintegral_const_mul _ (by fun_prop), ← hc]

open Matrix WithLp

private lemma klDiv_isotropicGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ} (hs : 0 < s) (x y : EuclideanSpace ℝ ι) :
    klDiv (multivariateGaussian x (s • (1 : Matrix ι ι ℝ))) (multivariateGaussian y (s • 1)) =
      ENNReal.ofReal (1 / (2 * s)) * edist x y ^ (2 : ℝ) := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have h : x = y := Subsingleton.elim ..
    simp [h]
  | inr hn =>
    let invS : Invertible s := invertibleOfNonzero hs.ne'
    rw [MathlibExt.InformationTheory.VectorGaussianKL.klDiv_multivariateGaussian_same_covariance
      x y _ (Matrix.PosDef.one.smul hs), Matrix.inv_smul (1 : Matrix ι ι ℝ) s (by simp),
      invOf_eq_inv,
      inv_one, smul_mulVec, one_mulVec, dotProduct_smul]
    have hi := real_inner_self_eq_norm_sq (x - y)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
    rw [hi, smul_eq_mul, ENNReal.rpow_two, edist_dist, ← ENNReal.ofReal_pow dist_nonneg,
      ← ENNReal.ofReal_mul (by positivity), dist_eq_norm]
    congr 1
    ring

private noncomputable def gaussianChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℝ) : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun x := multivariateGaussian x (s • 1)
  measurable' := measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)

private instance gaussianChannel_isMarkovKernel {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℝ) :
    IsMarkovKernel (gaussianChannel (ι := ι) s) := ⟨fun x => by
  change IsProbabilityMeasure (multivariateGaussian x _)
  infer_instance⟩

private lemma exists_channel_density {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ}
    (hs : 0 < s) : ∃ b : ℝ, ∀ x : EuclideanSpace ℝ ι,
      gaussianChannel s x = volume.withDensity fun y =>
        ENNReal.ofReal (Real.exp (b - ‖y - x‖ ^ 2 / (2 * s))) := by
  let S : Matrix ι ι ℝ := s • 1
  have hS : S.PosDef := Matrix.PosDef.one.smul hs
  let c := ((√(2 * Real.pi)) ^ Fintype.card ι)⁻¹ * (√S.det)⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity [hS.det_pos]
  refine ⟨Real.log c, fun x => ?_⟩
  change multivariateGaussian x S = _
  rw [MetaMathlibExt.multivariateGaussian_eq_withDensity x hS]
  congr 1
  funext y
  congr 1
  change c * Real.exp (-(ofLp (y - x) ⬝ᵥ S⁻¹ *ᵥ ofLp (y - x)) / 2) = _
  rw [sub_eq_add_neg (Real.log c), Real.exp_add, Real.exp_log hc]
  let invS : Invertible s := invertibleOfNonzero hs.ne'
  have hi := real_inner_self_eq_norm_sq (y - x)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
  dsimp only [S]
  rw [Matrix.inv_smul (1 : Matrix ι ι ℝ) s (by simp), invOf_eq_inv, inv_one,
    smul_mulVec, one_mulVec, dotProduct_smul, hi, smul_eq_mul]
  congr 2
  ring

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma klDiv_withDensity_eq (m : Measure X) [IsFiniteMeasure m]
    {g : X → ℝ≥0∞} (hg : Measurable g) [IsFiniteMeasure (m.withDensity g)] :
    klDiv (m.withDensity g) m = ∫⁻ x, ENNReal.ofReal (klFun (g x).toReal) ∂m := by
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
  exact lintegral_congr_ae ((Measure.rnDeriv_withDensity m hg).mono fun x hx =>
    congrArg (fun v : ℝ≥0∞ => ENNReal.ofReal (klFun v.toReal)) hx)

private lemma channel_density (K : Kernel X Y)
    (m : Measure X) [SFinite m] (vol : Measure Y) [SFinite vol]
    {k : X → Y → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    (hK : ∀ x, K x = vol.withDensity (k x)) :
    K ∘ₘ m = vol.withDensity fun y => ∫⁻ x, k x y ∂m := by
  ext s hs
  rw [Measure.bind_apply hs K.aemeasurable, withDensity_apply _ hs]
  simp_rw [hK, withDensity_apply _ hs]
  exact lintegral_lintegral_swap hk.aemeasurable

-- Integrating the conditional laws against the output recovers the input marginal.
private lemma posterior_average (m : Measure X) [SFinite m]
    (vol : Measure Y) [SFinite vol] {k : X → Y → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    (d : Y → ℝ≥0∞) (hd : Measurable d) (hd0 : ∀ y, d y ≠ 0) (hdf : ∀ y, d y ≠ ⊤)
    (hn : ∀ x, ∫⁻ y, k x y ∂vol = 1) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, ∫⁻ x, g x ∂m.withDensity (fun x => k x y / d y) ∂(vol.withDensity d)) =
      ∫⁻ x, g x ∂m := by
  have hk' (y : Y) : Measurable fun x => k x y / d y :=
    (hk.comp measurable_prodMk_right).div_const _
  simp_rw [lintegral_withDensity_eq_lintegral_mul m (hk' _) hg]
  have hi : Measurable (fun y => ∫⁻ x, (k x y / d y) * g x ∂m) :=
    ((hk.div (hd.comp measurable_snd)).mul (hg.comp measurable_fst)).lintegral_prod_left'
  simp only [Pi.mul_apply]
  rw [lintegral_withDensity_eq_lintegral_mul vol hd hi]
  simp only [Pi.mul_apply]
  calc _ = ∫⁻ y, ∫⁻ x, k x y * g x ∂m ∂vol := by
          refine lintegral_congr fun y => ?_
          rw [← lintegral_const_mul (d y)
            (show Measurable (fun x => k x y / d y * g x) from (hk' y).mul hg)]
          apply lintegral_congr
          intro x
          rw [← mul_assoc, mul_comm (d y) (k x y / d y), ENNReal.div_mul_cancel (hd0 y) (hdf y)]
    _ = ∫⁻ x, ∫⁻ y, k x y * g x ∂vol ∂m := (lintegral_lintegral_swap
          (hk.mul (hg.comp measurable_fst)).aemeasurable).symm
    _ = _ := lintegral_congr fun x => by
          rw [lintegral_mul_const (g x)
            (show Measurable (k x) from hk.comp measurable_prodMk_left), hn, one_mul]

-- Apply the conditional entropy estimate at each output and then integrate.
private lemma channel_entropy_bound (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    {F : X → ℝ≥0∞} (hF : Measurable F) (hν : ν = μ.withDensity F)
    (K : Kernel X Y) [IsMarkovKernel K] (vol : Measure Y) [SFinite vol]
    {k : X → Y → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    (hK : ∀ x, K x = vol.withDensity (k x)) (hk0 : ∀ x y, k x y ≠ 0)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hkb : ∀ x y, k x y ≤ B)
    {g : X → ℝ≥0∞} (hg : Measurable g) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hcond : ∀ (y : Y) (p : Measure X),
      p = μ.withDensity (fun x => k x y / ∫⁻ a, k a y ∂μ) → IsProbabilityMeasure p →
      (∫⁻ x, F x ∂p) ≠ ⊤ → (∫⁻ x, k x y ∂μ) ≠ 0 → (∫⁻ x, k x y ∂μ) ≠ ⊤ →
      (∫⁻ x, ENNReal.ofReal (klFun (F x).toReal) ∂p) ≤
        ENNReal.ofReal (klFun (∫⁻ x, F x ∂p).toReal) + C * ∫⁻ x, g x ∂p) :
    klDiv ν μ ≤ klDiv (K ∘ₘ ν) (K ∘ₘ μ) + C * ∫⁻ x, g x ∂μ := by
  let d (y : Y) := ∫⁻ x, k x y ∂μ
  let n (y : Y) := ∫⁻ x, k x y ∂ν
  have hd : Measurable d := hk.lintegral_prod_left'
  have hn : Measurable n := hk.lintegral_prod_left'
  have hy (y : Y) : Measurable (fun x => k x y) := hk.comp measurable_prodMk_right
  have hnorm (x : X) : ∫⁻ y, k x y ∂vol = 1 := by
    simpa only [hK, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
      (measure_univ (μ := K x))
  have hd0 (y : Y) : d y ≠ 0 := by
    dsimp only [d]
    rw [ne_eq, lintegral_eq_zero_iff (hy y)]
    intro h
    obtain ⟨x, hx⟩ := h.exists
    exact hk0 x y hx
  have hdf (y : Y) : d y ≠ ⊤ := ne_top_of_le_ne_top hB <| calc
    _ ≤ ∫⁻ _ : X, B ∂μ := lintegral_mono fun x => hkb x y
    _ = _ := by simp
  have hnf (y : Y) : n y ≠ ⊤ := ne_top_of_le_ne_top hB <| calc
    _ ≤ ∫⁻ _ : X, B ∂ν := lintegral_mono fun x => hkb x y
    _ = _ := by simp
  let p (y : Y) := μ.withDensity (fun x => k x y / d y)
  have hp (y : Y) : IsProbabilityMeasure (p y) := ⟨by
    dsimp only [p]
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, div_eq_mul_inv,
      lintegral_mul_const _ (hy y)]
    exact ENNReal.mul_inv_cancel (hd0 y) (hdf y)⟩
  have hmarg (y : Y) : ∫⁻ x, F x ∂p y = n y / d y := by
    dsimp only [p, n]
    rw [lintegral_withDensity_eq_lintegral_mul _ ((hy y).div_const _) hF, hν,
      lintegral_withDensity_eq_lintegral_mul _ hF (hy y), div_eq_mul_inv,
      ← lintegral_mul_const _ (hF.mul (hy y))]
    exact lintegral_congr fun x => by simp [div_eq_mul_inv, mul_comm, mul_assoc]
  let q (y : Y) := n y / d y
  have hq : Measurable q := hn.div hd
  have hKd : K ∘ₘ μ = vol.withDensity d := channel_density K μ vol hk hK
  have hKn : K ∘ₘ ν = (K ∘ₘ μ).withDensity q := by
    rw [channel_density K ν vol hk hK, hKd, ← withDensity_mul vol hd hq]
    congr 1
    funext y
    change n y = d y * (n y / d y)
    rw [mul_comm, ENNReal.div_mul_cancel (hd0 y) (hdf y)]
  let H (r : ℝ≥0∞) := ENNReal.ofReal (klFun r.toReal)
  have hH : Measurable H :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp ENNReal.measurable_toReal)
  have hkl {m₁ m₂ : Measure X} [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
      (h : m₁ = m₂.withDensity F) : klDiv m₁ m₂ = ∫⁻ x, H (F x) ∂m₂ := by
    subst m₁
    exact klDiv_withDensity_eq m₂ hF
  have hkl' : klDiv (K ∘ₘ ν) (K ∘ₘ μ) = ∫⁻ y, H (q y) ∂(K ∘ₘ μ) := by
    have fin : IsFiniteMeasure ((K ∘ₘ μ).withDensity q) :=
      hKn ▸ inferInstanceAs (IsFiniteMeasure (K ∘ₘ ν))
    rw [hKn, klDiv_withDensity_eq _ hq]
  have avg {u : X → ℝ≥0∞} (hu : Measurable u) :
      (∫⁻ y, ∫⁻ x, u x ∂p y ∂(K ∘ₘ μ)) = ∫⁻ x, u x ∂μ := by
    rw [hKd]; exact posterior_average μ vol hk d hd hd0 hdf hnorm hu
  rw [hkl hν, hkl', ← avg (u := fun x => H (F x)) (hH.comp hF)]
  refine (lintegral_mono fun y => hcond y (p y) rfl (hp y)
    (by rw [hmarg]; exact ENNReal.div_ne_top (hnf _) (hd0 _)) (hd0 y) (hdf y)).trans_eq ?_
  simp_rw [hmarg]
  change (∫⁻ y, H (q y) + C * ∫⁻ x, g x ∂p y ∂(K ∘ₘ μ)) = _
  rw [lintegral_add_left (show Measurable (fun y => H (q y)) from hH.comp hq),
    lintegral_const_mul' _ _ hC, avg hg]
end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma posterior_pl_of_normalize {V : E → ℝ} (hV : Continuous V)
    (hconv : ConvexOn ℝ Set.univ V) {s : ℝ} (hs : 0 < s) (b : ℝ) (a : E)
    {d : ℝ≥0∞} (hd0 : d ≠ 0) (hdf : d ≠ ⊤) (m : Measure E)
    (hm : m = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-V x))) :
    QuadraticPrekopaLeindler (m.withDensity fun x =>
      ENNReal.ofReal (Real.exp (b - ‖x - a‖ ^ 2 / (2 * s))) / d) s := by
  have hd : 0 < d.toReal := ENNReal.toReal_pos hd0 hdf
  let u (x : E) := ENNReal.ofReal (Real.exp (-V x))
  let v (x : E) := ENNReal.ofReal (Real.exp (b - ‖x - a‖ ^ 2 / (2 * s))) / d
  have hu : Measurable u := by dsimp [u]; fun_prop
  have hv : Measurable v := by dsimp [v]; fun_prop
  change m = volume.withDensity u at hm
  change QuadraticPrekopaLeindler (m.withDensity v) s
  rw [hm, ← withDensity_mul volume hu hv]
  have hev : u * v = fun x => ENNReal.ofReal
      (Real.exp (b - Real.log d.toReal - V x - ‖x - a‖ ^ 2 / (2 * s))) := by
    funext x
    have harg : b - Real.log d.toReal - V x - ‖x - a‖ ^ 2 / (2 * s) =
        -V x + ((b - ‖x - a‖ ^ 2 / (2 * s)) - Real.log d.toReal) := by ring
    rw [harg, Real.exp_add, Real.exp_sub _ (Real.log d.toReal), Real.exp_log hd,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_div_of_pos hd,
      ENNReal.ofReal_toReal hdf]
    rfl
  rw [hev]
  intro t
  exact posterior_pl hV hconv hs a (b - Real.log d.toReal) (t := t)

-- Split entropy across a Gaussian channel of variance `s`.
private lemma hwi_additive {V f : E → ℝ} (hV : Continuous V) (hconv : ConvexOn ℝ Set.univ V)
    (μ ν : ProbabilityMeasure E)
    (hμ : (μ : Measure E) = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-V x)))
    (hf : ContDiff ℝ ∞ f) (hfpos : ∀ x, 0 < f x)
    (hν : (ν : Measure E) = (μ : Measure E).withDensity fun x => ENNReal.ofReal (f x))
    {s : ℝ} (hs : 0 < s) :
    klDiv (ν : Measure E) (μ : Measure E) ≤
      ENNReal.ofReal (1 / (2 * s)) * wasserstein 2 ν μ ^ (2 : ℝ) +
      ENNReal.ofReal (s / 2) *
        ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) ∂(μ : Measure E) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  let Y := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let K : Kernel E Y := (gaussianChannel s).comap e e.continuous.measurable
  obtain ⟨b, hb⟩ := exists_channel_density (ι := Fin (Module.finrank ℝ E)) hs
  let k (x : E) (y : Y) := ENNReal.ofReal (Real.exp (b - ‖x - e.symm y‖ ^ 2 / (2 * s)))
  have hk : Measurable (Function.uncurry k) := by
    dsimp only [Function.uncurry, k]; fun_prop
  have hK (x : E) : K x = volume.withDensity (k x) := by
    change gaussianChannel s (e x) = _
    rw [hb]
    congr 1
    funext y
    have hd : ‖y - e x‖ = ‖x - e.symm y‖ := by
      rw [← e.symm.norm_map (y - e x), map_sub, e.symm_apply_apply, norm_sub_rev]
    simp only [k, hd]
  have hsm : klDiv (K ∘ₘ (ν : Measure E)) (K ∘ₘ (μ : Measure E)) ≤
      ENNReal.ofReal (1 / (2 * s)) * wasserstein 2 ν μ ^ (2 : ℝ) := by
    rw [wasserstein, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    refine klDiv_comp_le_transportCost K (fun x y => ?_) ν μ
    exact (klDiv_isotropicGaussian hs (e x) (e y)).le.trans_eq (by rw [e.isometry x y])
  have hfm := hf.continuous.measurable
  have hg : Measurable (fun x => ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x)) := by
    fun_prop
  refine (channel_entropy_bound (μ : Measure E) (ν : Measure E) hfm.ennreal_ofReal hν K volume hk hK
    (fun x y => by dsimp only [k]; positivity)
    (B := ENNReal.ofReal (Real.exp b)) ENNReal.ofReal_ne_top
    (fun x y => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_self _ (by positivity))))
    hg (ENNReal.ofReal (s / 2)) ENNReal.ofReal_ne_top ?_).trans (add_le_add_left hsm _)
  intro y p hp hpProb hpInt hd0 hdf
  have hpl : QuadraticPrekopaLeindler p s := hp.symm ▸
    posterior_pl_of_normalize hV hconv hs b (e.symm y) hd0 hdf _ hμ
  have hi := (lintegral_ofReal_ne_top_iff_integrable (μ := p) hf.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (hfpos x).le)).mp hpInt
  have h := hpl.lintegral_klFun_le hs hf hfpos hi
  simpa only [ENNReal.toReal_ofReal (hfpos _).le, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => (hfpos x).le),
    ENNReal.toReal_ofReal (integral_nonneg fun x => (hfpos x).le)] using h

end

private lemma hwi_optimize {H W I : ℝ≥0∞} (hW : W ≠ 0) (hI : I ≠ 0)
    (h : ∀ s : ℝ, 0 < s → H ≤ ENNReal.ofReal (1 / (2 * s)) * W ^ (2 : ℝ) +
      ENNReal.ofReal (s / 2) * I) : H ≤ W * I ^ (1 / 2 : ℝ) := by
  let R := I ^ (1 / 2 : ℝ)
  have hR0 : R ≠ 0 := fun h0 => hI ((ENNReal.rpow_eq_zero_iff_of_pos (by norm_num)).mp h0)
  by_cases hWt : W = ⊤
  · change H ≤ W * R
    rw [hWt, ENNReal.top_mul hR0]
    exact le_top
  by_cases hIt : I = ⊤
  · simp [hIt, ENNReal.mul_top hW]
  have hRt : R ≠ ⊤ := fun ht => hIt ((ENNReal.rpow_eq_top_iff_of_pos (by norm_num)).mp ht)
  have hR : 0 < R.toReal := ENNReal.toReal_pos hR0 hRt
  have hWp : 0 < W.toReal := ENNReal.toReal_pos hW hWt
  let s := W.toReal / R.toReal
  have hs : 0 < s := div_pos hWp hR
  have hsq : R ^ 2 = I := by
    rw [← ENNReal.rpow_two]; dsimp only [R]; rw [← ENNReal.rpow_mul]; norm_num
  refine (h s hs).trans_eq ?_
  change _ = W * R
  rw [← hsq, ENNReal.rpow_two, ← ENNReal.ofReal_toReal hWt, ← ENNReal.ofReal_toReal hRt,
    ← ENNReal.ofReal_pow hWp.le, ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hWp.le]
  congr 1
  dsimp only [s]
  field_simp
  ring

private lemma density_one_of_fisher_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (m : Measure E) [IsProbabilityMeasure m] (hac : volume ≪ m) (hf : ContDiff ℝ ∞ f)
    (hfi : ∫ x, f x ∂m = 1)
    (h : (∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) ∂m) = 0) : f = fun _ => 1 := by
  have hdc := hf.continuous_fderiv (by simp)
  have hm : Measurable (fun x => ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x)) :=
    (hdc.measurable.eNorm.pow_const _).div hf.continuous.measurable.ennreal_ofReal
  have hd : fderiv ℝ f =ᵐ[volume] 0 := by
    filter_upwards [hac.ae_le ((lintegral_eq_zero_iff hm).mp h)] with x hx
    change ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) = 0 at hx
    change fderiv ℝ f x = 0
    have hnorm : ‖fderiv ℝ f x‖ₑ = 0 := by simpa [ENNReal.div_eq_zero_iff] using hx
    rw [← ofReal_norm, ENNReal.ofReal_eq_zero] at hnorm
    exact norm_le_zero_iff.mp hnorm
  have he := Measure.eq_of_ae_eq hd hdc continuous_const
  have hconst : f = fun _ => f 0 := funext fun x => is_const_of_fderiv_eq_zero
    (hf.differentiable (by simp)) (fun z => congrFun he z) x 0
  rw [hconst] at hfi ⊢
  simpa using congrArg (fun r : ℝ => fun _ : E => r) hfi


/-- **HWI inequality (Otto–Villani), nonnegative curvature.** Let `V : E → ℝ` be a smooth
(`C^∞`) convex function on a finite-dimensional real inner product space with `μ = e^{-V} dx` a
probability measure. For every smooth (`C^∞`) positive `f` with `∫ f dμ = 1`, writing `ν = f μ`,

`∫ f log f dμ ≤ W₂(ν, μ) · (∫ |∇f|² / f dμ)^{1/2}`,

relative entropy `H = KL(ν ‖ μ)` bounded by the Wasserstein distance `W` times the square root
of the Fisher information `I` (M. Ledoux, *Heat flows, geometric and functional inequalities*,
Proceedings of the ICM, Seoul 2014, Theorem 4.1, under `CD(0, ∞)`, which on `ℝⁿ` with
`e^{-V} dx` is the convexity of `V`; originally F. Otto and C. Villani, J. Funct. Anal. 173
(2000)). -/
public theorem klDiv_le_wasserstein_mul_sqrt_fisher {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} (hV : ContDiff ℝ ∞ V) (hVconv : ConvexOn ℝ Set.univ V)
    (μ : ProbabilityMeasure E)
    (hμ : (μ : Measure E) = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-V x)))
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfpos : ∀ x, 0 < f x)
    (hfint : ∫ x, f x ∂(μ : Measure E) = 1)
    (ν : ProbabilityMeasure E)
    (hν : (ν : Measure E) = (μ : Measure E).withDensity fun x => ENNReal.ofReal (f x)) :
    klDiv (ν : Measure E) (μ : Measure E) ≤
      wasserstein 2 ν μ *
        (∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) ∂(μ : Measure E)) ^ (1 / 2 : ℝ) := by
  let W := wasserstein 2 ν μ
  let I := ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) ∂(μ : Measure E)
  change _ ≤ W * I ^ (1 / 2 : ℝ)
  by_cases hW : W = 0
  · obtain rfl := eq_of_wasserstein_eq_zero (by norm_num : (1 : ℝ) ≤ 2) hW
    simp
  by_cases hI : I = 0
  · have hac : volume ≪ (μ : Measure E) := by
      rw [hμ]
      exact withDensity_absolutelyContinuous'
        ((Real.continuous_exp.comp hV.continuous.neg).measurable.ennreal_ofReal.aemeasurable)
        (ae_of_all _ fun x => by positivity)
    have hone := density_one_of_fisher_zero (μ : Measure E) hac hf hfint hI
    have he : (ν : Measure E) = (μ : Measure E) := by simpa [hone] using hν
    simp [he]
  exact hwi_optimize hW hI fun s hs => hwi_additive hV.continuous hVconv μ ν hμ hf hfpos hν hs

end MathlibExt.Probability.OttoVillaniWanted

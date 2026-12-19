/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import MathlibExt.Probability.Distributions.GaussianL2Limit
import MathlibExt.Probability.Statistics.Contiguity
import Mathlib.Tactic

/-!
# Cameron–Martin translation dichotomy

Test a translation against continuous linear observations, measured in their Gaussian $L^2$
norm. A bounded shift has a Riesz representative in the closed span of the observations.
If the bound fails, normalized observations separate the two laws on a Borel linear subspace.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal RealInnerProductSpace ProbabilityTheory

namespace ProbabilityTheory.GaussianTranslation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsGaussian μ]

private def embed : StrongDual ℝ E →ₗ[ℝ] Lp ℝ 2 μ where
  toFun L := (IsGaussian.memLp_dual μ L 2 (by simp)).toLp L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma coe_embed (L : StrongDual ℝ E) : ⇑(embed μ L) =ᵐ[μ] L :=
  (IsGaussian.memLp_dual μ L 2 (by simp)).coeFn_toLp
private abbrev H := (LinearMap.range (embed μ)).topologicalClosure
omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma inH (L : StrongDual ℝ E) : embed μ L ∈ H μ :=
  subset_closure (show embed μ L ∈ LinearMap.range (embed μ) from ⟨L, rfl⟩)

private lemma moment {S : Type*} [MeasurableSpace S] (μ : Measure S) (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma var_embed (hc : (∫ x, x ∂μ) = 0) (L : StrongDual ℝ E) :
    Var[L; μ] = ‖embed μ L‖^2 := by
  rw [← real_inner_self_eq_norm_sq, moment, variance_eq_sub (IsGaussian.memLp_dual μ L 2 (by simp)),
    IsGaussian.integral_dual, hc, map_zero]
  simp only [Pi.pow_apply, zero_pow (by decide : 2 ≠ 0), sub_zero, sq]
  apply integral_congr_ae; filter_upwards [coe_embed μ L] with x hx; rw [hx]

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma score (h : E) {C : ℝ} (hb : ∀ L : StrongDual ℝ E, |L h| ≤ C * ‖embed μ L‖) :
    ∃ G : Lp ℝ 2 μ, G ∈ H μ ∧ ∀ L : StrongDual ℝ E, ⟪G, embed μ L⟫ = L h := by
  let A := embed μ
  let S := LinearMap.range A
  choose P hP using (fun x : S ↦ x.property)
  have uniq {L M : StrongDual ℝ E} (he : A L = A M) : L h = M h := by
    have h0 : A (L - M) = 0 := by rw [map_sub, he, sub_self]
    have hh := hb (L - M); change |L h - M h| ≤ C * ‖A (L - M)‖ at hh
    rw [h0, norm_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at hh; exact hh
  -- Evaluation at h descends to the range, even if some observations vanish almost surely.
  let f : S →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ P x h
      map_add' := fun x y ↦ by
        change P (x + y) h = (P x + P y) h
        exact uniq (by rw [hP, map_add, hP, hP]; rfl)
      map_smul' := fun a x ↦ by
        change P (a • x) h = (a • P x) h
        exact uniq (by rw [hP, map_smul, hP]; rfl) }
  let F := f.mkContinuous C (fun x ↦ by
    change |P x h| ≤ C * ‖x.val‖; rw [← hP x]; exact hb _)
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq S F
  let v := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm g
  let T := H μ
  have : CompleteSpace T := S.isClosed_topologicalClosure.completeSpace_coe
  refine ⟨T.starProjection v, T.starProjection_apply_mem _, fun L ↦ ?_⟩
  have hh := T.starProjection_inner_eq_zero v (A L) (inH μ L)
  rw [inner_sub_left, sub_eq_zero] at hh
  rw [← hh, InnerProductSpace.toDual_symm_apply, hg ⟨A L, ⟨L, rfl⟩⟩]
  exact uniq (hP ⟨A L, ⟨L, rfl⟩⟩)

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma approximants {G : Lp ℝ 2 μ} (hG : G ∈ H μ) :
    ∃ L : ℕ → StrongDual ℝ E, Tendsto (fun n ↦ embed μ (L n)) atTop (𝓝 G) := by
  obtain ⟨f, hf, ht⟩ := mem_closure_iff_seq_limit.1 hG
  choose L hL using hf; exact ⟨L, by simpa only [hL] using ht⟩

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma gauss {G : Lp ℝ 2 μ} (hG : G ∈ H μ) : HasGaussianLaw (⇑G) μ := by
  obtain ⟨L, hL⟩ := approximants μ hG
  apply HasGaussianLaw.of_tendsto_eLpNorm_real (X := fun n ↦ ⇑(embed μ (L n)))
    (fun n ↦ (IsGaussian.hasGaussianLaw (X := (L n)) (by fun_prop)).congr (coe_embed μ (L n)).symm)
    (Lp.aestronglyMeasurable G)
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hL

private lemma centered {G : Lp ℝ 2 μ} (hc : (∫ x, x ∂μ) = 0) (hG : G ∈ H μ) : ∫ x, G x ∂μ = 0 := by
  let one := (memLp_const (1 : ℝ) : MemLp _ 2 μ).toLp _
  have he (g : Lp ℝ 2 μ) : ⟪one, g⟫ = ∫ x, g x ∂μ := by
    rw [moment]; apply integral_congr_ae
    filter_upwards [(memLp_const (1 : ℝ) : MemLp _ 2 μ).coeFn_toLp] with x hx
    change one x = 1 at hx; rw [hx, one_mul]
  obtain ⟨L, hL⟩ := approximants μ hG
  have ht := (tendsto_const_nhds (x := one)).inner (𝕜 := ℝ) hL
  simp_rw [he] at ht; apply tendsto_nhds_unique ht; apply tendsto_const_nhds.congr; intro n
  rw [integral_congr_ae (coe_embed μ (L n)), IsGaussian.integral_dual, hc, map_zero]

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma joint {G : Lp ℝ 2 μ} (hG : G ∈ H μ) (L : StrongDual ℝ E) :
    HasGaussianLaw (fun x ↦ (L x, G x)) μ := by
  let X (x : E) := (L x, G x)
  have hm : AEMeasurable X μ :=
    L.continuous.measurable.aemeasurable.prodMk (Lp.aestronglyMeasurable G).aemeasurable
  refine ⟨hm, isGaussian_of_isGaussian_map fun q ↦ ?_⟩
  let a := q (1, 0); let b := q (0, 1)
  let v := a • embed μ L + b • G
  have hv : v ∈ H μ := (H μ).add_mem ((H μ).smul_mem a (inH μ L)) ((H μ).smul_mem b hG)
  have he : (q ∘ X) =ᵐ[μ] ⇑v := by
    filter_upwards [Lp.coeFn_add (a • embed μ L) (b • G), Lp.coeFn_smul a (embed μ L),
      Lp.coeFn_smul b G, coe_embed μ L] with x h1 h2 h3 h4
    change q (L x, G x) = _
    rw [show (L x, G x) = L x • (1, 0) + G x • (0, 1) by simp, map_add, map_smul, map_smul]
    change _ = (a • embed μ L + b • G : Lp ℝ 2 μ) x
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4]; dsimp [a, b]; ring
  rw [q.measurable.aemeasurable.map_map_of_aemeasurable hm, Measure.map_congr he]
  exact (gauss μ hv).isGaussian_map

private lemma weight_law {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} {ν : Measure F} {X : Ω → F} (hX : HasLaw X ν P) {w : F → ℝ≥0∞}
    (hw : Measurable w) : HasLaw X (ν.withDensity w) (P.withDensity (w ∘ X)) := by
  have hm := hX.aemeasurable.mono_ac (withDensity_absolutelyContinuous P (w ∘ X))
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map' hf.aemeasurable hm]
  change (∫⁻ x, (f ∘ X) x ∂P.withDensity (w ∘ X)) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ (hw.comp_aemeasurable hX.aemeasurable)
    (hf.comp_aemeasurable hX.aemeasurable), lintegral_withDensity_eq_lintegral_mul _ hw hf]
  exact hX.lintegral_comp (hw.mul hf).aemeasurable

private abbrev density (v x : ℝ) := ENNReal.ofReal (exp (x - v / 2))

private lemma tilt_gaussian (v : ℝ≥0) : (gaussianReal 0 v).withDensity (density v) =
    gaussianReal (v : ℝ) v := by
  simpa [density] using
    MathlibExt.Probability.Statistics.Contiguity.gaussianReal_withDensity_exp 1 v

omit [CompleteSpace E] in
private lemma tilt_proj {G : E → ℝ} {v : ℝ≥0} (hG : HasLaw G (gaussianReal 0 v) μ)
    (hj : ∀ L : StrongDual ℝ E, HasGaussianLaw (fun x ↦ (L x, G x)) μ)
    {h : E} (hcov : ∀ L : StrongDual ℝ E, cov[L, G; μ] = L h) (L : StrongDual ℝ E) :
    (μ.withDensity (density v ∘ G)).map L = μ.map (fun x ↦ L x + L h) := by
  let a := L h / (v : ℝ)
  have hvar : Var[G; μ] = v := hG.variance_eq.trans variance_id_gaussianReal
  have hav : a * (v : ℝ) = L h := by
    by_cases hv : v = 0
    · subst v; have hg0 : G =ᵐ[μ] fun _ ↦ 0 := by
        apply (hG.ae_iff (p := (· = 0)) (measurableSet_setOfPred.1 (measurableSet_singleton _))).2
        simp [gaussianReal_zero_var]
      rw [← hcov L, covariance_eq_sub (IsGaussian.memLp_dual μ L 2 (by simp))
        hG.hasGaussianLaw.memLp_two,
        integral_congr_ae hg0]
      have he : (⇑L * G) =ᵐ[μ] 0 := hg0.mono fun x hx ↦ by simp [Pi.mul_apply, hx]
      rw [integral_congr_ae he]; simp
    · exact div_mul_cancel₀ _ (by exact_mod_cast hv)
  -- The tilt changes the score mean by v and leaves its independent regression residual alone.
  let R (x : E) := L x - a * G x
  have hm : AEMeasurable R μ :=
    L.measurable.aemeasurable.sub (aemeasurable_const.mul hG.aemeasurable)
  have hpair : HasGaussianLaw (fun x ↦ (R x, G x)) μ := (hj L).map_fun
    ((ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hc : cov[R, G; μ] = 0 := by
    dsimp only [R]; rw [covariance_fun_sub_left (IsGaussian.memLp_dual μ L 2 (by simp))
      (hG.hasGaussianLaw.memLp_two.const_mul _) hG.hasGaussianLaw.memLp_two,
      covariance_const_mul_left,
      covariance_self hG.aemeasurable, hvar, hav, hcov, sub_self]
  have law := (hpair.indepFun_of_covariance_eq_zero hc).hasLaw_prod (hasLaw_map hm) hG
  have hw : Measurable (density v) := by unfold density; fun_prop
  have shifted := weight_law law (hw.comp measurable_snd)
  simp only [Function.comp_def] at shifted
  rw [← prod_withDensity_right hw, tilt_gaussian] at shifted
  have htr : MeasurePreserving (fun y : ℝ ↦ y + (v : ℝ)) (gaussianReal 0 v) (gaussianReal v v) :=
    ⟨by fun_prop, by simp [gaussianReal_map_add_const]⟩
  have hh := ((MeasurePreserving.id (μ.map R)).prod htr).hasLaw.comp law
  let total (z : ℝ × ℝ) := z.1 + a * z.2
  have ht : Measurable total := by dsimp [total]; fun_prop
  have hl := (shifted.identDistrib hh).comp ht
  have h1 : total ∘ (fun x ↦ (R x, G x)) = L := by ext x; dsimp [total, R]; ring
  have h2 : total ∘ (Prod.map id (fun y : ℝ ↦ y + (v : ℝ)) ∘ fun x ↦ (R x, G x)) =
      fun x ↦ L x + L h := by
    ext x; dsimp [total, R]; rw [mul_add, hav]; ring
  have he := hl.map_eq
  change (μ.withDensity (density v ∘ G)).map (total ∘ fun x ↦ (R x, G x)) =
    μ.map (total ∘ (Prod.map id (fun y : ℝ ↦ y + (v : ℝ)) ∘ fun x ↦ (R x, G x))) at he
  rwa [h1, h2] at he

private lemma change_measure (hc : (∫ x, x ∂μ) = 0) (h : E) {G : Lp ℝ 2 μ} (hG : G ∈ H μ)
    (hrep : ∀ L : StrongDual ℝ E, ⟪G, embed μ L⟫ = L h) :
    HasLaw (⇑G) (gaussianReal 0 (‖G‖^2).toNNReal) μ ∧
      μ.map (· + h) = μ.withDensity (density (‖G‖^2) ∘ G) := by
  have hm := centered μ hc hG
  have hv : Var[⇑G; μ] = ‖G‖^2 := by
    rw [variance_eq_sub (Lp.memLp G), hm, ← real_inner_self_eq_norm_sq, moment]
    simp only [Pi.pow_apply, zero_pow (by decide : 2 ≠ 0), sub_zero, sq]
  have law : HasLaw (⇑G) (gaussianReal 0 (‖G‖^2).toNNReal) μ := by
    refine ⟨(gauss μ hG).aemeasurable, ?_⟩; rw [(gauss μ hG).map_eq_gaussianReal, hm, hv]
  have hcov (L : StrongDual ℝ E) : cov[L,⇑G; μ] = L h := by
    rw [covariance_eq_sub (IsGaussian.memLp_dual μ L 2 (by simp)) (Lp.memLp G),
      hm, mul_zero, sub_zero,
      ← hrep L, real_inner_comm, moment]; apply integral_congr_ae
    filter_upwards [coe_embed μ L] with x he; simp [he]
  let v := (‖G‖^2).toNNReal
  have he : (v : ℝ) = ‖G‖^2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hweight := weight_law law (w := density v) (by unfold density; fun_prop)
  rw [tilt_gaussian] at hweight
  have := hweight.isProbabilityMeasure
  refine ⟨law, ?_⟩; rw [← he]
  apply Measure.ext_of_charFunDual; funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.measurable (show Measurable (fun x : E ↦ x + h) by fun_prop),
    tilt_proj μ law (joint μ hG) hcov]
  congr 2; ext x; exact L.map_add x h

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma separating_space (h : E)
    (hb : ¬ ∃ C : ℝ, ∀ L : StrongDual ℝ E, |L h| ≤ C * ‖embed μ L‖) :
    ∃ S : Submodule ℝ E, MeasurableSet (S : Set E) ∧ (∀ᵐ x ∂μ, x ∈ S) ∧ h ∉ S := by
  have ex (n : ℕ) : ∃ L : StrongDual ℝ E, L h = 1 ∧ ‖embed μ L‖ ≤ 1 / ((n : ℝ) + 1) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have fail : ¬ ∀ L : StrongDual ℝ E, |L h| ≤ (n + 1) * ‖embed μ L‖ := fun H ↦ hb ⟨_, H⟩
    push Not at fail; obtain ⟨L, hL⟩ := fail
    have hp : 0 < |L h| := lt_of_le_of_lt (mul_nonneg hn.le (norm_nonneg _)) hL
    refine ⟨(L h)⁻¹ • L, by simp [(abs_pos.1 hp)], ?_⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv]; apply (le_div_iff₀ hn).2
    rw [mul_assoc, inv_mul_le_iff₀ hp]; linarith
  choose L hv hnorm using ex
  have ht : Tendsto (fun n ↦ embed μ (L n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ L (k n) x) atTop (𝓝 0) := by
    filter_upwards [hk, ae_all_iff.2 fun n ↦ coe_embed μ (L (k n)), Lp.coeFn_zero ℝ 2 μ]
      with x hx he hz
    rw [hz] at hx; exact hx.congr fun n ↦ he n
  -- One subsequence gives a Borel linear space on which the observations tend to zero.
  let S : Submodule ℝ E :=
    { carrier := {x : E | Tendsto (fun n ↦ L (k n) x) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        simpa only [Set.mem_ofPred_eq, map_add, zero_add] using hx.add hy
      smul_mem' := fun c x hx ↦ by
        simpa only [Set.mem_ofPred_eq, map_smul, smul_zero] using hx.const_smul c }
  refine ⟨S, measurableSet_tendsto _ (fun n ↦ (L (k n)).measurable), hlim, ?_⟩
  intro hh
  have h1 : Tendsto (fun n ↦ L (k n) h) atTop (𝓝 1) := by simp only [hv]; exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hh h1)

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma separate (h : E) (hb : ¬ ∃ C : ℝ, ∀ L : StrongDual ℝ E, |L h| ≤ C * ‖embed μ L‖) :
    μ.map (· + h) ⟂ₘ μ := by
  obtain ⟨S, hs, hm, hn⟩ := separating_space μ h hb
  refine ⟨S, hs, ?_, ae_iff.1 hm⟩
  rw [Measure.map_apply (by fun_prop) hs, measure_eq_zero_iff_ae_notMem]
  filter_upwards [hm] with x hx ha
  exact hn ((S.add_mem_iff_right hx).1 ha)

/-- **Cameron–Martin direction in covariance form.** A shift $h$ satisfies the covariance
bound for $\mu$ if $|\ell(h)|\le C\sqrt{\operatorname{Var}_\mu(\ell)}$ for some finite $C$
and every continuous linear functional $\ell$. In particular, $\ell(h)$ must vanish whenever
$\ell$ has zero variance.

Source: M. Hairer, *An Introduction to Stochastic PDEs*,
[§4, Exercise 4.38, (4.13), p. 29](https://hairer.org/notes/SPDEs.pdf#page=29).
This definition says that the supremum in (4.13) is finite, written with a constant $C$ in
place of the unit covariance ball. -/
@[expose] public def _root_.ProbabilityTheory.IsCameronMartinDirection
    (μ : Measure E) (h : E) : Prop :=
  ∃ C : ℝ, ∀ L : StrongDual ℝ E, |L h| ≤ C * √(Var[L; μ])

/-- **Cameron–Martin translation density.** For a centered Gaussian probability on a real
separable Banach space, a Cameron–Martin shift $h$ has a centered Gaussian score $G$ of
variance $v$ satisfying $\operatorname{Cov}(\ell,G)=\ell(h)$ for every continuous linear
functional $\ell$. The score is a mean-square limit of continuous linear observations, and
$\sqrt v$ is the least nonnegative constant in the covariance bound. Translation by $h$ has
density $\exp(G-v/2)$ with respect to the original measure; the two have the same null sets.

Source: M. Hairer, *An Introduction to Stochastic PDEs*,
[§4, Proposition 4.40, p. 30](https://hairer.org/notes/SPDEs.pdf#page=30) and
[Theorem 4.44, formula (4.15), p. 31](https://hairer.org/notes/SPDEs.pdf#page=31); the
unit-ball norm formula is posed as an exercise in [Exercise 4.38, p. 29](https://hairer.org/notes/SPDEs.pdf#page=29).
That $\sqrt v$ is the least constant in the covariance bound is derived here. -/
public theorem _root_.ProbabilityTheory.IsCameronMartinDirection.translation_density
    {μ : Measure E} [IsGaussian μ] (hc : (∫ x, x ∂μ) = 0) {h : E}
    (hh : IsCameronMartinDirection μ h) :
    ∃ (G : E → ℝ) (v : ℝ≥0), HasLaw G (gaussianReal 0 v) μ ∧
      (∀ L : StrongDual ℝ E, cov[L, G; μ] = L h) ∧
      μ.map (· + h) = μ.withDensity (fun x ↦ ENNReal.ofReal (exp (G x - v / 2))) ∧
      μ.map (· + h) ≪ μ ∧ μ ≪ μ.map (· + h) ∧
      (∃ L : ℕ → StrongDual ℝ E, Tendsto (fun n ↦ eLpNorm (⇑(L n) - G) 2 μ) atTop (𝓝 0)) ∧
      IsLeast {c : ℝ | 0 ≤ c ∧ ∀ L : StrongDual ℝ E, |L h| ≤ c * √(Var[L; μ])} (√(v : ℝ)) := by
  obtain ⟨C, hC⟩ := hh
  have hb (L : StrongDual ℝ E) := hC L
  simp only [var_embed μ hc, Real.sqrt_sq (norm_nonneg _)] at hb
  obtain ⟨G, hG, hrep⟩ := score μ h hb
  obtain ⟨hl, he⟩ := change_measure μ hc h hG hrep
  let v := (‖G‖^2).toNNReal
  have hv : (v : ℝ) = ‖G‖^2 := Real.coe_toNNReal _ (sq_nonneg _)
  obtain ⟨L, hlim⟩ := approximants μ hG
  refine ⟨G, v, hl, ?_, by simpa only [hv, Function.comp_def, density] using he,
    ?_, ?_, ⟨L, ?_⟩, ?_⟩
  · intro L; rw [covariance_eq_sub (IsGaussian.memLp_dual μ L 2 (by simp)) (Lp.memLp G),
      centered μ hc hG, mul_zero, sub_zero,← hrep L, real_inner_comm, moment]
    apply integral_congr_ae; filter_upwards [coe_embed μ L] with x hx; simp [hx]
  · rw [he]; exact withDensity_absolutelyContinuous ..
  · rw [he]; apply withDensity_absolutelyContinuous'
    · exact (ENNReal.measurable_ofReal.comp Real.measurable_exp).comp_aemeasurable
        ((Lp.aestronglyMeasurable G).aemeasurable.sub_const _)
    · exact ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  · apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim).congr; intro n
    exact eLpNorm_congr_ae ((coe_embed μ (L n)).sub .rfl)
  · simp only [hv, var_embed μ hc, Real.sqrt_sq (norm_nonneg _)]
    refine ⟨⟨norm_nonneg _, fun l ↦ ?_⟩, ?_⟩
    · rw [← hrep l]; exact abs_real_inner_le_norm _ _
    · rintro c ⟨hpos, hcB⟩
      have hh : |⟪G, G⟫| ≤ c * ‖G‖ := le_of_tendsto_of_tendsto
        (((tendsto_const_nhds (x := G)).inner (𝕜 := ℝ) hlim).abs)
        (tendsto_const_nhds.mul hlim.norm)
        (.of_forall fun n ↦ by dsimp only; rw [hrep]; exact hcB (L n))
      rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hh
      by_cases hz : ‖G‖ = 0
      · simpa only [hz] using hpos
      · exact (le_of_mul_le_mul_right hh (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)))

/-- **Gaussian translation dichotomy.** For a centered Gaussian probability on a real
separable Banach space, translation by $h$ is absolutely continuous exactly in the
Cameron–Martin directions. For every other $h$, the translated measure and the original are
mutually singular, including when the Gaussian measure is degenerate. Translation by a
Cameron–Martin direction is never singular.

Source: M. Hairer, *An Introduction to Stochastic PDEs*,
[§4, Theorem 4.44 and its proof, p. 31](https://hairer.org/notes/SPDEs.pdf#page=31), for $h$
in the Cameron–Martin space. The statement in covariance-bound form is derived here from the
characterization of the Cameron–Martin space posed as
[Exercise 4.38, p. 29](https://hairer.org/notes/SPDEs.pdf#page=29). -/
public theorem _root_.ProbabilityTheory.IsGaussian.translation_dichotomy
    (hc : (∫ x, x ∂μ) = 0) (h : E) :
    (μ.map (· + h) ≪ μ ↔ IsCameronMartinDirection μ h) ∧
      (μ.map (· + h) ⟂ₘ μ ↔ ¬ IsCameronMartinDirection μ h) := by
  have neg (hn : ¬ IsCameronMartinDirection μ h) : μ.map (· + h) ⟂ₘ μ := by
    apply separate μ h; rintro ⟨C, hC⟩; apply hn; refine ⟨C, fun L ↦ ?_⟩
    rw [var_embed μ hc, Real.sqrt_sq (norm_nonneg _)]; exact hC L
  have incompat (ha : μ.map (· + h) ≪ μ) (hs : μ.map (· + h) ⟂ₘ μ) : False := by
    have hn := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular ha hs
    have he := congrArg (fun ν : Measure E ↦ ν univ) hn
    simp [Measure.map_apply (show Measurable (fun x : E ↦ x + h) by fun_prop)] at he
  have pos (hp : IsCameronMartinDirection μ h) := hp.translation_density hc
  constructor
  · constructor
    · intro ha; by_contra hn; exact incompat ha (neg hn)
    · intro hp; obtain ⟨_, _, _, _, _, ha, _⟩ := pos hp; exact ha
  · refine ⟨fun hs hp ↦ ?_, neg⟩
    obtain ⟨_, _, _, _, _, ha, _⟩ := pos hp; exact incompat ha hs

/-- **Full-measure subspaces characterize Cameron–Martin directions.** For a centered Gaussian
measure on a real separable Banach space, $h$ is a Cameron–Martin direction exactly when it
belongs to every Borel linear subspace of full measure. The subspaces need not be closed.

Source: M. Hairer, *An Introduction to Stochastic PDEs*,
[§4, Proposition 4.45, first assertion, p. 31](https://hairer.org/notes/SPDEs.pdf#page=31).
The statement in covariance-bound form is derived here from the characterization of the
Cameron–Martin space posed as [Exercise 4.38, p. 29](https://hairer.org/notes/SPDEs.pdf#page=29). -/
public theorem _root_.ProbabilityTheory.IsGaussian.cameronMartin_iff_mem_full_subspaces
    (hc : (∫ x, x ∂μ) = 0) (h : E) : IsCameronMartinDirection μ h ↔
      ∀ S : Submodule ℝ E, MeasurableSet (S : Set E) → (∀ᵐ x ∂μ, x ∈ S) → h ∈ S := by
  constructor
  · intro hh S hs hS
    have ha := ((IsGaussian.translation_dichotomy μ hc h).1).2 hh
    have he : ∀ᵐ x ∂μ, x + h ∈ S :=
      (ae_map_iff (show AEMeasurable (fun x : E ↦ x + h) μ by fun_prop) hs).1 (ha.ae_le hS)
    obtain ⟨x, hx, hxh⟩ := (hS.and he).exists
    exact (S.add_mem_iff_right hx).1 hxh
  · intro hall; by_contra hn
    have hb : ¬ ∃ C : ℝ, ∀ L : StrongDual ℝ E, |L h| ≤ C * ‖embed μ L‖ := by
      rintro ⟨C, hC⟩; apply hn; refine ⟨C, fun L ↦ ?_⟩
      rw [var_embed μ hc, Real.sqrt_sq (norm_nonneg _)]; exact hC L
    obtain ⟨S, hs, hm, hout⟩ := separating_space μ h hb; exact hout (hall S hs hm)

end ProbabilityTheory.GaussianTranslation

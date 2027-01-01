/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.CompactTests
public import MathlibExt.Probability.Diffusion.Frozen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Logarithms on a population face

Only the active species serve as coordinates. The other species have zero factors in both
sums of the ambient generator. In active log coordinates the first-order coefficients are
the corrected per-capita growth rates and the covariance has no density factors.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted.Face

open MeasureTheory Set Matrix Filter Topology Real
open scoped NNReal Matrix.Norms.Operator

variable (S : Finset (Fin 3))

/-- States with precisely the species in `S` present. -/
@[expose] public def states : Set State := {x | ∀ i, 0 < x i ↔ i ∈ S}

/-- The open ambient region where the coordinates indexed by `S` are positive. -/
@[expose] public def region : Set Ambient := {x | ∀ i : S, 0 < x i}

/-- Logarithms of the active coordinates, using the real logarithm convention outside `region`. -/
@[expose] public def logs (z : Ambient) : S → ℝ := fun i => log (z i)

/-- The population state with log densities `z` on `S`, zero elsewhere. -/
@[expose] public def point (z : S → ℝ) : State :=
  fun i => if h : i ∈ S then (exp (z ⟨i, h⟩)).toNNReal else 0

/-- The face-coordinate drift at log densities `z`. -/
@[expose] public def drift (d : KolmogorovData) (z : S → ℝ) : S → ℝ :=
  fun i => correctedGrowth d i (point S z)

/-- The active noise covariance at log densities `z`. -/
@[expose] public def noise (d : KolmogorovData) (z : S → ℝ) : Matrix S S ℝ :=
  fun i j => d.g i (point S z) * d.g j (point S z) * covariance d i j

/-- The log chart has open domain. -/
public theorem open_region : IsOpen (region S) := by
  simp only [region, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply _)

/-- The log chart is twice continuously differentiable on its domain. -/
public theorem smooth_logs : ContDiffOn ℝ 2 (logs S) (region S) := by
  exact contDiffOn_pi.mpr fun i =>
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i.val).contDiffOn.log fun _ h => (h i).ne'

/-- The inverse log chart is locally Lipschitz. -/
public theorem lip_point : LocallyLipschitz (point S) := by
  have h : ContDiff ℝ 1 (coordinates ∘ point S) := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i ∈ S
    · simp only [Function.comp_apply, coordinates, point, dite_eq_left hi,
        Real.coe_toNNReal _ (exp_pos _).le]
      fun_prop
    · simpa only [Function.comp_apply, coordinates, point, dite_eq_right hi, NNReal.coe_zero] using
        (contDiff_const (𝕜 := ℝ) (n := 1) (c := (0 : ℝ)) (E := (S → ℝ)))
  intro z
  obtain ⟨L, K, hK, hL⟩ := h.locallyLipschitz z
  exact ⟨L, K, hK, hL⟩

/-- Exponentiating active coordinates gives a point on the exact face. -/
public theorem point_mem (z : S → ℝ) : point S z ∈ states S := by
  intro i
  by_cases hi : i ∈ S <;> simp [point, hi, exp_pos]

/-- The log coordinates recover the input of the inverse chart. -/
public theorem logs_point (z : S → ℝ) : logs S (coordinates (point S z)) = z := by
  funext i
  simp [logs, coordinates, point, i.property, Real.coe_toNNReal _ (exp_pos _).le]

variable {S}

/-- The log chart is defined on the exact face. -/
public theorem mem_region {x : State} (hx : x ∈ states S) : coordinates x ∈ region S := by
  exact fun i => NNReal.coe_pos.mpr ((hx i).mpr i.property)

/-- Exponentiating the log coordinates of a state on the exact face gives the state. -/
public theorem point_logs {x : State} (hx : x ∈ states S) :
    point S (logs S (coordinates x)) = x := by
  funext i
  by_cases h : i ∈ S
  · simp [point, logs, coordinates, h, Real.exp_log (NNReal.coe_pos.mpr ((hx i).mpr h))]
  · have hz : x i = 0 := nonpos_iff_eq_zero.mp (not_lt.mp fun hp => h ((hx i).mp hp))
    simp [point, h, hz]

private theorem partial_logs {z : Ambient} (hz : z ∈ region S) (i : S) :
    fderiv ℝ (logs S) z (Pi.single i.val 1) = (z i)⁻¹ • Pi.single i 1 := by
  have hv (j : S) := ((hasFDerivAt_apply (𝕜 := ℝ) j.val z).log (hz j).ne')
  have hp : HasFDerivAt (logs S)
      (ContinuousLinearMap.pi (fun j : S => (z j)⁻¹ •
        (ContinuousLinearMap.proj (R := ℝ) j.val : Ambient →L[ℝ] ℝ))) z :=
    hasFDerivAt_pi.mpr hv
  rw [hp.fderiv]
  ext j
  by_cases he : j = i
  · subst j
    simp
  · have he' : j.val ≠ i.val := fun h => he (Subtype.ext h)
    simp [he, he']

private theorem first {z : Ambient} (hz : z ∈ region S) (i : S) {f : (S → ℝ) → ℝ}
    (hf : Differentiable ℝ f) :
    fderiv ℝ (f ∘ logs S) z (Pi.single i.val 1) =
      (z i)⁻¹ * fderiv ℝ f (logs S z) (Pi.single i 1) := by
  have hl := ((smooth_logs S).contDiffAt ((open_region S).mem_nhds hz)).differentiableAt
    (by decide)
  rw [fderiv_comp z (hf _) hl, ContinuousLinearMap.comp_apply, partial_logs hz, map_smul,
    smul_eq_mul]

private theorem second {z : Ambient} (hz : z ∈ region S) (i j : S) {f : (S → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    z i * z j * fderiv ℝ (fun w => fderiv ℝ (f ∘ logs S) w (Pi.single i.val 1)) z
      (Pi.single j.val 1) = fderiv ℝ (fun w => fderiv ℝ f w (Pi.single i 1)) (logs S z)
      (Pi.single j 1) - if i = j then fderiv ℝ f (logs S z) (Pi.single i 1) else 0 := by
  let g := fun w => fderiv ℝ f w (Pi.single i 1)
  have hg : Differentiable ℝ g := ((hf.fderiv_right (m := 1) (by decide)).clm_apply
    (contDiff_const (c := Pi.single i 1))).differentiable_one
  have he : (fun w => fderiv ℝ (f ∘ logs S) w (Pi.single i.val 1)) =ᶠ[𝓝 z]
      (fun w => (w i)⁻¹ * (g ∘ logs S) w) := by
    filter_upwards [(open_region S).mem_nhds hz] with w hw
    exact first hw i (hf.differentiable (by decide))
  have hl := ((smooth_logs S).contDiffAt ((open_region S).mem_nhds hz)).differentiableAt
    (by decide)
  have h₁ : HasFDerivAt (fun w : Ambient => (w i)⁻¹)
      ((-(z i ^ 2)⁻¹) • (ContinuousLinearMap.proj (R := ℝ) i.val : Ambient →L[ℝ] ℝ)) z :=
    (hasDerivAt_inv (hz i).ne').comp_hasFDerivAt z (hasFDerivAt_apply _ _)
  rw [he.fderiv_eq, fderiv_fun_mul h₁.differentiableAt ((hg _).comp z hl), h₁.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    first hz j hg, Pi.single_apply]
  have hi := (hz i).ne'
  have hj := (hz j).ne'
  by_cases e : i = j
  · subst j
    simp only [ite_true, Function.comp_apply, g]
    field_simp
    ring
  · have e' : i.val ≠ j.val := fun h => e (Subtype.ext h)
    simp only [e, e', ite_false, mul_zero, add_zero, sub_zero]
    unfold g
    field_simp

private theorem sum_active {x : State} (hx : x ∈ states S) (f : Fin 3 → ℝ)
    (hf : ∀ i, x i = 0 → f i = 0) : ∑ i, f i = ∑ i : S, f i := by
  rw [Finset.sum_coe_sort]
  exact (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hf i
    (nonpos_iff_eq_zero.mp <| not_lt.mp fun h => hi ((hx i).mp h)))).symm

/-- On the exact face, the ambient generator applied to a `C²` test in log coordinates is
its first derivative paired with `drift` plus half its Hessian contracted with `noise`. -/
public theorem generator_logs (d : KolmogorovData) {x : State} (hx : x ∈ states S)
    {f : (S → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    let z := logs S (coordinates x)
    generator d (f ∘ logs S) x =
      (∑ i : S, drift S d z i * fderiv ℝ f z (Pi.single i 1)) +
      (1 / 2 : ℝ) * ∑ i : S, ∑ j : S, noise S d z i j *
        fderiv ℝ (fun w => fderiv ℝ f w (Pi.single i 1)) z (Pi.single j 1) := by
  intro z
  have hz := mem_region hx
  let u := coordinates x
  let G := fun i : S => fderiv ℝ f z (Pi.single i 1)
  let H := fun i j : S => fderiv ℝ (fun w => fderiv ℝ f w (Pi.single i 1)) z (Pi.single j 1)
  let A := noise S d z
  have eq (i j : S) : A i j = d.g i x * d.g j x * covariance d i j := by
    simp only [A, noise, z, point_logs hx]
  have f₁ (i : S) : (x i : ℝ) * d.f i x * fderiv ℝ (f ∘ logs S) u (Pi.single i.val 1) =
      d.f i x * G i := by
    rw [first hz i (hf.differentiable (by decide))]
    have hi : (x i : ℝ) ≠ 0 := (hz i).ne'
    simp only [G, z, coordinates]
    field_simp
  have f₂ (i j : S) : (x i : ℝ) * (x j : ℝ) * d.g i x * d.g j x * covariance d i j *
      fderiv ℝ (fun w => fderiv ℝ (f ∘ logs S) w (Pi.single i.val 1)) u (Pi.single j.val 1) =
      A i j * H i j - if i = j then A i j * G i else 0 := by
    have e : u i * u j * fderiv ℝ (fun w => fderiv ℝ (f ∘ logs S) w (Pi.single i.val 1)) u
        (Pi.single j.val 1) = H i j - if i = j then G i else 0 := second hz i j hf
    rw [eq]
    change u i * u j * _ * _ * _ * _ = _
    split_ifs at e ⊢ <;> linear_combination (d.g i x * d.g j x * covariance d i j) * e
  unfold generator
  rw [sum_active hx _ (by intro i hi; simp [hi]), sum_active hx _ (by intro i hi; simp [hi])]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_active hx _ (by intro j hj; simp [hj]), f₁ i]
  rw [Finset.sum_congr rfl (fun j _ => f₂ i j), Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  change d.f i x * G i + 1 / 2 * ((∑ j, A i j * H i j) - A i i * G i) =
    drift S d z i * G i + 1 / 2 * ∑ j, A i j * H i j
  have hi : drift S d z i = d.f i x - A i i / 2 := by
    rw [eq]
    simp only [drift, z, point_logs hx, correctedGrowth]
    ring
  rw [hi]
  ring

variable (S) {d : KolmogorovData}

/-- Under the standing assumptions the log-face drift is continuous. -/
public theorem continuous_drift (hd : StandingAssumptions d) : Continuous (drift S d) := by
  have hp := (lip_point S).continuous
  have hf (i : Fin 3) := (hd.drift_lipschitz i).continuous
  have hg (i : Fin 3) := (hd.noise_lipschitz i).continuous
  unfold drift correctedGrowth
  fun_prop

/-- Under the standing assumptions the covariance on the log face is positive definite. -/
public theorem noise_pos (hd : StandingAssumptions d) (z : S → ℝ) : (noise S d z).PosDef := by
  exact (hd.nondegenerate (point S z)).submatrix (e := fun i : S => i.val) Subtype.val_injective

private theorem noise_lip (hd : StandingAssumptions d) {K : Set (S → ℝ)} (hk : IsCompact K) :
    ∃ L, LipschitzOnWith L (noise S d) K := by
  let g := fun (z : S → ℝ) (i : S) => d.g i (point S z)
  have hi (i : S) : ∃ L, LipschitzOnWith L (fun z => g z i) K :=
    ((hd.noise_lipschitz i).comp (lip_point S)).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      hk
  choose L hL using hi
  have hg : LipschitzOnWith (∑ i, L i) g K := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have he := (hL i).dist_le_mul u hu v hv
    rw [dist_eq_norm] at he
    exact he.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr
      (Finset.single_le_sum (f := L) (fun _ _ => bot_le) (Finset.mem_univ i))) dist_nonneg)
  let B := fun (u : S → ℝ) (i j : S) => u i * u j * covariance d i j
  let E :=
    (Matrix.ofLinearEquiv ℝ : (S → S → ℝ) ≃ₗ[ℝ] Matrix S S ℝ).toLinearMap.toContinuousLinearMap
  have hB : ContDiff ℝ 1 B := by unfold B; fun_prop
  have he := (E.contDiff.comp hB).locallyLipschitz
  obtain ⟨K', hK'⟩ := he.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hk.image_of_continuousOn hg.continuousOn)
  exact ⟨_, hK'.comp hg (mapsTo_image g K)⟩

private theorem retract {R : ℝ} (hR : 0 ≤ R) :
    ∃ q : (S → ℝ) → (S → ℝ), LipschitzWith 1 q ∧
      (∀ z, q z ∈ Metric.closedBall 0 R) ∧ EqOn q id (Metric.closedBall 0 R) := by
  let q := fun (z : S → ℝ) (i : S) => min R (max (-R) (z i))
  have hq : LipschitzWith 1 q := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have h : |u i - v i| ≤ ‖u - v‖ := norm_le_pi_norm (u - v) i
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp)
      ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) h)))
  refine ⟨q, hq, ?_, ?_⟩
  · intro z
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR] at hz
    funext i
    obtain ⟨hi, hi'⟩ := abs_le.mp (show |z i| ≤ R from hz i)
    exact (congrArg (min R) (max_eq_right hi)).trans (min_eq_right hi')

/-- On any closed log box of nonnegative radius, the covariance of a system satisfying the
standing assumptions agrees with a globally Lipschitz field whose range is contained in a
compact set of positive definite matrices. The drift on the box is bounded by the same
nonnegative constant as the Lipschitz constant. -/
public theorem extend (hd : StandingAssumptions d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (a : (S → ℝ) → Matrix S S ℝ) (K : Set (Matrix S S ℝ)) (L : ℝ),
      IsCompact K ∧ (∀ A ∈ K, A.PosDef) ∧ (∀ z, a z ∈ K) ∧ 0 ≤ L ∧
      (∀ u v, ‖a u - a v‖ ≤ L * ‖u - v‖) ∧
      EqOn a (noise S d) (Metric.closedBall 0 R) ∧
      ∀ z ∈ Metric.closedBall 0 R, ‖drift S d z‖ ≤ L := by
  obtain ⟨q, hq, hmem, he⟩ := retract S hR
  have hk := isCompact_closedBall (0 : S → ℝ) R
  obtain ⟨L, hl⟩ := noise_lip S hd hk
  obtain ⟨B, hb⟩ := hk.exists_bound_of_continuousOn (continuous_drift S hd).continuousOn
  refine ⟨noise S d ∘ q, noise S d '' Metric.closedBall 0 R, max L B,
    hk.image_of_continuousOn hl.continuousOn, ?_, fun z => mem_image_of_mem _ (hmem z),
    le_max_of_le_left L.coe_nonneg, ?_, fun z hz => congrArg (noise S d) (he hz),
    fun z hz => (hb z hz).trans (le_max_right _ _)⟩
  · rintro _ ⟨z, _, rfl⟩
    exact noise_pos S hd z
  · intro u v
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hl.dist_le_mul _ (hmem u) _ (hmem v)).trans (mul_le_mul (le_max_left _ _)
      (hq.dist_le_mul u v |>.trans_eq (by simp)) dist_nonneg (le_max_of_le_left L.coe_nonneg))

end WantedExt.Biology.StochasticRockPaperScissorsWanted.Face

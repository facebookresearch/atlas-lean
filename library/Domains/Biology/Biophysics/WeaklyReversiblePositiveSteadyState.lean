/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.PolynomialNetworks.RealExponent
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Instances.Matrix

/-!
# Positive steady states of weakly reversible mass-action systems

Work in log concentrations `y`, so the reaction rates are exponentials of linear forms.
Along a sequence tending to infinity in direction `d`, measure complex heights along `d`.
If any edge ascends, take one with highest source. Its return path must cross back down from
above that source. The rate of this descending edge eventually dominates all ascending
contributions to the field along `d`. If no edge ascends, every contribution is already
nonpositive. Neither case requires the complexes to have nonnegative coordinates.

Add the restoring field `ε • (x₀ - exp y)`. Its component along `d` is strictly negative
at infinity, however small `ε > 0` is. Brouwer's theorem gives zeros of the perturbed field
in a common ball. Each lies in the prescribed class in concentration coordinates; a limit
as `ε` tends to zero gives a positive steady state there.

## References

* [B. Boros, *Existence of positive steady states for weakly reversible mass-action systems*
  (Theorem 1)][boros2019existence].
* [B. Boros, *Existence of positive steady states for weakly reversible mass-action systems*
  (preprint, §4, Theorem 1)][boros2018existence].
-/

namespace WantedExt.Biology.Biophysics.WeaklyReversiblePositiveSteadyStateWanted

open MathlibExt.Biology.Dynamics Finset Filter Matrix
open scoped Topology

variable {S ρ : Type*}

-- On a path starting above a threshold and ending below or at it, an edge crosses down.
private lemma crosses_down (N : RealExponentNetwork S ρ) (height : (S → ℝ) → ℝ) (b : ℝ)
    {z w : S → ℝ} (path : Relation.ReflTransGen N.Reacts z w) (hz : b < height z)
    (hw : height w ≤ b) : ∃ q, b < height (N.src q) ∧ height (N.prod q) ≤ b := by
  induction path with
  | refl => exact False.elim ((not_lt_of_ge hw) hz)
  | @tail u v _ huv ih =>
    by_cases hu : height u ≤ b
    · exact ih hu
    · obtain ⟨q, rfl, rfl⟩ := huv
      exact ⟨q, lt_of_not_ge hu, hw⟩

variable [Fintype S] [Fintype ρ]

-- Divide by the exponential of a descending source higher than all ascending sources.
-- Keep just its (negative) contribution and all positive ones as an upper bound.
private lemma eventually_sum_nonpos (p : ρ → S → ℝ) (a : ρ → ℝ) (d : S → ℝ) (q : ρ)
    (hq : a q < 0) (hmax : ∀ r, 0 < a r → d ⬝ᵥ p r < d ⬝ᵥ p q)
    {t : ℕ → ℝ} {u : ℕ → S → ℝ} (ht : Tendsto t atTop atTop) (hu : Tendsto u atTop (𝓝 d)) :
    ∀ᶠ n in atTop, ∑ r, a r * Real.exp (t n * (u n ⬝ᵥ p r)) ≤ 0 := by
  classical
  let g n r := a r * Real.exp (t n * (u n ⬝ᵥ (p r - p q)))
  let bound n r := if r = q then a q else if 0 < a r then g n r else 0
  have hlim (r) : Tendsto (fun n => bound n r) atTop (𝓝 (if r = q then a q else 0)) := by
    by_cases hr : r = q
    · simp [bound, hr]
    by_cases ha : 0 < a r
    · have hdot : Tendsto (fun n => u n ⬝ᵥ (p r - p q)) atTop (𝓝 (d ⬝ᵥ (p r - p q))) :=
        ((continuous_id.dotProduct continuous_const).tendsto d).comp hu
      have hneg : d ⬝ᵥ (p r - p q) < 0 := by simpa [dotProduct_sub] using hmax r ha
      simpa [bound, hr, ha, g] using
        (Real.tendsto_exp_atBot.comp (ht.atTop_mul_neg hneg hdot)).const_mul (a r)
    · simp [bound, hr, ha]
  have hsum : Tendsto (fun n => ∑ r, bound n r) atTop (𝓝 (a q)) := by
    simpa using tendsto_finsetSum univ (fun r _ => hlim r)
  filter_upwards [hsum.eventually_lt_const hq] with n hn
  have hle : ∑ r, g n r ≤ ∑ r, bound n r := by
    apply sum_le_sum
    intro r _
    by_cases hr : r = q
    · simp [bound, hr, g]
    by_cases ha : 0 < a r
    · simp [bound, hr, ha]
    · simpa [bound, hr, ha, g] using mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha)
        (Real.exp_pos (t n * (u n ⬝ᵥ (p r - p q)))).le
  have hscaled : (∑ r, a r * Real.exp (t n * (u n ⬝ᵥ p r))) /
      Real.exp (t n * (u n ⬝ᵥ p q)) = ∑ r, g n r := by
    simp [g, dotProduct_sub, mul_sub, Real.exp_sub, div_eq_mul_inv, sum_mul, mul_assoc]
  have h := (div_le_iff₀ (Real.exp_pos _)).mp (hscaled.trans_le (hle.trans hn.le))
  simpa using h

private lemma field_at_exp (N : RealExponentNetwork S ρ) (k : ρ → ℝ) (y : S → ℝ) :
    N.massActionField k (Real.exp ∘ y) =
      ∑ r, (k r * Real.exp (y ⬝ᵥ N.src r)) • N.reactionVector r := by
  simp [RealExponentNetwork.massActionField, ← Real.exp_mul, dotProduct, Real.exp_sum]

-- No ascending reaction can start as high as every descending reaction: follow its return path.
private lemma eventually_field_nonpos (N : RealExponentNetwork S ρ) (hwr : N.IsWeaklyReversible)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {d : S → ℝ} {t : ℕ → ℝ} {u : ℕ → S → ℝ}
    (ht : Tendsto t atTop atTop) (hu : Tendsto u atTop (𝓝 d)) :
    ∀ᶠ n in atTop, d ⬝ᵥ N.massActionField k (Real.exp ∘ (t n • u n)) ≤ 0 := by
  classical
  let h (z : S → ℝ) := d ⬝ᵥ z
  let a r := k r * (h (N.prod r) - h (N.src r))
  have asc (r) : 0 < a r ↔ h (N.src r) < h (N.prod r) := by simp [a, hk]
  have eqn (n) : d ⬝ᵥ N.massActionField k (Real.exp ∘ (t n • u n)) =
      ∑ r, a r * Real.exp (t n * (u n ⬝ᵥ N.src r)) := by
    simp only [field_at_exp, dotProduct_sum, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      RealExponentNetwork.reactionVector, dotProduct_sub, a, h]
    exact sum_congr rfl fun _ _ => by ring
  simp only [eqn]
  let up := univ.filter (fun r => 0 < a r)
  by_cases hne : up.Nonempty
  · obtain ⟨r, hr, htop⟩ := up.exists_max_image (fun r => h (N.src r)) hne
    obtain ⟨q, hsrc, hprod⟩ := crosses_down N h _ (hwr r) ((asc r).mp (mem_filter.mp hr).2)
      le_rfl
    apply eventually_sum_nonpos N.src a d q _ _ ht hu
    · exact mul_neg_of_pos_of_neg (hk q) (sub_neg.mpr (hprod.trans_lt hsrc))
    · intro i hi
      exact (htop i (mem_filter.mpr ⟨mem_univ _, hi⟩)).trans_lt hsrc
  · exact Eventually.of_forall fun n => sum_nonpos fun r _ =>
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt fun hr => hne ⟨r, mem_filter.mpr
        ⟨mem_univ _, hr⟩⟩) (Real.exp_pos _).le

-- In each nonzero coordinate of the limiting direction, the concentration eventually lies
-- strictly on the indicated side of its reference value. Zero coordinates contribute nothing.
private lemma eventually_restoring_pos {d x₀ : S → ℝ} (hd : d ≠ 0) (hx₀ : ∀ s, 0 < x₀ s)
    {t : ℕ → ℝ} {u : ℕ → S → ℝ} (ht : Tendsto t atTop atTop) (hu : Tendsto u atTop (𝓝 d)) :
    ∀ᶠ n in atTop, 0 < d ⬝ᵥ ((Real.exp ∘ (t n • u n)) - x₀) := by
  have hcoord (i : S) : ∀ᶠ n in atTop, d i ≠ 0 →
      0 < d i * (Real.exp (t n * u n i) - x₀ i) := by
    have hui := (tendsto_pi_nhds.mp hu) i
    rcases lt_trichotomy (d i) 0 with hi | hi | hi
    · have hlim := Real.tendsto_exp_atBot.comp (ht.atTop_mul_neg hi hui)
      filter_upwards [hlim.eventually_lt_const (hx₀ i)] with n hn
      exact fun _ => mul_pos_of_neg_of_neg hi (sub_neg.mpr hn)
    · simp [hi]
    · have hlim := Real.tendsto_exp_atTop.comp (ht.atTop_mul_pos hi hui)
      filter_upwards [hlim.eventually_gt_atTop (x₀ i)] with n hn
      exact fun _ => mul_pos hi (sub_pos.mpr hn)
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by simpa [funext_iff] using hd
  filter_upwards [eventually_all.mpr hcoord] with n hn
  apply sum_pos' (f := fun i => d i * (Real.exp (t n * u n i) - x₀ i))
  · intro i _
    by_cases hi : d i = 0
    · simp [hi]
    · exact (hn i hi).le
  · exact ⟨j, mem_univ _, hn j hj⟩

private noncomputable def perturbed (N : RealExponentNetwork S ρ) (k : ρ → ℝ) (x₀ : S → ℝ)
    (ε : ℝ) (y : S → ℝ) := N.massActionField k (Real.exp ∘ y) - ε • ((Real.exp ∘ y) - x₀)

-- A nonzero limiting direction separates the perturbed field from the outward ray,
-- uniformly over the choice of positive restoring strengths.
private lemma eventually_not_outward (N : RealExponentNetwork S ρ) (hwr : N.IsWeaklyReversible)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x₀ d : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) (hd : d ≠ 0)
    {t : ℕ → ℝ} {u : ℕ → S → ℝ} (ht : Tendsto t atTop atTop) (hu : Tendsto u atTop (𝓝 d)) :
    ∀ᶠ n in atTop, ∀ ε > 0, ∀ (c : ℝ), 0 ≤ c → perturbed N k x₀ ε (t n • u n) ≠ c • u n := by
  have hdd : 0 < d ⬝ᵥ d := lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (d i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hd))
  have hdu : Tendsto (fun n => d ⬝ᵥ u n) atTop (𝓝 (d ⬝ᵥ d)) :=
    ((continuous_const.dotProduct continuous_id).tendsto d).comp hu
  filter_upwards [eventually_field_nonpos N hwr hk ht hu, eventually_restoring_pos hd hx₀ ht hu,
    hdu.eventually_const_lt hdd] with n hf hx hh ε hε c hc heq
  have he := congrArg (d ⬝ᵥ ·) heq
  simp only [perturbed, dotProduct_sub, dotProduct_smul, smul_eq_mul] at he
  rw [← dotProduct_sub] at he
  linarith [mul_pos hε hx, mul_nonneg hc hh.le]

-- If every sphere had an outward point for some strength, compactness of the unit sphere
-- would produce a limiting direction violating the preceding estimate.
private lemma exists_radius (N : RealExponentNetwork S ρ) (hwr : N.IsWeaklyReversible)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃ R > (0 : ℝ), ∀ u ∈ Metric.sphere (0 : S → ℝ) 1, ∀ ε > 0, ∀ c : ℝ,
      0 ≤ c → perturbed N k x₀ ε (R • u) ≠ c • u := by
  by_contra! h
  let t (n : ℕ) : ℝ := n.succ
  have ht : Tendsto t atTop atTop := tendsto_natCast_atTop_atTop.comp
    (show StrictMono Nat.succ from fun _ _ hlt => Nat.succ_lt_succ hlt).tendsto_atTop
  choose u hu ε hε c hc heq using fun n => h (t n) (by dsimp [t]; positivity)
  obtain ⟨d, hd, φ, hφ, hlim⟩ := (isCompact_sphere (0 : S → ℝ) 1).tendsto_subseq hu
  have hd' : d ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨n, hn⟩ := (eventually_not_outward N hwr hk hx₀ hd' (ht.comp hφ.tendsto_atTop)
    hlim).exists
  exact hn _ (hε (φ n)) _ (hc (φ n)) (heq (φ n))

-- With no zero in the unit ball, normalizing the field gives a self-map. Its Brouwer
-- fixed point lies on the sphere and is an outward direction.
private lemma zero_in_unit_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} (hF : Continuous F)
    (hin : ∀ u ∈ Metric.sphere (0 : E) 1, ∀ c : ℝ, 0 ≤ c → F u ≠ c • u) :
    ∃ u ∈ Metric.closedBall (0 : E) 1, F u = 0 := by
  by_contra! hn
  let f (u : E) := ‖F u‖⁻¹ • F u
  have hf : ContinuousOn f (Metric.closedBall 0 1) :=
    (hF.norm.continuousOn.inv₀ fun u hu => norm_ne_zero_iff.mpr (hn u hu)).smul hF.continuousOn
  have hnorm (u : E) (hu : u ∈ Metric.closedBall 0 1) : ‖f u‖ = 1 := by
    simp [f, norm_smul, hn u hu]
  obtain ⟨u, hu, he⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (isCompact_closedBall (0 : E) 1) (convex_closedBall _ _) ⟨0, by simp⟩ hf
    (fun u hu => by simp [Metric.mem_closedBall, hnorm u hu])
  have hs : u ∈ Metric.sphere 0 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right, he] using hnorm u hu
  apply hin u hs ‖F u‖ (norm_nonneg _)
  calc F u = ‖F u‖ • f u := by simp [f, smul_smul, hn u hu]
       _ = _ := by rw [he]

private lemma continuous_perturbed (N : RealExponentNetwork S ρ) (k : ρ → ℝ) (x₀ : S → ℝ)
    (R : ℝ) : Continuous fun p : ℝ × (S → ℝ) => perturbed N k x₀ p.1 (R • p.2) := by
  simp only [perturbed, field_at_exp]
  simp only [Function.comp_def]
  fun_prop

-- At a perturbed zero the displacement from the reference state is a scalar multiple of
-- the mass-action field, hence a linear combination of reaction vectors.
private lemma mem_class_of_perturbed_zero (N : RealExponentNetwork S ρ) (k : ρ → ℝ)
    (x₀ y : S → ℝ) {ε : ℝ} (hε : ε ≠ 0) (hz : perturbed N k x₀ ε y = 0) :
    (Real.exp ∘ y) - x₀ ∈ N.stoichiometricSubspace := by
  have hfield : N.massActionField k (Real.exp ∘ y) ∈ N.stoichiometricSubspace :=
    Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  simpa only [sub_eq_zero.mp hz, inv_smul_smul₀ hε] using
    N.stoichiometricSubspace.smul_mem ε⁻¹ hfield

public section

/-- **Boros's existence theorem** (Boros 2019, Theorem 1). Let `N` be a weakly reversible
reaction network with real stoichiometric coefficients and finitely many species and reactions,
let `k` be positive rate constants and let `x₀` be a positive state. Then the positive
stoichiometric class of `x₀` contains a positive steady state of the mass-action system: there is
`x` with all coordinates positive, `x - x₀` in the stoichiometric subspace and
`massActionField k x = 0`.

Source: B. Boros, SIAM J. Math. Anal. 51 (2019) 435–449, Theorem 1. -/
theorem exists_pos_steadyState_mem_class {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : RealExponentNetwork S ρ) (hwr : N.IsWeaklyReversible) {k : ρ → ℝ}
    (hk : ∀ r, 0 < k r) {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃ x : S → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k x = 0 := by
  obtain ⟨R, _, hR⟩ := exists_radius N hwr hk hx₀
  let ε (n : ℕ) : ℝ := (n.succ : ℝ)⁻¹
  have hε (n) : 0 < ε n := by dsimp [ε]; positivity
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (show StrictMono Nat.succ from
      fun _ _ h => Nat.succ_lt_succ h).tendsto_atTop)
  have hc := continuous_perturbed N k x₀ R
  have hroot (n : ℕ) : ∃ u ∈ Metric.closedBall (0 : S → ℝ) 1,
      perturbed N k x₀ (ε n) (R • u) = 0 := by
    apply zero_in_unit_ball (F := fun u : S → ℝ => perturbed N k x₀ (ε n) (R • u))
    · have hpair : Continuous fun u : S → ℝ => (ε n, u) := continuous_const.prodMk continuous_id
      have hcomp := hc.comp hpair
      exact hcomp
    · exact fun u hu => hR u hu _ (hε n)
  choose u hu hz using hroot
  obtain ⟨v, _, φ, hφ, hv⟩ := (isCompact_closedBall (0 : S → ℝ) 1).tendsto_subseq hu
  refine ⟨Real.exp ∘ (R • v), fun s => Real.exp_pos _, ?_, ?_⟩
  · have hcont : Continuous fun w : S → ℝ => (Real.exp ∘ (R • w)) - x₀ := by
      unfold Function.comp
      fun_prop
    exact N.stoichiometricSubspace.isClosed_of_finiteDimensional.mem_of_tendsto
      ((hcont.tendsto v).comp hv) (Eventually.of_forall fun n =>
        mem_class_of_perturbed_zero N k x₀ _ (hε (φ n)).ne' (hz (φ n)))
  · have hzero : perturbed N k x₀ 0 (R • v) = 0 := tendsto_nhds_unique
      ((hc.tendsto (0, v)).comp ((hlim.comp hφ.tendsto_atTop).prodMk_nhds hv))
      (tendsto_const_nhds.congr fun n => (hz (φ n)).symm)
    simpa [perturbed] using hzero

end

end WantedExt.Biology.Biophysics.WeaklyReversiblePositiveSteadyStateWanted

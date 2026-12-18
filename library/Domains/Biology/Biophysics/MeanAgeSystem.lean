/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Mean ages and transit times in nonautonomous compartmental systems -/

namespace WantedExt.Biology.MeanAgeSystemWanted

@[expose] public section

open MeasureTheory Set Matrix

/-- The pool mean ages, computed from the first moments of the age densities. -/
noncomputable def meanAge {d : ℕ} (p : Fin d → ℝ → ℝ → ℝ)
    (x : ℝ → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun i => (∫ a in Ioi 0, a * p i a t) / x t i

/-- The coefficient matrix `A(t, z)` of the mean-age equation `ā' = A ā + 1`: the off-diagonal entry
`(i, j)` is `B t i j * z j / z i` and the diagonal entry `(i, i)` is
`(-s t i - ∑ k ≠ i, B t i k * z k) / z i` (division by the receiving pool mass `z i`). -/
noncomputable def meanAgeMatrix {d : ℕ} (B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → Fin d → ℝ) (t : ℝ) (z : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => if i = j then
    (-s t i - ∑ k ∈ Finset.univ.erase i, B t i k * z k) / z i
  else B t i j * z j / z i

/-- The vector field of the joint mass and mean-age system at time `t`:
`(z, v) ↦ (B t z + s t, A(t, z) v + 1)`, where `A(t, z) = meanAgeMatrix B s t z`. -/
noncomputable def compartmentRhs {d : ℕ} (B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → Fin d → ℝ) (t : ℝ) (z v : Fin d → ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (B t *ᵥ z + s t, meanAgeMatrix B s t z *ᵥ v + fun _ => 1)

/-- The loss rate of pool `j` at time `t`, the rate at which material leaves the system from pool
`j`: minus the `j`-th column sum of `B t`, `-∑ i, B t i j`. -/
noncomputable def lossRate {d : ℕ} (B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (j : Fin d) : ℝ := -∑ i, B t i j

/-- The outgoing age density, before normalisation by the total exit flux. -/
noncomputable def exitDensity {d : ℕ} (B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (p : Fin d → ℝ → ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∑ j, lossRate B t j * p j a t

/-- Transit time is the mean age of the outgoing age distribution. It has this
interpretation only when the integral in the denominator is positive. -/
noncomputable def transitTime {d : ℕ} (B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (p : Fin d → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ a in Ioi 0, a * exitDensity B p a t) / ∫ a in Ioi 0, exitDensity B p a t

end

open MeasureTheory Set Matrix Filter
open scoped Topology ContDiff

-- Dilates of a single smooth probe agree eventually with the shifted age and its derivative.
-- The shift retains the input flux at age zero; subtracting mass later removes that term.
private lemma shiftedAgeProbes :
    ∃ (φ : ℕ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧ φ n 0 = 1) ∧
      (∀ n a, |φ n a| ≤ |a + 1| ∧ |deriv (φ n) a| ≤ C) ∧
      ∀ a, ∀ᶠ n in atTop, φ n a = a + 1 ∧ deriv (φ n) a = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let ψ := fun y : ℝ => y * b y
  have hψ : ContDiff ℝ ∞ ψ := contDiff_id.mul b.contDiff
  have hcomp : HasCompactSupport ψ := b.hasCompactSupport.mul_left
  obtain ⟨C, hC⟩ := hcomp.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp hψ).2.continuous
  let R := fun n : ℕ => (n : ℝ) + 1
  have hR (n) : 0 < R n := by dsimp [R]; positivity
  let φ := fun n a => R n * ψ ((R n)⁻¹ * (a + 1))
  have hder n a : deriv (φ n) a = deriv ψ ((R n)⁻¹ * (a + 1)) := by
    have h := ((hψ.differentiable (by simp) _).hasDerivAt.comp a
      (((hasDerivAt_id a).add_const 1).const_mul (R n)⁻¹)).const_mul (R n)
    exact (h.congr_deriv (by dsimp; field_simp [(hR n).ne'])).deriv
  have heq n a : φ n a = (a + 1) * b ((R n)⁻¹ * (a + 1)) := by
    simp [φ, ψ, ← mul_assoc, (hR n).ne']
  refine ⟨φ, C, (norm_nonneg _).trans (hC 0), ?_, ?_, ?_⟩
  · intro n
    let e := (Homeomorph.addRight (1 : ℝ)).trans
      (Homeomorph.mulLeft₀ (R n)⁻¹ (inv_ne_zero (hR n).ne'))
    refine ⟨contDiff_const.mul (hψ.comp (contDiff_const.mul (contDiff_id.add contDiff_const))),
      (hcomp.comp_homeomorph e).mul_left, ?_⟩
    rw [heq]; simp only [zero_add, one_mul, mul_one]
    apply b.one_of_mem_closedBall
    simpa [b, Real.dist_eq, abs_of_pos (hR n)] using
      (inv_le_one_of_one_le₀ (show 1 ≤ R n by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]))
  · intro n a
    rw [heq, abs_mul, abs_of_nonneg b.nonneg, hder]
    exact ⟨mul_le_of_le_one_right (abs_nonneg _) b.le_one, hC _⟩
  · intro a
    have hz : Tendsto (fun n => (R n)⁻¹ * (a + 1)) atTop (𝓝 0) := by
      simpa [R, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (a + 1)
    filter_upwards [hz (Metric.ball_mem_nhds _ b.rIn_pos)] with n hn
    have hb := b.eventuallyEq_one_of_mem_ball hn
    have hloc : ψ =ᶠ[𝓝 ((R n)⁻¹ * (a + 1))] id := by
      filter_upwards [hb] with y hy using by simp [ψ, hy]
    exact ⟨by simp [heq, hb.eq_of_nhds], by rw [hder, hloc.deriv_eq]; exact (hasDerivAt_id _).deriv⟩

-- Grönwall controls all truncated moments from their values at the left endpoint.
private lemma uniformDerivativeBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℕ → ℝ → E} {a b K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) {v : E}
    (ha : Tendsto (fun n => f n a) atTop (𝓝 v))
    (hd : ∀ n u, u ∈ Icc a b → HasDerivAt (f n) (g n u) u)
    (hg : ∀ n u, u ∈ Icc a b → ‖g n u‖ ≤ K * ‖f n u‖ + L) :
    ∃ D ≥ 0, ∀ n u, u ∈ Icc a b → ‖g n u‖ ≤ D := by
  obtain ⟨R, hR, hinit⟩ := (Metric.isBounded_range_of_tendsto _ ha).exists_pos_norm_le
  let S := gronwallBound R K L (b - a)
  refine ⟨max 0 (K * S + L), le_max_left .., fun n u hu => ?_⟩
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun y hy => (hd n y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd n y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
    (hinit _ ⟨n, rfl⟩) (fun y hy => hg n y (Ico_subset_Icc_self hy)) u hu
  have hS : ‖f n u‖ ≤ S := h.trans (gronwallBound_mono hR.le hL hK (sub_le_sub_right hu.2 a))
  exact ((hg n u hu).trans (by gcongr)).trans (le_max_right 0 (K * S + L))

-- A common derivative bound makes the limit Lipschitz. Integrating before passing to the
-- limit needs only pointwise convergence of derivatives, not uniform convergence of age tails.
private lemma hasDerivAt_limitOnInterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℕ → ℝ → E} {F G : ℝ → E} {a b t D : ℝ}
    (ht : t ∈ Ioo a b) (hD : 0 ≤ D)
    (hd : ∀ n u, u ∈ Icc a b → HasDerivAt (f n) (g n u) u)
    (hgc : ∀ n, ContinuousOn (g n) (Icc a b))
    (hb : ∀ n u, u ∈ Icc a b → ‖g n u‖ ≤ D)
    (hf : ∀ u ∈ Icc a b, Tendsto (fun n => f n u) atTop (𝓝 (F u)))
    (hg : ∀ u ∈ Icc a b, Tendsto (fun n => g n u) atTop (𝓝 (G u)))
    (hG : ContinuousOn F (Icc a b) → ContinuousOn G (Icc a b)) : HasDerivAt F (G t) t := by
  have hlip : LipschitzOnWith ⟨D, hD⟩ F (Icc a b) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro y hy x hx
    simp only [dist_eq_norm]
    exact le_of_tendsto' ((hf y hy).sub (hf x hx)).norm fun n =>
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hd n u hu).hasDerivWithinAt) (hb n) hx hy
  have hc := hG hlip.continuousOn
  have subseg {u} (hu : u ∈ Icc a b) : uIcc a u ⊆ Icc a b := by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2
  have hFTC (u) (hu : u ∈ Icc a b) : (∫ y in a..u, G y) = F u - F a := by
    have hs := subseg hu
    apply tendsto_nhds_unique (f := fun n => ∫ y in a..u, g n y) (l := atTop)
    · exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => D)
        (.of_forall fun n => ((hgc n).mono (uIoc_subset_uIcc.trans hs)).aestronglyMeasurable
          measurableSet_uIoc)
        (.of_forall fun n => .of_forall fun y hy => hb n y (hs (uIoc_subset_uIcc hy)))
        intervalIntegrable_const
        (.of_forall fun y hy => hg y (hs (uIoc_subset_uIcc hy)))
    · refine ((hf u hu).sub (hf a ⟨le_rfl, hu.1.trans hu.2⟩)).congr (fun n => ?_)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hd n y (hs hy))
        ((hgc n).mono hs).intervalIntegrable).symm
  have hmem := Icc_mem_nhds ht.1 ht.2
  have h := intervalIntegral.integral_hasDerivAt_right
    (hc.mono (subseg (Ioo_subset_Icc_self ht))).intervalIntegrable
    ⟨Icc a b, hmem, hc.aestronglyMeasurable measurableSet_Icc⟩ (hc.continuousAt hmem)
  apply (h.add_const (F a)).congr_of_eventuallyEq
  filter_upwards [hmem] with u hu using by simp [hFTC u hu]

-- In a compartmental column every incoming transfer is bounded by the gross departure rate.
private lemma abs_entry_le_departure {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hd : ∀ j, M j j < 0) (ho : ∀ i j, i ≠ j → 0 ≤ M i j) (hc : ∀ j, ∑ i, M i j ≤ 0)
    (i j : Fin d) : |M i j| ≤ -M j j := by
  obtain rfl | hij := eq_or_ne i j
  · rw [abs_of_neg (hd i)]
  rw [abs_of_nonneg (ho i j hij)]
  have hs : M i j ≤ ∑ k ∈ Finset.univ.erase j, M k j :=
    Finset.single_le_sum (fun k hk => ho k j (Finset.ne_of_mem_erase hk))
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  have h := Finset.sum_erase_add _ (fun k => M k j) (Finset.mem_univ j)
  linarith [hc j]

-- Test the density against an age probe, without imposing any regularity in time on the density.
private noncomputable def probeMoment {d : ℕ} (p : Fin d → ℝ → ℝ → ℝ) (φ : ℝ → ℝ)
    (u : ℝ) (i : Fin d) : ℝ := ∫ a in Ioi 0, φ a * p i a u

-- Dominated convergence in age uses only the mass and the finite first moment at a single time.
private lemma probeMoment_limit {d : ℕ} {p : Fin d → ℝ → ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {q H : ℝ → ℝ} {u : ℝ} {i : Fin d}
    (hp : IntegrableOn (fun a => p i a u) (Ioi 0)) (hφ : ∀ n, Continuous (φ n))
    (hH : IntegrableOn (fun a => H a * p i a u) (Ioi 0))
    (hb : ∀ n a, |φ n a| ≤ |H a|) (hl : ∀ a, ∀ᶠ n in atTop, φ n a = q a) :
    Tendsto (fun n => probeMoment p (φ n) u i) atTop (𝓝 (probeMoment p q u i)) := by
  apply tendsto_integral_of_dominated_convergence (fun a => ‖H a * p i a u‖)
  · exact fun n => (hφ n).aestronglyMeasurable.mul hp.aestronglyMeasurable
  · exact hH.norm
  · intro n
    refine .of_forall fun a => ?_
    simpa only [norm_mul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right (hb n a) (abs_nonneg (p i a u))
  · exact .of_forall fun a => tendsto_const_nhds.congr' ((hl a).mono fun n hn =>
      congrArg (· * p i a u) hn.symm)

-- A bounded age probe costs at most its supremum times the total pool mass.
private lemma norm_probeMoment_le {d : ℕ} {p : Fin d → ℝ → ℝ → ℝ} {u C : ℝ} {i : Fin d}
    {q : ℝ → ℝ} (hb : ∀ a, |q a| ≤ C) (hp : IntegrableOn (fun a => p i a u) (Ioi 0))
    (hp0 : ∀ a > 0, 0 ≤ p i a u) : ‖probeMoment p q u i‖ ≤ C * ∫ a in Ioi 0, p i a u := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hp.const_mul C)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 a ha)] using
    mul_le_mul_of_nonneg_right (hb a) (hp0 a ha)

-- Componentwise bounds on the transfer matrix give a linear growth estimate in the maximum norm.
private lemma norm_transfer_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ i j, |M i j| ≤ K) (v : Fin d → ℝ) : ‖M *ᵥ v‖ ≤ (d * K) * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [mulVec_apply_eq_sum]
  calc
    _ ≤ ∑ j, ‖M i j * v j‖ := norm_sum_le ..
    _ ≤ ∑ _j : Fin d, K * ‖v‖ := Finset.sum_le_sum fun j _ => by
      rw [norm_mul]; exact mul_le_mul (hM i j) (norm_le_pi_norm v j) (norm_nonneg _) hK
    _ = _ := by simp [mul_assoc]

-- Apply weak transport to the dilated probes. On a compact time interval the bounded input,
-- pool masses and transfer rates give the common linear growth bound required by Grönwall.
private lemma shiftedMoment_ode {d : ℕ} {t₀ t K S : ℝ} {B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {s x : ℝ → Fin d → ℝ} {p : Fin d → ℝ → ℝ → ℝ} (ht : t₀ < t)
    (hK : 0 ≤ K) (hB : ∀ u > t₀, ∀ i j, |B u i j| ≤ K)
    (hS : 0 ≤ S) (hs : ∀ u > t₀, ∀ i, |s u i| ≤ S)
    (hBc : ∀ i j, ContinuousOn (fun u => B u i j) (Ioi t₀))
    (hsc : ContinuousOn s (Ioi t₀)) (hxc : ContinuousOn x (Ioi t₀))
    (hp0 : ∀ u > t₀, ∀ i, ∀ a > 0, 0 ≤ p i a u)
    (hp : ∀ u > t₀, ∀ i, IntegrableOn (fun a => p i a u) (Ioi 0))
    (hm : ∀ u > t₀, ∀ i, IntegrableOn (fun a => a * p i a u) (Ioi 0))
    (hx : ∀ u > t₀, ∀ i, ∫ a in Ioi 0, p i a u = x u i)
    (hw : ∀ q : ℝ → ℝ, ContDiff ℝ 1 q → HasCompactSupport q → ∀ u > t₀, ∀ i,
      HasDerivAt (fun v => probeMoment p q v i)
        (q 0 * s u i + probeMoment p (deriv q) u i + (B u *ᵥ probeMoment p q u) i) u) :
    HasDerivAt (probeMoment p (· + 1))
      (s t + x t + B t *ᵥ probeMoment p (· + 1) t) t := by
  obtain ⟨φ, C, hC, hφ, hb, he⟩ := shiftedAgeProbes
  obtain ⟨a, ha, hat⟩ := exists_between ht
  let b := t + 1
  have htI : t ∈ Ioo a b := ⟨hat, lt_add_one _⟩
  have hsub : Icc a b ⊆ Ioi t₀ := fun u hu => ha.trans_le hu.1
  let f n := probeMoment p (φ n)
  let q n := probeMoment p (deriv (φ n))
  let F := probeMoment p (· + 1)
  let g n u := s u + q n u + B u *ᵥ f n u
  have hd n u (hu : u ∈ Icc a b) : HasDerivAt (f n) (g n u) u :=
    hasDerivAt_pi.mpr fun i => by
      simpa only [f, g, q, Pi.add_apply, (hφ n).2.2, one_mul] using
        hw _ ((hφ n).1.of_le (by simp)) (hφ n).2.1 u (hsub hu) i
  have hcq n : ContinuousOn (q n) (Icc a b) := continuousOn_pi.mpr fun i u hu =>
    (hw _ ((contDiff_infty_iff_deriv.mp (hφ n).1).2.of_le (by simp)) (hφ n).2.1.deriv u
      (hsub hu) i).continuousAt.continuousWithinAt
  have hfield {v w : ℝ → Fin d → ℝ} (hv : ContinuousOn v (Icc a b))
      (hw' : ContinuousOn w (Icc a b)) :
      ContinuousOn (fun u => s u + w u + B u *ᵥ v u) (Icc a b) := by
    apply ((hsc.mono hsub).add hw').add
    apply continuousOn_pi.mpr; intro i
    simp only [mulVec_apply_eq_sum]
    exact continuousOn_finsetSum _ fun j _ => ((hBc i j).mono hsub).mul (continuousOn_pi.mp hv j)
  have hf u (hu : u ∈ Icc a b) : Tendsto (fun n => f n u) atTop (𝓝 (F u)) := by
    apply tendsto_pi_nhds.mpr; intro i
    apply probeMoment_limit (hp u (hsub hu) i) (fun n => (hφ n).1.continuous)
      (H := (· + 1)) _ (fun n z => (hb n z).1) (fun z => (he z).mono fun _ h => h.1)
    simpa [add_mul, Pi.add_def] using (hm u (hsub hu) i).add (hp u (hsub hu) i)
  have hq u (hu : u ∈ Icc a b) i : Tendsto (fun n => q n u i) atTop (𝓝 (x u i)) := by
    have h := probeMoment_limit (hp u (hsub hu) i)
      (fun n => (contDiff_infty_iff_deriv.mp (hφ n).1).2.continuous)
      ((hp u (hsub hu) i).const_mul C)
      (fun n z => (hb n z).2.trans (le_abs_self C)) (fun z => (he z).mono fun _ h => h.2)
    simpa [q, probeMoment, hx u (hsub hu) i] using h
  obtain ⟨X, hX⟩ := isCompact_Icc.exists_bound_of_continuousOn (hxc.mono hsub)
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX t (Ioo_subset_Icc_self htI))
  have hg n u (hu : u ∈ Icc a b) : ‖g n u‖ ≤ (d * K) * ‖f n u‖ + (S + C * X) := by
    have hs' : ‖s u‖ ≤ S := (pi_norm_le_iff_of_nonneg hS).mpr (hs u (hsub hu))
    have hq' : ‖q n u‖ ≤ C * X := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC hX0)).mpr; intro i
      have h := norm_probeMoment_le (fun z => (hb n z).2) (hp u (hsub hu) i) (hp0 u (hsub hu) i)
      rw [hx u (hsub hu) i] at h
      have hx' := ((le_abs_self _).trans (norm_le_pi_norm (x u) i)).trans (hX u hu)
      exact h.trans (mul_le_mul_of_nonneg_left hx' hC)
    calc
      _ ≤ ‖s u + q n u‖ + ‖B u *ᵥ f n u‖ := norm_add_le ..
      _ ≤ _ := by linarith [norm_add_le (s u) (q n u), norm_transfer_le hK (hB u (hsub hu)) (f n u)]
  obtain ⟨D, hD, hbound⟩ := uniformDerivativeBound (K := d * K) (L := S + C * X)
    (by positivity) (by positivity) (hf a ⟨le_rfl, hat.le.trans htI.2.le⟩) hd hg
  apply hasDerivAt_limitOnInterval (G := fun u => s u + x u + B u *ᵥ F u) htI hD hd
    (fun n => hfield (fun u hu => (hd n u hu).continuousAt.continuousWithinAt) (hcq n)) hbound hf
  · intro u hu
    apply tendsto_pi_nhds.mpr; intro i
    simp only [g, Pi.add_apply, mulVec_apply_eq_sum]
    exact (tendsto_const_nhds.add (hq u hu i)).add (tendsto_finsetSum _ fun j _ =>
      (hf u hu).apply_nhds j |>.const_mul (B u i j))
  · exact fun hF => hfield hF (hxc.mono hsub)

-- The shifted first moment differs from the ordinary first moment by exactly the pool mass.
private lemma shiftedMoment_eq {d : ℕ} {p : Fin d → ℝ → ℝ → ℝ} {u : ℝ} {z : Fin d → ℝ}
    (hp : ∀ i, IntegrableOn (fun a => p i a u) (Ioi 0))
    (hm : ∀ i, IntegrableOn (fun a => a * p i a u) (Ioi 0))
    (hz : ∀ i, ∫ a in Ioi 0, p i a u = z i) :
    probeMoment p (· + 1) u = probeMoment p id u + z := by
  funext i
  simp [probeMoment, add_mul, integral_add (hm i) (hp i), hz]

-- Write the componentwise age equation once for the two algebraic forms of its derivative.
private noncomputable def ageRate {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (s z v : Fin d → ℝ) (i : Fin d) : ℝ :=
  1 + ((∑ j, (v j - v i) * M i j * z j) - v i * s i) / z i

-- Quotient rule for ages: the mass terms cancel on substituting mⱼ = vⱼ zⱼ.
private lemma quotientRate {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (s z m v : Fin d → ℝ)
    (hm : ∀ j, v j * z j = m j) (i : Fin d) (hz : z i ≠ 0) :
    ((z i + (M *ᵥ m) i) * z i - m i * ((M *ᵥ z) i + s i)) / z i ^ 2 = ageRate M s z v i := by
  have hsum : (∑ j, (v j - v i) * M i j * z j) = (M *ᵥ m) i - v i * (M *ᵥ z) i := by
    simp only [mulVec_apply_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← hm j]; ring
  rw [ageRate, hsum, ← hm i]
  field_simp; ring

-- Splitting off the receiving pool exhibits the diagonal and the off-diagonal transfers.
private lemma matrixRate {d : ℕ} (B : ℝ → Matrix (Fin d) (Fin d) ℝ) (s : ℝ → Fin d → ℝ)
    (t : ℝ) (z v : Fin d → ℝ) (i : Fin d) :
    (meanAgeMatrix B s t z *ᵥ v) i + 1 = ageRate (B t) (s t) z v i := by
  let U := Finset.univ.erase i
  have hsplit (f : Fin d → ℝ) : ∑ j, f j = ∑ j ∈ U, f j + f i :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hoff : (∑ j ∈ U, meanAgeMatrix B s t z i j * v j) =
      (∑ j ∈ U, B t i j * z j * v j) / z i := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j hj
    rw [meanAgeMatrix, ite_eq_right (Finset.ne_of_mem_erase hj).symm]; ring
  have hdiff : (∑ j ∈ U, (v j - v i) * B t i j * z j) =
      (∑ j ∈ U, B t i j * z j * v j) - (∑ j ∈ U, B t i j * z j) * v i := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [mulVec_apply_eq_sum, hsplit, hoff, ageRate, hsplit, hdiff, meanAgeMatrix, ite_eq_left rfl]
  change _ + ((-s t i - ∑ j ∈ U, B t i j * z j) / z i) * v i + 1 = _
  ring

-- Integrating the flux against a probe commutes with the finite sum over departing pools.
private lemma fluxMoment {d : ℕ} (B : ℝ → Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ → ℝ → ℝ)
    (t : ℝ) (q : ℝ → ℝ) (hq : ∀ j, IntegrableOn (fun a => q a * p j a t) (Ioi 0)) :
    IntegrableOn (fun a => q a * exitDensity B p a t) (Ioi 0) ∧
    (∫ a in Ioi 0, q a * exitDensity B p a t) = ∑ j, lossRate B t j * probeMoment p q t j := by
  have he a : q a * exitDensity B p a t = ∑ j, lossRate B t j * (q a * p j a t) := by
    simp [exitDensity, Finset.mul_sum, mul_left_comm]
  simp_rw [he]
  have hi j := (hq j).const_mul (lossRate B t j)
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const_mul, probeMoment]

/-- **Mean age system of a nonautonomous compartmental system.** For `B(t)` bounded and continuous
on `(t₀, ∞)` with `b_ii(t) < 0`, `b_ij(t) ≥ 0` for `i ≠ j` and column sums `∑ i, b_ij(t) ≤ 0`, and
inputs `s(t) ≥ 0` bounded and continuous on `(t₀, ∞)`, a positive solution `x` of
`x' = B(t) x + s(t)` and its age densities `p_i(·, t) ≥ 0`, integrable with total mass `x_i(t)`,
have the componentwise mean-age ODE and the equivalent matrix ODE. Their joint evolution is a skew
product: its mass component is independent of age, and its age component has a linear homogeneous
part for a prescribed mass trajectory. In particular, differences of age solutions satisfy the
homogeneous linear ODE. The mean of the outgoing age distribution is the loss-flux-weighted mean of
the pool ages.

The McKendrick–von Foerster equation is imposed in its weak age formulation `htransport`,
using compactly supported continuously differentiable probes. The boundary value is
`hboundary`. This formulation accommodates transported initial densities without requiring
classical derivatives across characteristics. `hfirstMoment` explicitly requires the finite
first moments needed for mean ages. The transit-time interpretation is restricted to positive
exit flux; zero exit flux is allowed by the compartment assumptions.

Source: M. Rasmussen et al., "Transit times and mean ages for nonautonomous and autonomous
compartmental systems", Journal of Mathematical Biology 73 (2016), 1379–1398, Sections 3–5,
Definition 1, Eqs. (13)–(16), and Definition 2. https://doi.org/10.1007/s00285-016-0990-8. -/
public theorem hasDerivAt_meanAge_system (d : ℕ) (t₀ : ℝ)
    (B : ℝ → Matrix (Fin d) (Fin d) ℝ) (s x : ℝ → Fin d → ℝ)
    (p : Fin d → ℝ → ℝ → ℝ)
    (hBcont : ∀ i j, ContinuousOn (fun t => B t i j) (Ioi t₀))
    (hBbdd : ∃ C : ℝ, ∀ t > t₀, ∀ i j, |B t i j| ≤ C)
    (hdiag : ∀ t > t₀, ∀ i, B t i i < 0)
    (hoffdiag : ∀ t > t₀, ∀ i j, i ≠ j → 0 ≤ B t i j)
    (hcolumns : ∀ t > t₀, ∀ j, ∑ i, B t i j ≤ 0)
    (hscont : ContinuousOn s (Ioi t₀))
    (hsbdd : ∃ C : ℝ, ∀ t > t₀, ∀ i, |s t i| ≤ C)
    (hsnonneg : ∀ t > t₀, ∀ i, 0 ≤ s t i)
    (hxpositive : ∀ t > t₀, ∀ i, 0 < x t i)
    (hmassODE : ∀ t > t₀, HasDerivAt x (B t *ᵥ x t + s t) t)
    (hpnonneg : ∀ t > t₀, ∀ i, ∀ a ≥ 0, 0 ≤ p i a t)
    (hboundary : ∀ t > t₀, ∀ i, p i 0 t = s t i)
    (hpintegrable : ∀ t > t₀, ∀ i, IntegrableOn (fun a => p i a t) (Ioi 0))
    (hfirstMoment : ∀ t > t₀, ∀ i, IntegrableOn (fun a => a * p i a t) (Ioi 0))
    (hmass : ∀ t > t₀, ∀ i, ∫ a in Ioi 0, p i a t = x t i)
    (htransport : ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∀ t > t₀, ∀ i,
        HasDerivAt (fun u => ∫ a in Ioi 0, φ a * p i a u)
          (φ 0 * s t i + (∫ a in Ioi 0, deriv φ a * p i a t) +
            ∑ j, B t i j * ∫ a in Ioi 0, φ a * p j a t) t) :
    ∀ t > t₀,
      (∀ i, HasDerivAt (fun u => meanAge p x u i)
        (1 + ((∑ j, (meanAge p x t j - meanAge p x t i) * B t i j * x t j) -
          meanAge p x t i * s t i) / x t i) t) ∧
      HasDerivAt (meanAge p x)
        (meanAgeMatrix B s t (x t) *ᵥ meanAge p x t + fun _ => 1) t ∧
      HasDerivAt (fun u => (x u, meanAge p x u))
        (compartmentRhs B s t (x t) (meanAge p x t)) t ∧
      (∀ α : ℝ → Fin d → ℝ,
        (∀ u > t₀, HasDerivAt (fun v => (x v, α v))
          (compartmentRhs B s u (x u) (α u)) u) ↔
        (∀ u > t₀, HasDerivAt α
          (meanAgeMatrix B s u (x u) *ᵥ α u + fun _ => 1) u)) ∧
      (∀ α β : ℝ → Fin d → ℝ,
        (∀ u > t₀, HasDerivAt α
          (meanAgeMatrix B s u (x u) *ᵥ α u + fun _ => 1) u) →
        (∀ u > t₀, HasDerivAt β
          (meanAgeMatrix B s u (x u) *ᵥ β u + fun _ => 1) u) →
        HasDerivAt (fun u => α u - β u)
          (meanAgeMatrix B s t (x t) *ᵥ (α t - β t)) t) ∧
      (∀ j, 0 ≤ lossRate B t j) ∧
      IntegrableOn (fun a => exitDensity B p a t) (Ioi 0) ∧
      IntegrableOn (fun a => a * exitDensity B p a t) (Ioi 0) ∧
      (∀ a ≥ 0, 0 ≤ exitDensity B p a t) ∧
      (∫ a in Ioi 0, exitDensity B p a t) = ∑ j, lossRate B t j * x t j ∧
      (0 < ∑ j, lossRate B t j * x t j →
        0 < (∫ a in Ioi 0, exitDensity B p a t) ∧
        transitTime B p t =
          (∑ j, meanAge p x t j * lossRate B t j * x t j) /
            ∑ j, lossRate B t j * x t j) := by
  intro t ht
  obtain ⟨K, hK⟩ := hBbdd
  obtain ⟨S, hS⟩ := hsbdd
  have hcoeff u (hu : t₀ < u) i j : |B u i j| ≤ max K 0 :=
    (abs_entry_le_departure (hdiag u hu) (hoffdiag u hu) (hcolumns u hu) i j).trans
      ((neg_le_abs _).trans ((hK u hu j j).trans (le_max_left ..)))
  have hshift := shiftedMoment_ode ht (le_max_right K 0) hcoeff (le_max_right S 0)
    (fun u hu i => (hS u hu i).trans (le_max_left ..)) hBcont hscont
    (fun u hu => (hmassODE u hu).continuousAt.continuousWithinAt)
    (fun u hu i a ha => hpnonneg u hu i a ha.le) hpintegrable hfirstMoment hmass htransport
  let m := probeMoment p id
  have hmx u (hu : t₀ < u) : probeMoment p (· + 1) u = m u + x u :=
    shiftedMoment_eq (hpintegrable u hu) (hfirstMoment u hu) (hmass u hu)
  have hmoment : HasDerivAt m (x t + B t *ᵥ m t) t := by
    apply ((hshift.sub (hmassODE t ht)).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [Ioi_mem_nhds ht] with u hu using by simp [hmx u hu]
    · rw [hmx t ht, Matrix.mulVec_add]; abel
  have hmul j : meanAge p x t j * x t j = m t j := div_mul_cancel₀ _ (hxpositive t ht j).ne'
  have hage i : HasDerivAt (fun u => meanAge p x u i)
      (ageRate (B t) (s t) (x t) (meanAge p x t) i) t := by
    apply ((hasDerivAt_pi.mp hmoment i).div (hasDerivAt_pi.mp (hmassODE t ht) i)
      (hxpositive t ht i).ne').congr_deriv
    exact quotientRate _ _ _ _ _ hmul i (hxpositive t ht i).ne'
  have hvec : HasDerivAt (meanAge p x)
      (meanAgeMatrix B s t (x t) *ᵥ meanAge p x t + fun _ => 1) t :=
    hasDerivAt_pi.mpr fun i => (hage i).congr_deriv (matrixRate B s t _ _ i).symm
  have hl j : 0 ≤ lossRate B t j := neg_nonneg.mpr (hcolumns t ht j)
  have hflux := fluxMoment B p t (fun _ => 1) (by simpa using hpintegrable t ht)
  simp only [one_mul, probeMoment, hmass t ht] at hflux
  have hflux₁ := fluxMoment B p t id (hfirstMoment t ht)
  simp only [id_eq] at hflux₁
  refine ⟨hage, hvec, (hmassODE t ht).prodMk hvec, ?_, ?_, hl, hflux.1, hflux₁.1, ?_, hflux.2, ?_⟩
  · intro α
    constructor
    · intro h u hu
      simpa [compartmentRhs] using (h u hu).hasFDerivAt.snd.hasDerivAt
    · exact fun h u hu => (hmassODE u hu).prodMk (h u hu)
  · intro α β hα hβ
    apply ((hα t ht).sub (hβ t ht)).congr_deriv
    rw [Matrix.mulVec_sub]; abel
  · intro a ha
    apply Finset.sum_nonneg; intro j _
    apply mul_nonneg (hl j)
    rcases ha.eq_or_lt with rfl | ha
    · rw [hboundary t ht]; exact hsnonneg t ht j
    · exact hpnonneg t ht j a ha.le
  · intro hpos
    refine ⟨hflux.2.symm ▸ hpos, ?_⟩
    rw [transitTime, hflux.2, hflux₁.2]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    change lossRate B t j * m t j = _
    rw [← hmul j]; ring

end WantedExt.Biology.MeanAgeSystemWanted

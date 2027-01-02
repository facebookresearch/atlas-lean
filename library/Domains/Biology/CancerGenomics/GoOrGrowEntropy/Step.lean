/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Galerkin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Iteration and estimates on finite time intervals

The trial space stays fixed throughout a trajectory. Including the constant test function gives
an approximate mass comparison. The error in this comparison tends to zero with the penalty,
independently of the dimension of the trial space.
-/

open MeasureTheory Set Filter Topology Real
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

@[expose] public section

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

variable {n k : ℕ} {M : EntropyModel n} {K h ε δ C : ℝ} {φ : Fin k → E n → ℝ}

/-- Integrated migrating mass in a state. -/
noncomputable def State.mass (u : M.State K) : ℝ := ∫ x in M.Ω, u.m x

/-- Total energy controls the migrating mass, which is nonnegative. -/
lemma State.mass_bounds (u : M.State K) : 0 ≤ u.mass ∧ u.mass ≤ u.total := by
  have hm : 0 ≤ᵐ[volume.restrict M.Ω] u.m :=
    ae_restrict_of_forall_mem M.open_domain.measurableSet fun _ hx => (u.bm _ (subset_closure hx)).1
  refine ⟨integral_nonneg_of_ae hm, integral_mono_of_nonneg hm
    ((u.energy_continuous.integrableOn_compact M.domain.2.2.2.1.isCompact_closure).mono_set
      subset_closure) ?_⟩
  obtain ⟨b, hb, hl⟩ := energy_lower M
  apply ae_restrict_of_forall_mem M.open_domain.measurableSet
  intro x hx
  exact ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right
    (by positivity))).trans (hl u x (subset_closure hx))

/-- Integrated dissipation is nonnegative for every state and entropy field. -/
lemma State.loss_nonneg (u : M.State K) (q : E n → ℝ) : 0 ≤ u.loss q :=
  integral_nonneg_of_ae (ae_restrict_of_forall_mem M.open_domain.measurableSet fun _ hx =>
    u.dissipation_nonneg q (subset_closure hx))

/-- A trajectory with cutoff `K`, time step `h`, positive coefficient penalty `ε`, and test family
`φ`. The positive constants `δ,C` enter the step estimate, with `hC ≤ 1/2`. Index `i` labels
both the old state and the coefficient vector producing state `i+1`. -/
structure Trajectory (M : EntropyModel n) (K h ε δ C : ℝ) (φ : Fin k → E n → ℝ) where
  step : M.Admissible h
  penalty : 0 < ε
  margin : 0 < δ
  growth : 0 < C
  small : h * C ≤ 1 / 2
  smooth : ∀ j, ContDiffOn ℝ 1 (φ j) (closure M.Ω)
  /-- State at grid time `i h`. -/
  u : ℕ → M.State K
  /-- Trial coefficients for the step from `i` to `i+1`. -/
  a : ℕ → E k
  advance : ∀ i, u (i + 1) = (u i).advance step (trial φ (a i)) (trial_smooth M smooth (a i))
  balance : ∀ i j, (∫ x in M.Ω, (u i).residual (u (i + 1)) h (trial φ (a i)) (φ j) x) +
    h * ε * a i j = 0
  energy : ∀ i, (u (i + 1)).total - (u i).total + h * δ * (u (i + 1)).loss (trial φ (a i)) +
    h * ε * ‖a i‖ ^ 2 ≤ h * C * ((u (i + 1)).total + (u i).total)

/-- There are positive constants `δ,C` such that a trajectory exists from each initial state
for each admissible step with `hC ≤ 1/2`, positive penalty and finite family of `C¹` tests. -/
theorem exists_trajectory (M : EntropyModel n) :
    ∃ δ > 0, ∃ C > 0, ∀ {K h ε : ℝ}, M.Admissible h → h * C ≤ 1 / 2 → 0 < ε →
      ∀ {k : ℕ} {φ : Fin k → E n → ℝ}, (∀ j, ContDiffOn ℝ 1 (φ j) (closure M.Ω)) →
      ∀ o : M.State K, ∃ t : M.Trajectory K h ε δ C φ, t.u 0 = o := by
  obtain ⟨δ, hδ, C, hC, hs⟩ := M.exists_step
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro K h ε hh hsmall hε k φ hφ o
  choose a ha using fun v : M.State K => hs v hh (by linarith) hε hφ
  let nextState (v : M.State K) := v.advance hh (trial φ (a v)) (trial_smooth M hφ (a v))
  let u (i : ℕ) := nextState^[i] o
  have hu (i : ℕ) : u (i + 1) = nextState (u i) := Function.iterate_succ_apply' _ _ _
  refine ⟨⟨hh, hε, hδ, hC, hsmall, hφ, u, fun i => a (u i), hu, ?_, ?_⟩, rfl⟩
  · intro i j
    rw [hu]
    exact (ha (u i)).1 j
  · intro i
    rw [hu]
    exact (ha (u i)).2

namespace Trajectory

variable (t : M.Trajectory K h ε δ C φ)

/-- Entropy variable producing the state at time `(i+1)h`. -/
noncomputable def q (i : ℕ) := trial φ (t.a i)

/-- Sum of the weighted dissipation and the squared coefficient penalty in step `i`. -/
noncomputable def cost (i : ℕ) := h * δ * (t.u (i + 1)).loss (t.q i) + h * ε * ‖t.a i‖ ^ 2

/-- The cost of each step is nonnegative. -/
lemma cost_nonneg (i : ℕ) : 0 ≤ t.cost i :=
  add_nonneg (mul_nonneg (mul_pos t.step.pos t.margin).le ((t.u _).loss_nonneg _))
    (mul_nonneg (mul_pos t.step.pos t.penalty).le (sq_nonneg _))

private lemma growth_step (i : ℕ) :
    (t.u (i + 1)).total + t.cost i ≤ (1 + 4 * h * C) * (t.u i).total := by
  have hp := mul_pos t.step.pos t.growth
  have he : (t.u (i + 1)).total - (t.u i).total + t.cost i ≤
      h * C * ((t.u (i + 1)).total + (t.u i).total) := by
    rw [cost, ← add_assoc]
    exact t.energy i
  have h₀ := (t.u i).mass_bounds.1.trans (t.u i).mass_bounds.2
  have hb : 0 ≤ 1 - 2 * h * C := by linarith only [t.small]
  apply le_of_mul_le_mul_left _ (show 0 < 1 - h * C by linarith only [t.small])
  linarith only [he, mul_nonneg hp.le (t.cost_nonneg i), mul_nonneg (mul_nonneg hp.le hb) h₀]

/-- The energy at grid time `Nh` plus all preceding step costs is at most the initial energy
multiplied by `exp (4 C N h)`, by `discrete_gronwall` applied to this cumulative quantity. -/
theorem cumulative (N : ℕ) :
    (t.u N).total + ∑ i ∈ Finset.range N, t.cost i ≤ (t.u 0).total * exp (4 * C * N * h) := by
  let F (i : ℕ) := (t.u i).total + ∑ j ∈ Finset.range i, t.cost j
  have hh := t.step.pos
  have hC := t.growth
  have h₀ : 0 ≤ F 0 := by
    simpa [F] using (t.u 0).mass_bounds.1.trans (t.u 0).mass_bounds.2
  have hstep (i : ℕ) (_ : 0 ≤ i) : F (i + 1) ≤ (1 + 4 * h * C) * F i + 0 := by
    unfold F
    rw [Finset.sum_range_succ]
    have hp := Finset.sum_nonneg (s := Finset.range i) (fun j _ => t.cost_nonneg j)
    linarith only [t.growth_step i, mul_nonneg (show 0 ≤ 4 * h * C by positivity) hp]
  have hbound := discrete_gronwall (b := fun _ => 0) (c := fun _ => 4 * h * C) h₀ hstep
    (fun _ _ => by positivity) (fun _ _ => le_rfl) (Nat.zero_le N)
  simpa [F, mul_assoc, mul_comm, mul_left_comm] using hbound

/-- The sum of the absolute coefficient penalties, estimated by the trajectory cost and the
length `Nh` of the time interval. -/
lemma penalty_sum (N : ℕ) :
    (∑ i ∈ Finset.range N, h * ε * ‖t.a i‖) ≤
      √(N * h * ε * ((t.u 0).total * exp (4 * C * N * h))) := by
  have hh := t.step.pos
  have he := t.penalty
  have hsum : (∑ i ∈ Finset.range N, h * ε * ‖t.a i‖ ^ 2) ≤
      (t.u 0).total * exp (4 * C * N * h) := by
    apply le_trans _ (t.cumulative N)
    apply le_add_of_nonneg_of_le ((t.u N).mass_bounds.1.trans (t.u N).mass_bounds.2)
    exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_left
      (mul_nonneg (mul_pos hh t.margin).le ((t.u (i + 1)).loss_nonneg _))
  rw [← Finset.mul_sum] at hsum ⊢
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun i => ‖t.a i‖)
  rw [Finset.card_range] at hsq
  linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (h * ε)),
    mul_le_mul_of_nonneg_left hsum (show 0 ≤ (N : ℝ) * h * ε by positivity)]

private lemma switching (j : Fin k) (hj : φ j = fun _ => 1) (i : ℕ) :
    (t.u (i + 1)).mass - (t.u i).mass ≤
      h * (M.P.lam * M.A * volume.real M.Ω - M.P.γ * (t.u (i + 1)).mass) + h * ε * ‖t.a i‖ := by
  have hb := t.balance i j
  rw [hj] at hb
  have hconst : fderivWithin ℝ (fun _ : E n => (1 : ℝ)) (closure M.Ω) = 0 :=
    fderivWithin_const _
  simp only [State.residual, dx, hconst, Pi.zero_apply, zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, mul_one] at hb
  have hi {f : E n → ℝ} (hf : ContDiffOn ℝ 1 f (closure M.Ω)) : IntegrableOn f M.Ω :=
    (hf.continuousOn.integrableOn_compact M.domain.2.2.2.1.isCompact_closure).mono_set
      subset_closure
  have hv := hi (t.u (i + 1)).cm
  have ho := hi (t.u i).cm
  have hp := hi (t.u (i + 1)).cp
  have h₁ : IntegrableOn (fun x => (t.u (i + 1)).m x - (t.u i).m x) M.Ω := hv.sub ho
  have h₂ : IntegrableOn (fun x => M.P.lam * (t.u (i + 1)).p x - M.P.γ * (t.u (i + 1)).m x)
      M.Ω := (hp.const_mul _).sub (hv.const_mul _)
  rw [integral_sub h₁ (h₂.const_mul _), integral_sub hv ho, integral_const_mul,
    integral_sub (hp.const_mul _) (hv.const_mul _), integral_const_mul, integral_const_mul] at hb
  have hlu := setIntegral_mono_on hp (integrableOn_const M.domain.2.2.2.1.measure_lt_top.ne)
    M.open_domain.measurableSet (fun x hx => ((t.u (i + 1)).bp x (subset_closure hx)).2)
  rw [setIntegral_const, smul_eq_mul] at hlu
  have hj' := (neg_le_abs (t.a i j)).trans (PiLp.norm_apply_le (t.a i) j)
  unfold State.mass
  linarith only [hb, mul_le_mul_of_nonneg_left hlu (mul_pos t.step.pos M.P.lam_pos).le,
    mul_le_mul_of_nonneg_left hj' (mul_pos t.step.pos t.penalty).le]

/-- When the constant one is among the tests, the migrating mass at grid time `Nh` is bounded
by the larger of its initial value and `λA|Ω|/γ`, plus the square root of the product of
`Nh`, the coefficient penalty parameter and the exponential energy bound. -/
theorem mass_bound (j : Fin k) (hj : φ j = fun _ => 1) (N : ℕ) :
    (t.u N).mass ≤ max (t.u 0).mass (M.P.lam * M.A * volume.real M.Ω / M.P.γ) +
      √(N * h * ε * ((t.u 0).total * exp (4 * C * N * h))) := by
  let B := max (t.u 0).mass (M.P.lam * M.A * volume.real M.Ω / M.P.γ)
  have hh := t.step.pos
  have hε := t.penalty
  apply le_trans _ (add_le_add_right (t.penalty_sum N) B)
  induction N with
  | zero => simp [B]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    rcases le_total (t.u (N + 1)).mass B with hl | hl
    · exact hl.trans (le_add_of_nonneg_right (by positivity))
    have haux := (div_le_iff₀ M.P.γ_pos).mp ((le_max_right _ _).trans hl)
    linarith only [ih, t.switching j hj N, mul_le_mul_of_nonneg_left haux hh.le]

end Trajectory

/-- On the closure, the operator norm squared of the derivative of a field is the sum of the
squares of its coordinate derivatives, by `EuclideanSpace.norm_sq_eq` applied to the Riesz
representative. The identity also holds off the closure for the same within derivative. -/
lemma dx_norm_sq (M : EntropyModel n) (f : E n → ℝ) (x : E n) :
    ‖fderivWithin ℝ f (closure M.Ω) x‖ ^ 2 = ∑ i, (M.dx f i x) ^ 2 := by
  let L := fderivWithin ℝ f (closure M.Ω) x
  let g := (InnerProductSpace.toDual ℝ (E n)).symm L
  have he (i : Fin n) : M.dx f i x = g i := by
    change L (EuclideanSpace.single i 1) = _
    rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]
    simp [g]
  have hn : ‖g‖ = ‖L‖ := (InnerProductSpace.toDual ℝ (E n)).symm.norm_map L
  change ‖L‖ ^ 2 = _
  rw [← hn, EuclideanSpace.norm_sq_eq]
  simp only [he, Real.norm_eq_abs, sq_abs]

/-- A field continuous on the closure has an integrable square on the domain, by
`ContinuousOn.integrableOn_compact` on the closure. -/
lemma integrable_sq (M : EntropyModel n) {f : E n → ℝ} (hf : ContinuousOn f (closure M.Ω)) :
    IntegrableOn (fun x => f x ^ 2) M.Ω :=
  ((hf.pow 2).integrableOn_compact M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure

/-- For a `C¹` field on the closure, each squared coordinate derivative is integrable on the
domain by `dx_continuous` and `integrable_sq`. -/
lemma integrable_dx_sq (M : EntropyModel n) {f : E n → ℝ}
    (hf : ContDiffOn ℝ 1 f (closure M.Ω)) (i : Fin n) :
    IntegrableOn (fun x => M.dx f i x ^ 2) M.Ω := M.integrable_sq (M.dx_continuous hf i)

/-- On the interior of the domain the within derivative agrees with the unrestricted derivative
of a `C¹` field on the closure. -/
lemma hasFDerivAt_interior (M : EntropyModel n) {f : E n → ℝ}
    (hf : ContDiffOn ℝ 1 f (closure M.Ω)) {x : E n} (hx : x ∈ M.Ω) :
    HasFDerivAt f (fderivWithin ℝ f (closure M.Ω) x) x :=
  ((hf.differentiableOn one_ne_zero x (subset_closure hx)).hasFDerivWithinAt).hasFDerivAt
    (mem_of_superset (M.open_domain.mem_nhds hx) subset_closure)

/-- The state energy controls the sum of the integrated squared derivative norms of both
nondiffusing components with a single factor independent of the cutoff and state. -/
theorem state_gradient_bound (M : EntropyModel n) :
    ∃ B > 0, ∀ {K} (u : M.State K),
      (∫ x in M.Ω, ‖fderivWithin ℝ u.p (closure M.Ω) x‖ ^ 2) +
        (∫ x in M.Ω, ‖fderivWithin ℝ u.v (closure M.Ω) x‖ ^ 2) ≤ B * u.total := by
  obtain ⟨b, hb, he⟩ := M.energy_lower
  refine ⟨b⁻¹, inv_pos.mpr hb, ?_⟩
  intro K u
  have hi {f : E n → ℝ} (hf : ContDiffOn ℝ 1 f (closure M.Ω)) :=
    M.integrable_sq (hf.continuousOn_fderivWithin M.domain.uniqueDiffOn_closure le_rfl).norm
  have hi₁ : IntegrableOn (fun x => ‖fderivWithin ℝ u.p (closure M.Ω) x‖ ^ 2) M.Ω := hi u.cp
  have hi₂ : IntegrableOn (fun x => ‖fderivWithin ℝ u.v (closure M.Ω) x‖ ^ 2) M.Ω := hi u.cv
  have he' : IntegrableOn u.energy M.Ω :=
    (u.energy_continuous.integrableOn_compact M.domain.2.2.2.1.isCompact_closure).mono_set
      subset_closure
  rw [le_inv_mul_iff₀ hb, ← integral_add hi₁ hi₂, ← integral_const_mul]
  apply setIntegral_mono_on _ he' M.open_domain.measurableSet
  · intro x hx
    have hx' := subset_closure hx
    simp only [dx_norm_sq, ← Finset.sum_add_distrib]
    exact (le_add_of_nonneg_left (add_nonneg zero_le_one (u.bm x hx').1)).trans (he u x hx')
  · exact (hi₁.add hi₂).const_mul b

namespace Trajectory

variable (t : M.Trajectory K h ε δ C φ)

/-- For `c ≥ 0`, the shifted square root of the new migrating density is `C¹` on the closure. -/
lemma sqrt_smooth (j : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ContDiffOn ℝ 1 (fun x => √(c + (t.u (j + 1)).m x)) (closure M.Ω) := by
  apply (contDiffOn_const.add (t.u (j + 1)).cm).sqrt
  intro x _
  rw [t.advance j]
  exact (add_pos_of_nonneg_of_pos hc (cutoffDensity_mem (t.u j).pos (t.q j x)).1).ne'

/-- At positive grid indices, the partial derivative of `√(c+m)` for `c ≥ 0` equals the
mobility times the partial derivative of the entropy field divided by `2√(c+m)` on the domain. -/
lemma dx_sqrt (j : ℕ) {c : ℝ} (hc : 0 ≤ c) (i : Fin n) {x : E n} (hx : x ∈ M.Ω) :
    let m := (t.u (j + 1)).m
    M.dx (fun y => √(c + m y)) i x = m x * (1 - m x / K) * M.dx (t.q j) i x / (2 * √(c + m x)) := by
  intro m
  have hm : 0 < m x := by
    unfold m
    rw [t.advance j]
    exact (cutoffDensity_mem (t.u j).pos (t.q j x)).1
  have hd := M.hasFDerivAt_interior (t.u (j + 1)).cm hx
  have hs := (hd.const_add c).sqrt (add_pos_of_nonneg_of_pos hc hm).ne'
  have hx' := subset_closure hx
  have he : M.dx m i x = m x * (1 - m x / K) * M.dx (t.q j) i x := by
    have hq := M.hasFDerivAt_interior (trial_smooth M t.smooth (t.a j)) hx
    have hdq := (cutoffDensity_deriv (t.u j).pos (t.q j x)).comp_hasFDerivAt x hq
    have hm' : m = cutoffDensity K ∘ t.q j := by unfold m; rw [t.advance j]; rfl
    unfold dx
    rw [hm', hdq.hasFDerivWithinAt.fderivWithin (M.domain.uniqueDiffOn_closure x hx')]
    rfl
  rw [← he]
  unfold dx m
  rw [hs.hasFDerivWithinAt.fderivWithin (M.domain.uniqueDiffOn_closure x hx'), smul_apply,
    smul_eq_mul]
  ring

private lemma weighted_squares (j : ℕ) {c : ℝ} (hc : 0 ≤ c) (i : Fin n)
    {x : E n} (hx : x ∈ M.Ω) :
    let u := t.u (j + 1)
    4 * M.dx (fun y => √(c + u.m y)) i x ^ 2 +
      (√(u.m x) * M.dx u.p i x) ^ 2 + (√(u.m x) * M.dx u.v i x) ^ 2 ≤
      u.m x * (1 - u.m x / K) * M.dx (t.q j) i x ^ 2 +
        u.m x * M.dx u.p i x ^ 2 + u.m x * M.dx u.v i x ^ 2 := by
  intro u
  have hm : 0 < u.m x := by
    unfold u
    rw [t.advance j]
    exact (cutoffDensity_mem (t.u j).pos (t.q j x)).1
  have ha := sub_nonneg.mpr ((div_le_one u.pos).mpr (u.bm x (subset_closure hx)).2)
  have hp := add_pos_of_nonneg_of_pos hc hm
  have h₁ := mul_le_of_le_one_right hm.le (sub_le_self (1 : ℝ) (div_nonneg hm.le u.pos.le))
  have h₂ := h₁.trans (le_add_of_nonneg_left hc)
  have h₃ := t.dx_sqrt j hc i hx
  rw [h₃, mul_pow (√(u.m x)), mul_pow (√(u.m x)), sq_sqrt hm.le]
  apply add_le_add_left
  apply add_le_add_left
  rw [div_pow, mul_pow (2 : ℝ), sq_sqrt hp.le]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (mul_nonneg hm.le ha) (sq_nonneg (M.dx (t.q j) i x)))]

/-- At the new state of step `j`, and for every nonnegative shift `c`, four times the
integrated squared derivative norm of `√(c+m)` plus the two integrated weighted gradient
squares is at most the integrated dissipation. -/
theorem weighted_gradient_bound (j : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    let u := t.u (j + 1)
    4 * (∫ x in M.Ω, ‖fderivWithin ℝ (fun y => √(c + u.m y)) (closure M.Ω) x‖ ^ 2) +
      (∫ x in M.Ω, ∑ i, (√(u.m x) * M.dx u.p i x) ^ 2) +
      (∫ x in M.Ω, ∑ i, (√(u.m x) * M.dx u.v i x) ^ 2) ≤ u.loss (t.q j) := by
  intro u
  have hd := (t.sqrt_smooth j hc).continuousOn_fderivWithin M.domain.uniqueDiffOn_closure le_rfl
  have hi := M.integrable_sq hd.norm
  have hw {f : E n → ℝ} (hf : ContDiffOn ℝ 1 f (closure M.Ω)) :
      IntegrableOn (fun x => ∑ i, (√(u.m x) * M.dx f i x) ^ 2) M.Ω := by
    apply integrable_finsetSum
    exact fun i _ => M.integrable_sq (u.cm.continuousOn.sqrt.mul (M.dx_continuous hf i))
  apply le_trans (b := ∫ x in M.Ω,
    (4 * ‖fderivWithin ℝ (fun y => √(c + u.m y)) (closure M.Ω) x‖ ^ 2 +
      (∑ i, (√(u.m x) * M.dx u.p i x) ^ 2) + ∑ i, (√(u.m x) * M.dx u.v i x) ^ 2))
  · have hadd : IntegrableOn (fun x =>
        4 * ‖fderivWithin ℝ (fun y => √(c + u.m y)) (closure M.Ω) x‖ ^ 2 +
          ∑ i, (√(u.m x) * M.dx u.p i x) ^ 2) M.Ω := (hi.const_mul 4).add (hw u.cp)
    rw [integral_add hadd (hw u.cv), integral_add (hi.const_mul 4) (hw u.cp), integral_const_mul]
  have hdiss := u.dissipation_continuous (trial_smooth M t.smooth (t.a j))
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
    ((hdiss.integrableOn_compact M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure)
  apply ae_restrict_of_forall_mem M.open_domain.measurableSet
  intro x hx
  simp only [dx_norm_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => t.weighted_squares j hc i hx

/-- In dimension at most three, the square root of the second moment of the migrating density
at each positive grid index is at most a fixed domain constant times the sum of the mass and
integrated dissipation at that step. -/
theorem slice_bound (M : EntropyModel n) (hn : n ≤ 3) :
    ∃ B > 0, ∀ {k : ℕ} {K h ε δ C : ℝ} {φ : Fin k → E n → ℝ}
      (t : M.Trajectory K h ε δ C φ) (j : ℕ),
      let u := t.u (j + 1)
      √(∫ x in M.Ω, u.m x ^ 2) ≤ B * (u.mass + u.loss (t.q j)) := by
  obtain ⟨B, hB, h⟩ := M.domain.fourth_estimate hn
  refine ⟨√B, sqrt_pos.mpr hB, ?_⟩
  intro k K hstep ε δ C φ t j u
  let f := fun x => √(0 + u.m x)
  have hc : ContDiffOn ℝ 1 f (closure M.Ω) := t.sqrt_smooth j le_rfl
  have hG := hc.continuousOn_fderivWithin M.domain.uniqueDiffOn_closure le_rfl
  have hu₂ : (∫ x in M.Ω, f x ^ 2) = u.mass := by
    apply setIntegral_congr_fun M.open_domain.measurableSet
    intro x hx
    simp only [f, zero_add, sq_sqrt (u.bm x (subset_closure hx)).1]
  have hu₄ : (∫ x in M.Ω, f x ^ 4) = ∫ x in M.Ω, u.m x ^ 2 := by
    apply setIntegral_congr_fun M.open_domain.measurableSet
    intro x hx
    change f x ^ 4 = u.m x ^ 2
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    simp only [f, zero_add, sq_sqrt (u.bm x (subset_closure hx)).1]
  have hg₀ : 0 ≤ ∫ x in M.Ω, ‖fderivWithin ℝ f (closure M.Ω) x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hgrad : (∫ x in M.Ω, ‖fderivWithin ℝ f (closure M.Ω) x‖ ^ 2) ≤ u.loss (t.q j) := by
    have hd := t.weighted_gradient_bound j (c := 0) le_rfl
    have hp : 0 ≤ ∫ x in M.Ω, ∑ i, (√(u.m x) * M.dx u.p i x) ^ 2 :=
      integral_nonneg fun _ => by positivity
    have hv : 0 ≤ ∫ x in M.Ω, ∑ i, (√(u.m x) * M.dx u.v i x) ^ 2 :=
      integral_nonneg fun _ => by positivity
    dsimp only at hd
    unfold f u at *
    linarith only [hd, hg₀, hp, hv]
  have he := h hc.continuousOn hG (fun _ hx => M.hasFDerivAt_interior hc hx)
  rw [hu₂, hu₄] at he
  have hb := u.mass_bounds.1
  have hl := u.loss_nonneg (t.q j)
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [mul_pow, sq_sqrt hB.le]
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hB.le
  linarith only [pow_le_pow_left₀ hg₀ hgrad 2, mul_nonneg hb hl]

end Trajectory

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

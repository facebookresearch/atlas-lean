/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Duality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for Fisher–KPP states

An affine supersolution controls all short-time states with a common initial upper
bound. For longer treatment intervals we use either nonnegative growth or the
invariant unit interval.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Set Filter Function
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

variable {d : ℕ} {Ω : Set (E d)} {D u₀ : E d → ℝ} {d₀ T M Γ ρ B U : ℝ}
    {u R a : ℝ → E d → ℝ}

/-- A weak Fisher–KPP solution has square-integrable cylinder values, independently
of the signs of its data or coefficient. -/
public theorem fisher_mem (h : IsFisherKPPWeakSolution Ω D a u₀ T u) :
    MemLp (uncurry u) 2 (cylinder Ω T) := by
  obtain ⟨_, h⟩ := h
  rw [cylinder_eq]; exact h.spatialWeakGradient.memLp

/-- In dimension at most three on a smooth bounded domain with positive time horizon,
admissible diffusion, bounded growth and nonnegative `L²` initial data, every weak
solution is nonnegative on the cylinder almost everywhere. -/
public theorem fisher_nonneg (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : IsAdmissibleDiffusivity Ω D d₀) (ha : MemLp (uncurry a) ⊤ (cylinder Ω T))
    (hi : MemLp u₀ 2 (volume.restrict Ω)) (hn : 0 ≤ᵐ[volume.restrict Ω] u₀)
    (hu : IsFisherKPPWeakSolution Ω D a u₀ T u) : 0 ≤ᵐ[cylinder Ω T] uncurry u := by
  obtain ⟨A, hA, hdiff⟩ := diffusion_exists hD
  have he : FisherPath A T a u₀ u := carries_fisher hΩ hd hT hD.memLp_top hA ha hi hu
  have hb : ∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ lpNorm (uncurry a) ⊤ (cylinder Ω T) :=
    ae_le_lpNorm_exponent_top ha
  have h := he.nonneg hΩ hd hT hdiff hA lpNorm_nonneg hb hn
  exact ae_cylinder (p := fun x => 0 ≤ x) measurableSet_Ici (fisher_mem hu).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => h _ (Ioo_subset_Icc_self ht))

private lemma scalar_barrier (hB : 0 ≤ B) (hU : 1 ≤ U) :
    ∃ δ > 0, ∃ m ≥ 0, ∀ t ∈ Icc 0 δ, U + t * m ≤ 2 * U ∧
      ∀ a : ℝ, |a| ≤ B → a * (U + t * m) * (1 - (U + t * m)) ≤ m := by
  have hu := zero_lt_one.trans_le hU
  let m := B * (2 * U) * (1 + 2 * U)
  have hm : 0 ≤ m := by unfold m; positivity
  refine ⟨U / (m + 1), by positivity, m, hm, fun t ht => ?_⟩
  have ht' := ht.1
  have hl : 1 ≤ U + t * m := hU.trans (le_add_of_nonneg_right (mul_nonneg ht' hm))
  have hh : U + t * m ≤ 2 * U := by linarith [(le_div_iff₀ (by positivity)).mp ht.2]
  refine ⟨hh, fun a ha => (le_abs_self _).trans ?_⟩
  rw [abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans_le hl), abs_of_nonpos (sub_nonpos.mpr hl)]
  exact mul_le_mul (mul_le_mul ha hh (zero_le_one.trans hl) hB) (by linarith)
    (by linarith) (by positivity)

/-- For a smooth bounded domain of dimension at most three, admissible diffusivity,
essentially bounded growth of magnitude at most `B ≥ 0` almost everywhere, and
nonnegative initial data in `L²` of norm at most `ofReal K`, bounded above by `U ≥ 1`
almost everywhere, a common positive horizon gives existence and the bound `0 ≤ u ≤ 2U`
almost everywhere on each shorter positive cylinder, including the full horizon. This
also holds for longer intervals when growth is nonnegative almost everywhere or
the initial data are bounded above by one almost everywhere. -/
public theorem bounded_regimes (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3)
    (hd₀ : 0 < d₀) (K : ℝ) (hB : 0 ≤ B) (hU : 1 ≤ U) :
    ∃ δ > 0, ∀ T > 0, ∀ (D : E d → ℝ) (a : ℝ → E d → ℝ) (u₀ : E d → ℝ),
      IsAdmissibleDiffusivity Ω D d₀ → MemLp (uncurry a) ⊤ (cylinder Ω T) →
      (∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B) → MemLp u₀ 2 (volume.restrict Ω) →
      0 ≤ᵐ[volume.restrict Ω] u₀ → eLpNorm u₀ 2 (volume.restrict Ω) ≤ ENNReal.ofReal K →
      (∀ᵐ r ∂(volume.restrict Ω), u₀ r ≤ U) →
      (T ≤ δ ∨ 0 ≤ᵐ[cylinder Ω T] uncurry a ∨ ∀ᵐ r ∂(volume.restrict Ω), u₀ r ≤ 1) →
      (∃ u, IsFisherKPPWeakSolution Ω D a u₀ T u) ∧
      ∀ u, IsFisherKPPWeakSolution Ω D a u₀ T u →
        ∀ᵐ p ∂cylinder Ω T, 0 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ 2 * U := by
  obtain ⟨s, hs, H⟩ := local_existence hΩ hd hd₀ K hB
  obtain ⟨t, ht, m, hm, hbar⟩ := scalar_barrier hB hU
  refine ⟨min s t, lt_min hs ht, fun T hT D a u₀ hD ha hb hi hn hk hu hcase => ⟨?_, ?_⟩⟩
  · rcases hcase with h | h
    · exact H T ⟨hT, h.trans (min_le_left _ _)⟩ D a u₀ hD ha hb hi hk
    · exact global_fisher hΩ hd hT hD ha hi hn h
  intro u hw
  obtain ⟨A, hA, hdiff⟩ := diffusion_exists hD
  have he : FisherPath A T a u₀ u := carries_fisher hΩ hd hT hD.memLp_top hA ha hi hw
  have hle : ∀ r ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω), u r x ≤ 2 * U := by
    rcases hcase with h | h | h
    · have hh := h.trans (min_le_right s t)
      have he' := he.affine hΩ hd hT hdiff hA hB hb (m := m) hu (by
        filter_upwards [hb, Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T)))] with p hp hr
        exact (hbar _ ⟨hr.1.le, hr.2.le.trans hh⟩).2 _ hp)
      exact fun r hr => (he' r hr).mono fun _ hx => hx.trans (hbar _ ⟨hr.1, hr.2.trans hh⟩).1
    · have he' := he.affine hΩ hd hT hdiff hA hB hb (m := 0) hu (by
        filter_upwards [h] with p hp
        change 0 ≤ a p.1 p.2 at hp
        simp only [mul_zero, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp (zero_le_one.trans hU))
          (sub_nonpos.mpr hU))
      exact fun r hr => (he' r hr).mono fun _ hx => by linarith [mul_zero r]
    · have he' := he.affine hΩ hd hT hdiff hA hB hb (m := 0) h
        (Eventually.of_forall fun _ => by simp)
      exact fun r hr => (he' r hr).mono fun _ hx => by linarith [mul_zero r]
  refine (fisher_nonneg hΩ hd hT hD ha hi hn hw).and ?_
  exact ae_cylinder (p := fun z => z ≤ 2 * U) measurableSet_Iic (fisher_mem hw).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => hle _ (Ioo_subset_Icc_self hr))

/-! ### Treatment data -/

/-- Fixed treatment data for which every admissible dose has a weak solution and every
such state lies in `[0,U]` almost everywhere on the cylinder. -/
public structure Treatment (Ω : Set (E d)) (D : E d → ℝ) (d₀ ρ : ℝ) (u₀ : E d → ℝ)
    (T M Γ U : ℝ) : Prop where
  /-- The spatial domain is smooth and bounded. -/
  domain : IsSmoothBoundedDomain Ω
  /-- At most three space dimensions. -/
  dim : d ≤ 3
  /-- The time horizon is positive. -/
  time : 0 < T
  /-- Uniformly positive, essentially bounded diffusivity. -/
  diffusion : IsAdmissibleDiffusivity Ω D d₀
  /-- Positive untreated growth rate. -/
  rate : 0 < ρ
  /-- Positive dose cap. -/
  cap : 0 < M
  /-- Nonnegative upper bound for the state. -/
  bound : 0 ≤ U
  /-- Square-integrable initial condition. -/
  initial : MemLp u₀ 2 (volume.restrict Ω)
  /-- Existence of a state for every admissible dose. -/
  solve : ∀ R, IsAdmissibleDose Ω T M Γ R →
    ∃ u, IsFisherKPPWeakSolution Ω D (fun t r => ρ - R t r) u₀ T u
  /-- Every state for an admissible dose is in the stated interval almost everywhere. -/
  bounded : ∀ R u, IsAdmissibleDose Ω T M Γ R →
    IsFisherKPPWeakSolution Ω D (fun t r => ρ - R t r) u₀ T u →
    ∀ᵐ p ∂cylinder Ω T, 0 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ U

/-- The admissible dose conditions expressed in terms of the cylinder product measure. -/
public theorem dose_iff : IsAdmissibleDose Ω T M Γ R ↔
    MemLp (uncurry R) ⊤ (cylinder Ω T) ∧
      (∀ᵐ p ∂cylinder Ω T, 0 ≤ R p.1 p.2 ∧ R p.1 p.2 ≤ M) ∧
      (∫ p, R p.1 p.2 ∂cylinder Ω T) = Γ := by
  rw [cylinder_eq]; rfl

/-- For positive untreated growth and an admissible dose on a smooth bounded domain,
the growth rate lies in `L^∞` on the cylinder and its magnitude is at most `ρ + M`
almost everywhere, by `growthRate_bounds`. -/
public theorem dose_rate (hΩ : IsSmoothBoundedDomain Ω) (hρ : 0 < ρ)
    (hR : IsAdmissibleDose Ω T M Γ R) :
    MemLp (uncurry (fun t r => ρ - R t r)) ⊤ (cylinder Ω T) ∧
      ∀ᵐ p ∂cylinder Ω T, |ρ - R p.1 p.2| ≤ ρ + M := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  refine ⟨(memLp_const ρ).sub (dose_iff.mp hR).1, ?_⟩
  rw [cylinder_eq]
  exact (growthRate_bounds hρ.le hR).1

/-- On a smooth bounded domain of dimension at most three, assume admissible diffusion,
positive untreated growth and dose cap, and essentially bounded, almost everywhere
nonnegative initial data. For every budget and positive horizon, `Treatment` holds if
the horizon is sufficiently short, the dose cap does not exceed the untreated rate, or
the initial entropy is finite. The short horizon and state bound are uniform in the budget. -/
public theorem treatment_exists (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3)
    (hD : IsAdmissibleDiffusivity Ω D d₀) (hρ : 0 < ρ) (hM : 0 < M)
    (hi : MemLp u₀ ⊤ (volume.restrict Ω)) (hn : 0 ≤ᵐ[volume.restrict Ω] u₀) :
    ∃ δ > 0, ∃ U, ∀ T Γ : ℝ, 0 < T →
      (T ≤ δ ∨ M ≤ ρ ∨ LogEntropyFinite Ω u₀) → Treatment Ω D d₀ ρ u₀ T M Γ U := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have h0 : MemLp u₀ 2 (volume.restrict Ω) := hi.mono_exponent le_top
  let K := lpNorm u₀ 2 (volume.restrict Ω)
  let V := max 1 (lpNorm u₀ ⊤ (volume.restrict Ω))
  have hv : 1 ≤ V := le_max_left _ _
  have hupper : ∀ᵐ r ∂(volume.restrict Ω), u₀ r ≤ V := by
    filter_upwards [ae_le_lpNorm_exponent_top hi] with r hr
    exact (le_abs_self _).trans (hr.trans (le_max_right _ _))
  obtain ⟨δ, hδ, H⟩ := bounded_regimes hΩ hd hD.pos K (show 0 ≤ ρ + M by positivity) hv
  refine ⟨δ, hδ, 2 * V, fun T Γ hT hs => ?_⟩
  have hh (R) (hr : IsAdmissibleDose Ω T M Γ R) := by
    obtain ⟨hm, hb⟩ := dose_rate hΩ hρ hr
    have hcase : T ≤ δ ∨ 0 ≤ᵐ[cylinder Ω T] uncurry (fun t r => ρ - R t r) ∨
        ∀ᵐ r ∂(volume.restrict Ω), u₀ r ≤ 1 := by
      rcases hs with h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inl ?_)
        rw [cylinder_eq]
        exact (growthRate_bounds hρ.le hr).2 h
      · exact Or.inr (Or.inr (h.2.1.mono fun _ h' => h'.2.le))
    exact H T hT _ _ _ hD hm hb h0 hn (ofReal_lpNorm h0).ge hupper hcase
  exact ⟨hΩ, hd, hT, hD, hρ, hM, mul_nonneg zero_le_two (zero_le_one.trans hv), h0,
    fun R hR => (hh R hR).1, fun R u hR => (hh R hR).2 u⟩

/-- States for admissible doses in a treatment problem are essentially bounded on
the open cylinder. -/
public theorem Treatment.mem (h : Treatment Ω D d₀ ρ u₀ T M Γ U)
    (hR : IsAdmissibleDose Ω T M Γ R)
    (hu : IsFisherKPPWeakSolution Ω D (fun t r => ρ - R t r) u₀ T u) :
    MemLp (uncurry u) ⊤ (cylinder Ω T) := by
  refine memLp_top_of_bound (fisher_mem hu).aestronglyMeasurable U ?_
  filter_upwards [h.bounded _ _ hR hu] with p hp
  exact (abs_of_nonneg hp.1).le.trans hp.2

/-! ### An exact formula for differences of costs -/

/-- The divided difference of the Fisher–KPP reaction at the two values `u` and `v`,
using dose `S`. This also specifies its value on the diagonal. -/
@[expose] public def secantRate (ρ : ℝ) (S u v : ℝ → E d → ℝ) (t : ℝ) (r : E d) :=
  (ρ - S t r) * (1 - u t r - v t r)

variable {S v Φ : ℝ → E d → ℝ} {A : V Ω →L[ℝ] V Ω} {K : ℝ}

/-- In a `Treatment` with common state bound `0 ≤ u,v ≤ U` almost everywhere, the
secant rate for the second of two admissible doses and their states belongs to `L^∞`
and has magnitude at most `(ρ + M) (1 + U + U)` almost everywhere on the cylinder. -/
public theorem Treatment.secant (h : Treatment Ω D d₀ ρ u₀ T M Γ U)
    (hR : IsAdmissibleDose Ω T M Γ R) (hS : IsAdmissibleDose Ω T M Γ S)
    (hu : IsFisherKPPWeakSolution Ω D (fun t r => ρ - R t r) u₀ T u)
    (hv : IsFisherKPPWeakSolution Ω D (fun t r => ρ - S t r) u₀ T v) :
    MemLp (uncurry (secantRate ρ S u v)) ⊤ (cylinder Ω T) ∧
      ∀ᵐ p ∂cylinder Ω T, |secantRate ρ S u v p.1 p.2| ≤ (ρ + M) * (1 + U + U) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr h.domain.isBounded.measure_lt_top.ne
  obtain ⟨hm, hb⟩ := dose_rate h.domain h.rate hS
  refine ⟨hm.mul (r := ⊤) (((memLp_const (1 : ℝ)).sub (h.mem hR hu)).sub (h.mem hS hv)), ?_⟩
  filter_upwards [hb, h.bounded _ _ hR hu, h.bounded _ _ hS hv] with p hp h1 h2
  rw [secantRate, abs_mul]
  exact mul_le_mul hp (abs_le.mpr ⟨by linarith [h1.2, h2.2],
    by linarith [h1.1, h2.1, h.bound]⟩) (abs_nonneg _) (by linarith [h.rate, h.cap])

/-- In a `Treatment` with diffusion form `A`, the difference `v - u` of the states
for admissible doses `S` and `R` starts at zero and carries the source
`secantRate ρ S u v * (v - u) + (S - R) * u * (u - 1)`. -/
public theorem Treatment.difference (h : Treatment Ω D d₀ ρ u₀ T M Γ U)
    (hA : HasForm Ω D A) (hR : IsAdmissibleDose Ω T M Γ R) (hS : IsAdmissibleDose Ω T M Γ S)
    (hu : IsFisherKPPWeakSolution Ω D (fun t r => ρ - R t r) u₀ T u)
    (hv : IsFisherKPPWeakSolution Ω D (fun t r => ρ - S t r) u₀ T v) :
    Carries A T 0 (v - u) (fun t r => secantRate ρ S u v t r * (v t r - u t r) +
      (S t r - R t r) * u t r * (u t r - 1)) := by
  have he := carries_fisher h.domain h.dim h.time h.diffusion.memLp_top hA
    (dose_rate h.domain h.rate hR).1 h.initial hu
  have he' := carries_fisher h.domain h.dim h.time h.diffusion.memLp_top hA
    (dose_rate h.domain h.rate hS).1 h.initial hv
  have hh := he'.sub he
  rw [sub_self] at hh
  convert! hh using 1
  funext t r
  simp only [Pi.sub_apply, secantRate]
  ring

private lemma source_cost (hΩ : IsSmoothBoundedDomain Ω) (hD : Diffusion (coord Ω none) A K)
    (hT : 0 < T) {q : ℝ → E d → ℝ}
    (h : Carries A T 0 (v - u) q)
    (hΦ : Carries A T 0 (fun t => Φ (T - t)) (fun t r => a (T - t) r * Φ (T - t) r + 1))
    (hu : MemLp (uncurry u) ⊤ (cylinder Ω T)) (hv : MemLp (uncurry v) ⊤ (cylinder Ω T))
    (hq : MemLp (uncurry q) ⊤ (cylinder Ω T)) (ha : MemLp (uncurry a) ⊤ (cylinder Ω T))
    (hp : MemLp (uncurry Φ) ⊤ (cylinder Ω T)) :
    tumourBurden Ω T v - tumourBurden Ω T u = ∫ p, Φ p.1 p.2 *
      (q p.1 p.2 - a p.1 p.2 * (v p.1 p.2 - u p.1 p.2)) ∂cylinder Ω T := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let b := fun t r => a t r * Φ t r + 1
  have hb : MemLp (uncurry b) ⊤ (cylinder Ω T) :=
    (ha.mul (r := ⊤) hp).add (memLp_const (1 : ℝ))
  have h1 : Integrable (fun p => q p.1 p.2 * Φ p.1 p.2) (cylinder Ω T) :=
    (hq.mul (r := ⊤) hp).integrable le_top
  have h2 : Integrable (fun p => b p.1 p.2 * (v - u) p.1 p.2) (cylinder Ω T) :=
    (hb.mul (r := ⊤) (hv.sub hu)).integrable le_top
  have he := Carries.pair (R := b) hT hD h hΦ EventuallyEq.rfl h1 h2
  have h3 : Integrable (fun p => v p.1 p.2) (cylinder Ω T) := hv.integrable le_top
  have h4 : Integrable (fun p => u p.1 p.2) (cylinder Ω T) := hu.integrable le_top
  rw [tumourBurden, tumourBurden, ← cylinder_eq, ← integral_sub h3 h4]
  refine Eq.trans (sub_add_cancel
    (∫ p, v p.1 p.2 - u p.1 p.2 ∂cylinder Ω T)
    (∫ p, b p.1 p.2 * (v - u) p.1 p.2 ∂cylinder Ω T)).symm ?_
  conv_lhs => rhs; rw [← he]
  have h5 : Integrable (fun p => v p.1 p.2 - u p.1 p.2) (cylinder Ω T) := h3.sub h4
  rw [← integral_sub h5 h2]
  refine (integral_add (h5.sub h2) h1).symm.trans (integral_congr_ae ?_)
  filter_upwards with p
  simp only [Pi.sub_apply, b]
  ring

/-- In a `Treatment`, the change in cumulative burden between two admissible states
equals the integral of a dose variation term and a secant error against any backward
solution with essentially bounded coefficient `a`. The secant coefficient cancels the error. -/
public theorem Treatment.cost (h : Treatment Ω D d₀ ρ u₀ T M Γ U)
    (hR : IsAdmissibleDose Ω T M Γ R) (hS : IsAdmissibleDose Ω T M Γ S)
    (hu : IsFisherKPPWeakSolution Ω D (fun t r => ρ - R t r) u₀ T u)
    (hv : IsFisherKPPWeakSolution Ω D (fun t r => ρ - S t r) u₀ T v)
    (ha : MemLp (uncurry a) ⊤ (cylinder Ω T)) (hΦ : Backward Ω D T a Φ) :
    tumourBurden Ω T v - tumourBurden Ω T u =
      ∫ p, (S p.1 p.2 - R p.1 p.2) * switchingFunction Φ u p.1 p.2 +
        Φ p.1 p.2 * (secantRate ρ S u v p.1 p.2 - a p.1 p.2) *
          (v p.1 p.2 - u p.1 p.2) ∂cylinder Ω T := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr h.domain.isBounded.measure_lt_top.ne
  obtain ⟨A, hA, hdiff⟩ := diffusion_exists h.diffusion
  have he := h.difference hA hR hS hu hv
  have hb : ∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ lpNorm (uncurry a) ⊤ (cylinder Ω T) :=
    ae_le_lpNorm_exponent_top ha
  obtain ⟨hc, hm, hbound⟩ := hΦ.bounds h.domain h.dim h.time h.diffusion.memLp_top hA hdiff ha
    lpNorm_nonneg hb
  have hp : MemLp (uncurry Φ) ⊤ (cylinder Ω T) := memLp_top_of_bound hm.aestronglyMeasurable _
    (hbound.mono fun _ ht => ht.2)
  have hmu := h.mem hR hu
  have hmv := h.mem hS hv
  have hdose := (dose_iff.mp hS).1.sub (dose_iff.mp hR).1
  have hq : MemLp (fun p => secantRate ρ S u v p.1 p.2 * (v p.1 p.2 - u p.1 p.2) +
      (S p.1 p.2 - R p.1 p.2) * u p.1 p.2 * (u p.1 p.2 - 1)) ⊤ (cylinder Ω T) :=
    ((h.secant hR hS hu hv).1.mul (r := ⊤) (hmv.sub hmu)).add
      ((hdose.mul (r := ⊤) hmu).mul (r := ⊤) (hmu.sub (memLp_const (1 : ℝ))))
  refine (source_cost h.domain hdiff h.time he hc hmu hmv hq ha hp).trans (integral_congr_ae ?_)
  filter_upwards with p
  unfold switchingFunction
  ring

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

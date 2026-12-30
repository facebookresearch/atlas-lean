/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Compactness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Good families of paths

All bounds in a family are uniform over the paths and their admissible starting states.
This is needed when the initial density of the species at risk approaches zero.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal

/-- Total population, including zero at the origin. -/
@[expose] public def total (x : State) : ℝ := ∑ i, (x i : ℝ)

/-- Positivity of total population on every nonempty exact face. -/
public theorem total_pos {S : Finset (Fin 3)} [Nonempty S] {x : State}
    (hx : x ∈ Face.states S) : 0 < total x := by
  obtain ⟨i⟩ := (inferInstance : Nonempty S)
  have hi : 0 < (x i : ℝ) := NNReal.coe_pos.mpr ((hx i).mpr i.property)
  exact hi.trans_le (Finset.single_le_sum (f := fun j => (x j : ℝ))
    (fun j _ => (x j).coe_nonneg) (Finset.mem_univ i.val))

/-- A family of paths on a face with bounded starting weight, uniformly sublinear
fluctuations for the power and logarithmic tests, and invariance of all sequential occupation
limits, including along sequences of different paths. -/
public structure Good {d : KolmogorovData} (l : Lyapunov d) (P : Kernel State Trajectory)
    (S : Finset (Fin 3)) (G : Set Trajectory) : Prop where
  face : ∀ ω ∈ G, ∀ t, ω t ∈ Face.states S
  start : ∃ W : ℝ, 0 ≤ W ∧ ∀ ω ∈ G, weight l.c l.a (ω 0) ≤ W
  power_error : Sublinear G (fun ω t => fluctuation d (power l.c l.a) t ω)
  coord_error : ∀ i ∈ S, Sublinear G (fun ω t => fluctuation d (fun z => log (z i)) t ω)
  total_error : Sublinear G (fun ω t => fluctuation d (log ∘ mass 0 1) t ω)
  invariant : ∀ (ω : ℕ → Trajectory) (t : ℕ → ℝ≥0) (ν : ProbabilityMeasure State),
    (∀ n, ω n ∈ G) → Tendsto t atTop atTop →
    Tendsto (fun n => occupationMeasure (ω n) (t n)) atTop (𝓝 ν) → IsInvariant P ν

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)}
  {G : Set Trajectory} {l : Lyapunov d} {A : Set State}

/-- Uniform bound on the weight and cumulative weighted growth up to time `t`, and on the
occupation moment for `t ≥ 1`, from bounded starting weight and sublinear power fluctuations
under the standing assumptions. -/
public theorem avg_bound (hd : StandingAssumptions d)
    (hx : ∃ W : ℝ, 0 ≤ W ∧ ∀ ω ∈ G, weight l.c l.a (ω 0) ≤ W)
    (he : Sublinear G (fun ω t => fluctuation d (power l.c l.a) t ω)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ω ∈ G, ∀ t : ℝ≥0,
      weight l.c l.a (ω t) ≤ B * (1 + t) ∧
      (∫ r in (0 : ℝ)..(t : ℝ), l.cost (ω r.toNNReal)) ≤ B * (1 + t) ∧
      (1 ≤ t → occupationMeasure ω t ∈ l.family (2 * B)) := by
  obtain ⟨W, hw, hw'⟩ := hx
  obtain ⟨C, hc, hc'⟩ := he 1 one_pos
  let K := W + C + l.C + 1
  let B := max K (K / l.b)
  have h₀ := l.hC
  have hK : 1 ≤ K := by unfold K; linarith
  have hB : 1 ≤ B := hK.trans (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro ω hω t
  let I := ∫ r in (0 : ℝ)..(t : ℝ), l.cost (ω r.toNNReal)
  have hi : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall t.coe_nonneg
    (fun _ => zero_le_one.trans (l.cost_one _))
  have he : weight l.c l.a (ω t) + l.b * I ≤ K * (1 + t) := by
    refine (l.path_bound hd ω t).trans ?_
    have h := (le_abs_self _).trans (hc' _ hω t)
    unfold K
    nlinarith [hw' _ hω, t.coe_nonneg]
  have h₁ : weight l.c l.a (ω t) ≤ B * (1 + t) :=
    (le_add_of_nonneg_right (mul_nonneg l.hb.le hi)).trans (he.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have h₂ : I ≤ B * (1 + t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right K (K / l.b)) (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ l.hb, mul_comm]
    exact (le_add_of_nonneg_left (zero_le_one.trans (weight_one l.hc l.ha _))).trans he
  refine ⟨h₁, h₂, ?_⟩
  intro ht
  have hp : 0 < t := one_pos.trans_le ht
  refine ⟨occupation_integrable ω hp (l.continuous_cost hd), ?_⟩
  rw [occupation_integral ω hp (l.continuous_cost hd).measurable,
    div_le_iff₀ (NNReal.coe_pos.mpr hp)]
  exact h₂.trans (by nlinarith [show (1 : ℝ) ≤ t by exact_mod_cast ht])

private theorem typical_limits (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (l : Lyapunov d) (A : Set State) :
    Typical P A (fun G => ∀ (ω : ℕ → Trajectory) (t : ℕ → ℝ≥0) (ν : ProbabilityMeasure State),
      (∀ n, ω n ∈ G) → Tendsto t atTop atTop →
      (∃ B : ℝ, ∀ᶠ n in atTop, occupationMeasure (ω n) (t n) ∈ l.family B) →
      Tendsto (fun n => occupationMeasure (ω n) (t n)) atTop (𝓝 ν) → IsInvariant P ν) := by
  have h := Typical.all fun n : ℕ => typical_invariance hp
    (l.compact_family hd (show 0 ≤ (n : ℝ) by positivity)) A
  refine h.mono fun G hG ω t ν hω ht he hv => ?_
  obtain ⟨B, hb⟩ := he
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hν : ν ∈ l.family n := by
    apply (l.compact_family hd (by positivity : 0 ≤ (n : ℝ))).isClosed.mem_of_tendsto hv
    filter_upwards [hb] with k hk using ⟨hk.1, hk.2.trans hn.le⟩
  exact hG n ω t ν hω ht hν hv

/-- For a diffusion under the standing assumptions and a power Lyapunov test, good families
of paths cover all but arbitrarily small probability uniformly for starts of bounded weight
on any fixed nonempty face. -/
public theorem typical_good [Nonempty S] (hd : StandingAssumptions d)
    (hp : IsKolmogorovDiffusion d P) (l : Lyapunov d) (hs : A ⊆ Face.states S)
    {W : ℝ} (hw : 0 ≤ W) (hx : ∀ x ∈ A, weight l.c l.a x ≤ W) :
    Typical P A (Good l P S) := by
  have hf : Typical P A (fun G => ∀ ω ∈ G,
      (∀ t, ω t ∈ Face.states S) ∧ weight l.c l.a (ω 0) ≤ W) := by
    intro ε _
    let G := {ω : Trajectory | (∀ t, ω t ∈ Face.states S) ∧ weight l.c l.a (ω 0) ≤ W}
    refine ⟨G, ?_, fun _ h ω hω => h hω⟩
    intro x h
    have hg : G ∈ ae (P x) := by
      filter_upwards [hp.initial x, Face.paths hp (hs h)] with ω hω he
      exact ⟨he, hω.symm ▸ hx x h⟩
    exact (mem_ae_iff.mp hg).trans_le bot_le
  have hpw : Typical P A (fun G => Sublinear G (fun ω t => fluctuation d (power l.c l.a) t ω)) := by
    have hu := isOpen_lt (continuous_const (y := (0 : ℝ))) (mass_smooth 1 l.c).continuous
    refine l.typical hd hp hs hw hx hu ?_ (power_smooth l.c l.a) l.hC (fun z _ => l.variance z)
    rintro _ ⟨x, _, rfl⟩
    exact one_pos.trans_le (mass_one l.hc x)
  obtain ⟨C, hc, hn, _, hdiag⟩ := noise_bound d
  have hC := zero_le_one.trans hc
  have hG (z : State) : C * growthControl d z ≤ C * l.cost z :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (zero_le_one.trans (growth_one _ _))
      (weight_one l.hc l.ha _)) hC
  have hi : Typical P A (fun G => ∀ i : S,
      Sublinear G (fun ω t => fluctuation d (fun z => log (z i)) t ω)) := by
    apply Typical.all
    intro i
    let U := {z : Ambient | 0 < z i}
    have hu : IsOpen U := isOpen_lt continuous_const (continuous_apply i.val)
    have hf : ContDiffOn ℝ 2 (fun z => log (z i)) U :=
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i.val).contDiffOn.log
        (fun z h => (show 0 < z i from h).ne')
    refine l.typical hd hp hs hw hx hu ?_ hf hC ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (Face.mem_region hz) i
    · intro z hz
      rw [(coordinate_test d i ((hz i).mpr i.property)).2]
      exact (le_abs_self _).trans ((hdiag _ _).trans (hG _))
  have ht : Typical P A (fun G => Sublinear G (fun ω t =>
      fluctuation d (log ∘ mass 0 1) t ω)) := by
    have h₀ (z) (hz : z ∈ Face.states S) : 0 < mass 0 1 (coordinates z) := by
      simpa [mass, total, coordinates] using total_pos hz
    have hu := isOpen_lt (continuous_const (y := (0 : ℝ))) (mass_smooth 0 1).continuous
    refine l.typical hd hp hs hw hx hu ?_ ((mass_smooth 0 1).contDiffOn.log
      (fun z hz => (show 0 < mass 0 1 z from hz).ne')) hC ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact h₀ z hz
    · intro z hz
      rw [(log_test d (h₀ z hz)).2]
      exact (le_abs_self _).trans ((hn z 0 le_rfl 1 (fun _ => zero_le_one) (h₀ z hz)).trans
        ((mul_le_mul_of_nonneg_left (noise_sum_le _ _) hC).trans (hG z)))
  refine (hf.and (hpw.and (hi.and (ht.and (typical_limits hd hp l A))))).mono ?_
  rintro G ⟨hf', he, hi', ht', hv⟩
  have hW : ∀ ω ∈ G, weight l.c l.a (ω 0) ≤ W := fun ω h => (hf' ω h).2
  refine ⟨fun ω h => (hf' ω h).1, ⟨W, hw, hW⟩, he, fun i h => hi' ⟨i, h⟩, ht', ?_⟩
  obtain ⟨B, _, hb⟩ := avg_bound (l := l) hd ⟨W, hw, hW⟩ he
  intro ω t ν hω htime hν
  exact hv ω t ν hω htime ⟨2 * B, (htime.eventually (eventually_ge_atTop 1)).mono
    fun n hn => (hb _ (hω n) _).2.2 hn⟩ hν

/-- Under the standing assumptions every sequence of paths in a good family and times
tending to infinity has a subsequence along which the occupation laws converge to an
invariant probability with integrable weighted growth. -/
public theorem Good.extract (h : Good l P S G) (hd : StandingAssumptions d)
    {ω : ℕ → Trajectory} {t : ℕ → ℝ≥0} (hw : ∀ n, ω n ∈ G) (ht : Tendsto t atTop atTop) :
    ∃ ν : ProbabilityMeasure State, IsInvariant P ν ∧ Integrable l.cost (ν : Measure State) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n => occupationMeasure (ω (k n)) (t (k n))) atTop (𝓝 ν) := by
  obtain ⟨B, hB, hb⟩ := avg_bound hd h.start h.power_error
  have he : ∀ᶠ n in atTop, occupationMeasure (ω n) (t n) ∈ l.family (2 * B) :=
    (ht.eventually (eventually_ge_atTop 1)).mono fun n hn => (hb _ (hw n) _).2.2 hn
  obtain ⟨ν, hν, k, hk, ht'⟩ := (l.compact_family hd (show 0 ≤ 2 * B by linarith)).tendsto_subseq'
    he.frequently
  exact ⟨ν, h.invariant (ω ∘ k) (t ∘ k) ν (fun n => hw _) (ht.comp hk.tendsto_atTop) ht',
    hν.1, k, hk, ht'⟩

end WantedExt.Biology.StochasticRockPaperScissorsWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Bases
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cover

/-!
# Maximizing continuous functions bounded above from evaluations on separable spaces

A strategy evaluates an unknown `f : X → ℝ` on a pseudometric space `X`, one point at a time,
each point chosen from the values seen so far, possibly at random, and after each evaluation
recommends a point. `separableSpace_tfae_maximization` shows that, for a nonempty `X`, separability
is equivalent to the existence of a fixed sequence, of a deterministic adaptive strategy, or of a
randomized one that finds `sup f` in the senses stated there. The weakest of these asks only that,
for every `1`-Lipschitz `f` with values in `[0, 1]` and every `ε > 0`, the probability that the
recommendation is not `ε`-optimal be less than `1` after some number of evaluations.

## Implementation notes

A strategy observes the list of values seen so far, so its queries and recommendations are maps
`List ℝ → X`; `observations q f t` is the list of the first `t` values. For a randomized strategy
these maps also depend on an outcome `ω` of a probability space, with no measurability in `ω`;
the probability of an event is its outer probability.

A space that is not separable contains an uncountable `δ`-separated set, whose balls of radius
`R = min (δ / 2) 1` are disjoint. On the tent function of height `R` at a point `a` of this set, a
run that never enters the ball around `a` sees only zeros and fails. So for each `a` there are a
number of steps and a measurable set of positive probability on which the run on the zero function
enters that ball; uncountably many `a` share both bounds, while each outcome enters at most
`n + 1` balls in `n` steps.

## References

* [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and continuous-armed
  bandits*, Theoretical Computer Science 412 (2011), arXiv:0802.2655v6, Theorem 4 (p. 22), Section
  6.4 (pp. 25–30) and Section 6.4.2 (pp. 28–30)][pure2011bubeck] (not read; unverified)
-/

@[expose] public section

universe u

namespace MathlibExt.SeparableOptimization

open Set Filter Topology Metric TopologicalSpace MeasureTheory Function
open scoped NNReal ENNReal

variable {X : Type*}

/-- **For a map $q$ from finite lists of reals to a set $X$, a function $f : X \to \mathbb R$ and a
number $t$ of evaluations, the list $v_t$ of values seen by the strategy that evaluates $f$ at
$q(v)$ after seeing the list $v$: $v_0$ is the empty list and $v_{t+1}$ is $v_t$ followed by
$f(q(v_t))$.**

Source: introduced here. -/
def observations (q : List ℝ → X) (f : X → ℝ) : ℕ → List ℝ
  | 0 => []
  | t + 1 => observations q f t ++ [f (q (observations q f t))]

-- The strategy that evaluates a fixed sequence sees the values along that sequence.
private theorem observations_seq (x : ℕ → X) (f : X → ℝ) (t : ℕ) :
    observations (fun v => x v.length) f t = (List.range t).map fun i => f (x i) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [observations, ih, List.range_succ]

-- A strategy whose queries all have value `0` sees only zeros.
private theorem observations_eq_replicate {q : List ℝ → X} {f : X → ℝ} {t : ℕ}
    (h : ∀ s < t, f (q (List.replicate s 0)) = 0) :
    observations q f t = List.replicate t 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [observations, ih fun s hs => h s (by omega), h t (by omega), List.replicate_succ']

-- A space that is not separable contains an uncountable separated set.
private theorem exists_uncountable_isSeparated [PseudoMetricSpace X] (h : ¬ SeparableSpace X) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∃ A : Set X, IsSeparated (δ : ℝ≥0∞) A ∧ ¬ A.Countable := by
  by_contra! hc
  apply h
  obtain ⟨t, -, htc, ht⟩ :=
    EMetric.subset_countable_closure_of_almost_dense_set (univ : Set X) fun ε hε => by
      obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
      obtain ⟨N, hN⟩ := zorn_subset {N : Set X | N ⊆ univ ∧ IsSeparated (δ : ℝ≥0∞) N}
        fun c hc hchain => ⟨⋃₀ c, ⟨subset_univ _, fun x hx y hy hxy => by
          obtain ⟨s, hs, hxs⟩ := hx
          obtain ⟨u, hu, hyu⟩ := hy
          rcases hchain.total hs hu with hsu | hus
          · exact (hc hu).2 (hsu hxs) hyu hxy
          · exact (hc hs).2 hxs (hus hyu) hxy⟩, fun s hs => subset_sUnion_of_mem hs⟩
      have hcov := Metric.isCover_iff_subset_iUnion_closedEBall.1
        (Metric.IsCover.of_maximal_isSeparated (s := univ) (ε := δ) hN)
      exact ⟨N, hc δ (by exact_mod_cast hδ) N hN.1.2, hcov.trans
        (iUnion₂_mono fun y _ => closedEBall_subset_closedEBall hδε.le)⟩
  exact ⟨t, htc, fun x => ht (mem_univ x)⟩

/-- **Continuous functions bounded above on a nonempty pseudometric space can be maximized from
evaluations exactly when the space is separable.** Let
$X$ be a nonempty pseudometric space. A deterministic adaptive strategy consists of maps $q$ and
$\rho$ from finite lists of reals to $X$: on a function $f : X \to \mathbb R$ it observes $v_0$,
the empty list, and $v_{t+1} = v_t$ followed by $f(q(v_t))$, and after $n$ evaluations recommends
$\hat x_n = \rho(v_n)$. A randomized adaptive strategy has such maps $q_\omega$ and $\rho_\omega$
for each outcome $\omega$ of a probability space $(\Omega, P)$, with no measurability condition;
the probability of an event is its outer probability, the infimum of the probabilities of the
measurable sets that contain it. The following are equivalent:

1. $X$ is separable;
2. there is a sequence $(x_i)_{i \ge 0}$ in $X$ such that
   $\max_{i \le n} f(x_i) \to \sup f$ for every lower semicontinuous $f : X \to \mathbb R$ that is
   bounded above;
3. some deterministic adaptive strategy has $f(\hat x_n) \to \sup f$ for every lower semicontinuous
   $f : X \to \mathbb R$ that is bounded above;
4. some randomized adaptive strategy has $P(f(\hat x_n) \le \sup f - \varepsilon) \to 0$ for every
   $\varepsilon > 0$ and every $1$-Lipschitz $f : X \to [0, 1]$;
5. some randomized adaptive strategy has, for every $\varepsilon > 0$ and every $1$-Lipschitz
   $f : X \to [0, 1]$, some $n$ with $P(f(\hat x_n) \le \sup f - \varepsilon) < 1$.

Source: the characterization of separability by the existence of a strategy that finds the supremum,
items 1, 4 and 5, is [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and
continuous-armed bandits*, Theoretical Computer Science 412 (2011), arXiv:0802.2655v6, Theorem 4 (p.
22), proof in Section 6.4 (pp. 25–30), the argument from item 5 to item 1 in Section 6.4.2 (pp.
28–30)][pure2011bubeck] (not read; unverified), there for continuous environments on a metric space.
The statement here is adapted: noise-free evaluations, a pseudometric space, outer probabilities,
$1$-Lipschitz functions with values in $[0, 1]$, and the weak form of item 5. Derived here: these
adaptations and items 2 and 3, with their proofs; the proof from item 5 to item 1 follows Section
6.4.2. -/
theorem separableSpace_tfae_maximization [PseudoMetricSpace X] [Nonempty X] :
    List.TFAE [SeparableSpace X,
      ∃ x : ℕ → X, ∀ f : X → ℝ, LowerSemicontinuous f → BddAbove (range f) →
        Tendsto (fun n => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun i => f (x i)) atTop (𝓝 (⨆ y, f y)),
      ∃ q ρ : List ℝ → X, ∀ f : X → ℝ, LowerSemicontinuous f → BddAbove (range f) →
        Tendsto (fun n => f (ρ (observations q f n))) atTop (𝓝 (⨆ y, f y)),
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (q ρ : Ω → List ℝ → X), ∀ f : X → ℝ, LipschitzWith 1 f → (∀ y, f y ∈ Icc (0 : ℝ) 1) →
          ∀ ε > 0, Tendsto (fun n => P {ω | f (ρ ω (observations (q ω) f n)) ≤ (⨆ y, f y) - ε})
            atTop (𝓝 0),
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (q ρ : Ω → List ℝ → X), ∀ f : X → ℝ, LipschitzWith 1 f → (∀ y, f y ∈ Icc (0 : ℝ) 1) →
          ∀ ε > 0, ∃ n, P {ω | f (ρ ω (observations (q ω) f n)) ≤ (⨆ y, f y) - ε} < 1] := by
  tfae_have 1 → 2 := by
    intro hX
    obtain ⟨x, hx⟩ := exists_dense_seq X
    refine ⟨x, fun f hf hb => tendsto_order.2 ⟨fun a ha => ?_, fun a ha =>
      Eventually.of_forall fun n => (Finset.sup'_le _ _ fun i _ => le_ciSup hb (x i)).trans_lt ha⟩⟩
    obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup ha
    obtain ⟨i, hi⟩ := hx.exists_mem_open (hf.isOpen_preimage a) ⟨y, hy⟩
    exact eventually_atTop.2 ⟨i, fun n hn => lt_of_lt_of_le hi
      (Finset.le_sup' (fun i => f (x i)) (Finset.mem_range.2 (by omega)))⟩
  tfae_have 2 → 3 := by
    rintro ⟨x, hx⟩
    classical
    -- recommend a point of the sequence with the largest value seen
    have hne : ∀ v : List ℝ, v ≠ [] → (Finset.range v.length).Nonempty := fun v hv =>
      Finset.nonempty_range_iff.2 (by simpa using hv)
    let idx : List ℝ → ℕ := fun v => if hv : v = [] then 0 else
      (Finset.exists_max_image (Finset.range v.length) (fun i => v.getD i 0) (hne v hv)).choose
    refine ⟨fun v => x v.length, fun v => x (idx v), fun f hf hb => ?_⟩
    have key (n : ℕ) : f (x (idx (observations (fun v => x v.length) f (n + 1)))) =
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i => f (x i) := by
      set v := observations (fun v => x v.length) f (n + 1)
      have hv : v = (List.range (n + 1)).map fun i => f (x i) := observations_seq x f (n + 1)
      have hget : ∀ i < n + 1, v.getD i 0 = f (x i) := fun i hi => by
        simp [hv, List.getD_eq_getElem?_getD, hi]
      have hlen : v.length = n + 1 := by simp [hv]
      have hv0 : v ≠ [] := by simp [← List.length_pos_iff, hlen]
      have hspec := (Finset.exists_max_image (Finset.range v.length) (fun i => v.getD i 0)
        (hne v hv0)).choose_spec
      have hidx : idx v = (Finset.exists_max_image (Finset.range v.length)
          (fun i => v.getD i 0) (hne v hv0)).choose := by simp [idx, hv0]
      rw [← hidx, hlen, Finset.mem_range] at hspec
      refine le_antisymm (Finset.le_sup' (fun i => f (x i)) (Finset.mem_range.2 hspec.1))
        (Finset.sup'_le _ _ fun j hj => ?_)
      have hj' := Finset.mem_range.1 hj
      have := hspec.2 j hj
      rwa [hget j hj', hget _ hspec.1] at this
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [key] using hx f hf hb
  tfae_have 3 → 4 := by
    rintro ⟨q, ρ, h⟩
    refine ⟨PUnit, ⊤, Measure.dirac PUnit.unit, inferInstance, fun _ => q, fun _ => ρ,
      fun f hf hf01 ε hε => ?_⟩
    have hb : BddAbove (range f) := ⟨1, by rintro _ ⟨y, rfl⟩; exact (hf01 y).2⟩
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [(tendsto_order.1 (h f hf.continuous.lowerSemicontinuous hb)).1 _
      (by linarith : (⨆ y, f y) - ε < ⨆ y, f y)] with n hn
    simp [not_le.2 hn]
  tfae_have 4 → 5 := by
    rintro ⟨Ω, _, P, _, q, ρ, h⟩
    exact ⟨Ω, _, P, inferInstance, q, ρ, fun f hf hf01 ε hε =>
      ((tendsto_order.1 (h f hf hf01 ε hε)).2 1 one_pos).exists⟩
  tfae_have 5 → 1 := by
    rintro ⟨Ω, _, P, _, q, ρ, h⟩
    by_contra hns
    obtain ⟨δ, hδ, A, hA, hAc⟩ := exists_uncountable_isSeparated hns
    set R : ℝ := min ((δ : ℝ) / 2) 1
    have hR0 : 0 < R := lt_min (by positivity) one_pos
    -- a point lies in the ball of radius `R` around at most one point of `A`
    have hdisj : ∀ a ∈ A, ∀ b ∈ A, ∀ y, y ∈ ball a R → y ∈ ball b R → a = b := by
      intro a ha b hb y hya hyb
      by_contra hab
      have h1 : (δ : ℝ) < dist a b := by
        have : (δ : ℝ≥0∞) < edist a b := hA ha hb hab
        rw [edist_nndist, ENNReal.coe_lt_coe] at this
        rw [← coe_nndist]
        exact_mod_cast this
      have h2 := dist_triangle_left a b y
      have h3 : R ≤ δ / 2 := min_le_left _ _
      rw [mem_ball] at hya hyb
      linarith
    -- the points queried and recommended in `n` steps when every value seen is `0`
    set p : Ω → ℕ → ℕ → X := fun ω n t =>
      if t < n then q ω (List.replicate t 0) else ρ ω (List.replicate n 0) with hp
    set H : X → ℕ → Set Ω := fun a n => {ω | ∃ t ∈ Finset.range (n + 1), p ω n t ∈ ball a R}
    -- a run that misses the ball around `a` fails on the tent function at `a`
    have key : ∀ a ∈ A, ∃ n, P (H a n)ᶜ < 1 := by
      intro a _
      set g : X → ℝ := fun y => max 0 (R - dist y a)
      have hg0 : ∀ y ∉ ball a R, g y = 0 := fun y hy =>
        max_eq_left (by rw [mem_ball, not_lt] at hy; linarith)
      have hgR : ∀ y, g y ≤ R :=
        fun y => max_le hR0.le (by linarith [dist_nonneg (x := y) (y := a)])
      have hlip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun y z => by
        simp only [g, NNReal.coe_one, one_mul, Real.dist_eq]
        calc |max 0 (R - dist y a) - max 0 (R - dist z a)|
            = |max (R - dist y a) 0 - max (R - dist z a) 0| := by rw [max_comm 0, max_comm 0]
          _ ≤ |(R - dist y a) - (R - dist z a)| := abs_max_sub_max_le_abs _ _ _
          _ = |dist y a - dist z a| := by rw [abs_sub_comm]; congr 1; ring
          _ ≤ dist y z := abs_dist_sub_le y z a
      have hsup : (⨆ y, g y) = R := le_antisymm (ciSup_le hgR)
        (le_ciSup_of_le ⟨R, by rintro _ ⟨y, rfl⟩; exact hgR y⟩ a (by simp [g]))
      obtain ⟨n, hn⟩ :=
        h g hlip (fun y => ⟨le_max_left _ _, (hgR y).trans (min_le_right _ _)⟩) R hR0
      refine ⟨n, lt_of_le_of_lt (measure_mono fun ω hω => ?_) hn⟩
      simp only [H, mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, Finset.mem_range] at hω
      have hq : ∀ s < n, g (q ω (List.replicate s 0)) = 0 := fun s hs => hg0 _ (by
        simpa [hp, hs] using hω s (by omega))
      have hr : g (ρ ω (List.replicate n 0)) = 0 := hg0 _ (by simpa [hp] using hω n (by omega))
      change g (ρ ω (observations (q ω) g n)) ≤ (⨆ y, g y) - R
      rw [hsup, sub_self, observations_eq_replicate hq, hr]
    choose! N hN using key
    -- inside each `H a (N a)`, a measurable set of positive probability
    set K : X → Set Ω := fun a => (toMeasurable P (H a (N a))ᶜ)ᶜ
    have hKm : ∀ a, MeasurableSet (K a) := fun a => (measurableSet_toMeasurable _ _).compl
    have hKH : ∀ a, K a ⊆ H a (N a) := fun a => compl_subset_comm.1 (subset_toMeasurable _ _)
    have hKpos : ∀ a ∈ A, 0 < P (K a) := fun a ha => by
      rw [prob_compl_eq_one_sub (measurableSet_toMeasurable _ _), measure_toMeasurable]
      exact tsub_pos_of_lt (hN a ha)
    -- uncountably many points share `N a = n` and a lower bound `m⁻¹` on `P (K a)`
    obtain ⟨n, m, hnm⟩ : ∃ n m : ℕ,
        ¬ {a | a ∈ A ∧ N a = n ∧ (m : ℝ≥0∞)⁻¹ < P (K a)}.Countable := by
      by_contra! hall
      refine hAc ((countable_iUnion fun n => countable_iUnion fun m => hall n m).mono
        fun a ha => ?_)
      obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (hKpos a ha).ne'
      exact mem_iUnion.2 ⟨N a, mem_iUnion.2 ⟨m, ha, rfl, hm⟩⟩
    have hinf : {a | a ∈ A ∧ N a = n ∧ (m : ℝ≥0∞)⁻¹ < P (K a)}.Infinite :=
      fun hfin => hnm hfin.countable
    have hm0 : (m : ℝ≥0∞) ≠ 0 := by
      intro h0
      obtain ⟨a, ha⟩ := hinf.nonempty
      have := ha.2.2.trans_le prob_le_one
      rw [h0, ENNReal.inv_zero] at this
      exact not_top_lt this
    obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq ((n + 2) * m)
    -- each outcome lies in at most `n + 1` of the sets `K a`, `a ∈ F`
    have hpt : ∀ ω, ∑ a ∈ F, (K a).indicator 1 ω ≤ (n + 1 : ℝ≥0∞) := by
      intro ω
      classical
      simp only [Set.indicator_apply, Pi.one_apply]
      rw [Finset.sum_boole]
      have hcard : (F.filter fun a => ω ∈ K a).card ≤ n + 1 := by
        calc (F.filter fun a => ω ∈ K a).card
            ≤ ((Finset.range (n + 1)).biUnion fun t => F.filter fun a => p ω n t ∈ ball a R).card :=
              Finset.card_le_card fun a ha => by
                obtain ⟨haF, haK⟩ := Finset.mem_filter.1 ha
                have hN' : N a = n := (hFsub haF).2.1
                obtain ⟨t, ht, hta⟩ := hKH a haK
                rw [hN'] at ht hta
                exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_filter.2 ⟨haF, hta⟩⟩
          _ ≤ ∑ t ∈ Finset.range (n + 1), (F.filter fun a => p ω n t ∈ ball a R).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ t ∈ Finset.range (n + 1), 1 := Finset.sum_le_sum fun t _ =>
              Finset.card_le_one.2 fun a ha b hb => hdisj a (hFsub (Finset.mem_filter.1 ha).1).1
                b (hFsub (Finset.mem_filter.1 hb).1).1 _ (Finset.mem_filter.1 ha).2
                (Finset.mem_filter.1 hb).2
          _ = n + 1 := by simp
      exact_mod_cast hcard
    -- summing over `F` gives `n + 2 ≤ n + 1`
    have h1 : ((n + 2 : ℕ) : ℝ≥0∞) ≤ ∑ a ∈ F, P (K a) := by
      calc ((n + 2 : ℕ) : ℝ≥0∞) = ∑ _a ∈ F, (m : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_const, hFcard, nsmul_eq_mul, Nat.cast_mul, mul_assoc,
              ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top m), mul_one]
        _ ≤ ∑ a ∈ F, P (K a) := Finset.sum_le_sum fun a ha => (hFsub ha).2.2.le
    have h2 : ∑ a ∈ F, P (K a) ≤ (n + 1 : ℝ≥0∞) := by
      calc ∑ a ∈ F, P (K a) = ∑ a ∈ F, ∫⁻ ω, (K a).indicator 1 ω ∂P :=
            Finset.sum_congr rfl fun a _ => (lintegral_indicator_one (hKm a)).symm
        _ = ∫⁻ ω, ∑ a ∈ F, (K a).indicator 1 ω ∂P :=
            (lintegral_finsetSum F fun a _ => measurable_one.indicator (hKm a)).symm
        _ ≤ ∫⁻ _, (n + 1 : ℝ≥0∞) ∂P := lintegral_mono hpt
        _ = n + 1 := by rw [lintegral_const, measure_univ, mul_one]
    have h3 : ((n + 2 : ℕ) : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) :=
      h1.trans (by exact_mod_cast h2)
    have h4 := Nat.cast_le.1 h3
    omega
  tfae_finish

end MathlibExt.SeparableOptimization

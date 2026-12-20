/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxCutConditional
public import MathlibExt.Probability.Combinatorics.FairRandomSubset
public import MathlibExt.Probability.HoeffdingBounded
import Mathlib.Tactic.Linarith

/-!
# Weighted MAX-CUT: the random cut as a random variable

This file reads the finite statements of `MaxCutConditional` under a measure. Let `P` be a finite
measure on `Ω` and `X : V → Ω → Bool` measurable bits at the vertices of a finite simple graph
with real edge weights `w`. By linearity of the integral, the integral of the cut weight of
`fun v => X v ω` is the sum over all edges `e` of `w e` times the `P`-mass of the event that `e`
is cut (`integral_cutWeight`); no independence is assumed. When `P` is a probability measure this
is the expected cut weight, and the masses are probabilities. If the two endpoints of every edge
are independent and every bit is fair, each edge is cut with probability `1 / 2`, so the expected
cut weight is half the total weight `W = ∑ w` (`integral_cutWeight_of_pairwise`), hence at least
`OPT / 2` for nonnegative weights. This is a statement about the mean: a single run can cut
nothing, and bits that are fair but all equal cut nothing at all (`integral_cutWeight_const`).

The fair law on assignments is `MathlibExt.Probability.Combinatorics.RandomSubset.fairLaw V`,
defined for a finite vertex type `V` as the product of independent fair coins; it equals the
uniform law on `V → Bool`. For every partial assignment `p`, the event that the bits fixed by `p`
take their values has positive probability under it, the fair law conditioned on that event is
the uniform law on the completions of `p`, and `condAvg f p` is the conditional expectation of `f`
given the event (`condAvg_eq_integral_cond`, `cutScore_eq_integral_cond`).

Fix `k ≥ 1`, nonnegative edge weights with total `W`, and `t ≥ 0`, and let `k` runs be
independent measurable random assignments, each with expected cut weight `W / 2`. By Hoeffding's
inequality, the probability that every run cuts at most `W / 2 - t` is at most
`exp (-2 k t² / W²)` (`measureReal_forall_cutWeight_le_le`), and the probability that the average
cut weight of the runs is at least `t` away from `W / 2` is at most `2 exp (-2 k t² / W²)`
(`measureReal_abs_avg_cutWeight_sub_ge_le`). The tests show how the lower-tail bound can fail
for `t < 0`, for a negative weight, or for independent runs with the wrong mean.
`measureReal_fairRuns_forall_cutWeight_le_le` proves the first bound for independent runs drawn
from the fair law, which have the required mean.

## Main results

* `integral_cutWeight`: the integral of the cut weight is the sum over the edges of the weight
  times the mass of the event that the edge is cut, for any finite measure.
* `integral_cutWeight_of_pairwise`, `integral_cutWeight_of_iIndepFun`: for independent fair bits
  the expected cut weight is half the total weight.
* `maxCutWeight_le_two_mul_integral`: for nonnegative weights and pairwise independent fair bits,
  `OPT ≤ 2 E[cut weight]`.
* `integral_cutWeight_fairLaw`: the expected cut weight under the fair law is `W / 2`.
* `condAvg_eq_integral_uniformOn`, `fairLaw_real_completions_pos`, `fairLaw_cond_completions`,
  `condAvg_eq_integral_cond`, `cutScore_eq_integral_cond`: the finite conditional averages are
  conditional expectations under the fair law, for every partial assignment.
* `measureReal_forall_cutWeight_le_le`, `measureReal_abs_avg_cutWeight_sub_ge_le`,
  `measureReal_fairRuns_forall_cutWeight_le_le`: tails for independent repetitions.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, Section 5.1 and Theorem 5.3.
  <https://www.designofapproxalgs.com/>
* W. Hoeffding, Probability inequalities for sums of bounded random variables, J. Amer. Statist.
  Assoc. 58 (1963), Theorem 2.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MaxCut

open MeasureTheory ProbabilityTheory Real Finset MathlibExt.Probability.Combinatorics.RandomSubset

variable {V : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Expectation

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)

/-- **Linearity for the random cut weight.** Let `P` be a finite measure on `Ω` and
`X : V → Ω → Bool` measurable bits at the vertices of `G`. The integral over `P` of the cut weight
of `fun v => X v ω` is the sum over all edges `e` of `G` of `w e` times the `P`-mass of the event
that `X` cuts `e`. No independence is assumed. For a probability measure, this says that the
expected cut weight is the sum over the edges of the weight times the probability that the edge is
cut. -/
theorem integral_cutWeight [IsFiniteMeasure P] {X : V → Ω → Bool} (hX : ∀ v, Measurable (X v)) :
    ∫ ω, cutWeight G w (fun v => X v ω) ∂P =
      ∑ e ∈ G.edgeFinset, w e * P.real {ω | cutsEdge (fun v => X v ω) e} := by
  have hmeas : Measurable fun ω v => X v ω := measurable_pi_iff.2 hX
  have hset : ∀ e : Sym2 V, MeasurableSet {ω | cutsEdge (fun v => X v ω) e} := fun e =>
    hmeas (MeasurableSet.of_discrete (s := {x : V → Bool | cutsEdge x e}))
  have hind : ∀ e : Sym2 V, (fun ω => if cutsEdge (fun v => X v ω) e then w e else 0) =
      Set.indicator {ω | cutsEdge (fun v => X v ω) e} fun _ => w e := fun e => by
    funext ω
    simp [Set.indicator_apply]
  simp only [cutWeight]
  rw [integral_finsetSum _ fun e _ => by rw [hind e]; exact (integrable_const _).indicator (hset e)]
  refine sum_congr rfl fun e _ => ?_
  rw [hind e, integral_indicator_const _ (hset e), smul_eq_mul, mul_comm]

variable {G w}

/-- **Expected cut weight of pairwise independent fair bits.** Let `P` be a probability measure
and `X : V → Ω → Bool` measurable bits such that `X a` and `X b` are independent for all distinct
vertices `a` and `b`, and every bit is `true` with probability `1 / 2`. Then the expected cut
weight of `fun v => X v ω` is half the total edge weight of `G`. The edge indicators need not be
independent. -/
theorem integral_cutWeight_of_pairwise [IsProbabilityMeasure P] {X : V → Ω → Bool}
    (hX : ∀ v, Measurable (X v)) (hind : Pairwise fun a b => IndepFun (X a) (X b) P)
    (hfair : ∀ v, P.real {ω | X v ω = true} = 1 / 2) :
    ∫ ω, cutWeight G w (fun v => X v ω) ∂P = totalWeight G w / 2 := by
  rw [integral_cutWeight G w hX, totalWeight, sum_div]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b :=
      G.ne_of_adj ((SimpleGraph.mem_edgeSet G).1 (SimpleGraph.mem_edgeFinset.1 he))
    have hset : {ω | cutsEdge (fun v => X v ω) s(a, b)} = {ω | X a ω ≠ X b ω} := by
      ext ω
      simp
    rw [hset, measureReal_ne_eq_half (hX a) (hX b) (hind hab) (hfair a)]
    ring

/-- **Expected cut weight of independent fair bits.** Let `P` be a probability measure and
`X : V → Ω → Bool` mutually independent measurable bits, each `true` with probability `1 / 2`.
Then the expected cut weight of `fun v => X v ω` is half the total edge weight of `G`. -/
theorem integral_cutWeight_of_iIndepFun [IsProbabilityMeasure P] {X : V → Ω → Bool}
    (hX : ∀ v, Measurable (X v)) (hind : iIndepFun X P)
    (hfair : ∀ v, P.real {ω | X v ω = true} = 1 / 2) :
    ∫ ω, cutWeight G w (fun v => X v ω) ∂P = totalWeight G w / 2 :=
  integral_cutWeight_of_pairwise hX (fun _ _ hab => hind.indepFun hab) hfair

/-- **The random cut is a 1/2-approximation in expectation.** For nonnegative edge weights, a
probability measure `P` and measurable, pairwise independent fair bits `X : V → Ω → Bool`, the
maximum cut weight of `G` is at most twice the expected cut weight of `fun v => X v ω`. -/
theorem maxCutWeight_le_two_mul_integral [DecidableEq V] [IsProbabilityMeasure P]
    {X : V → Ω → Bool} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (hX : ∀ v, Measurable (X v))
    (hind : Pairwise fun a b => IndepFun (X a) (X b) P)
    (hfair : ∀ v, P.real {ω | X v ω = true} = 1 / 2) :
    maxCutWeight G w ≤ 2 * ∫ ω, cutWeight G w (fun v => X v ω) ∂P := by
  rw [integral_cutWeight_of_pairwise hX hind hfair]
  linarith [maxCutWeight_le_totalWeight hw]

/-- **Equal bits cut nothing.** If every vertex receives the same bit `Y ω`, the integral of the
cut weight is `0` for any measure `P`, whatever the law of `Y`. Under a probability law, giving
every vertex the same fair bit produces fair marginals but cuts nothing. On a unit edge the mean
is then `0` rather than half the total weight. -/
theorem integral_cutWeight_const (Y : Ω → Bool) :
    ∫ ω, cutWeight G w (fun _ => Y ω) ∂P = 0 := by
  simp [cutWeight_const]

end Expectation

/-! ### The fair law on assignments -/

section FairLaw

variable [Fintype V]

/-- **Expected cut weight under the fair law.** For a finite vertex type `V`, the expected cut
weight of an assignment drawn from `fairLaw V`, the law of independent fair coins at the vertices,
is half the total edge weight of `G`. -/
theorem integral_cutWeight_fairLaw (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∫ x, cutWeight G w x ∂fairLaw V = totalWeight G w / 2 :=
  integral_cutWeight_of_iIndepFun (X := fun v (x : V → Bool) => x v)
    (fun v => measurable_pi_apply v) iIndepFun_fairLaw fairLaw_real_eval_eq_true

/-- **The fair expectation is the finite average.** For a finite vertex type `V`, the expected cut
weight under `fairLaw V` equals the average of the cut weight over all `2 ^ |V|` assignments. -/
theorem integral_cutWeight_fairLaw_eq_avg [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∫ x, cutWeight G w x ∂fairLaw V = (∑ x, cutWeight G w x) / 2 ^ Fintype.card V := by
  rw [integral_cutWeight_fairLaw, avg_cutWeight]

end FairLaw

/-! ### Conditioning on a partial assignment -/

section Conditioning

variable [Fintype V] [DecidableEq V]

/-- The integral against the uniform law on a finite set is the average over the set. -/
private lemma integral_uniformOn_finset {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (f : α → ℝ) :
    ∫ x, f x ∂uniformOn (s : Set α) = (∑ x ∈ s, f x) / s.card := by
  classical
  have := Fintype.ofFinite α
  rw [integral_fintype Integrable.of_finite]
  have h : ∀ x, (uniformOn (s : Set α)).real {x} = if x ∈ s then (s.card : ℝ)⁻¹ else 0 := by
    intro x
    rw [measureReal_def, ← coe_singleton, uniformOn_apply_finset]
    by_cases hx : x ∈ s <;> simp [hx]
  simp only [h, smul_eq_mul, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  rw [sum_div]
  exact sum_congr rfl fun x _ => by ring

/-- **Conditional averages are uniform means.** For a partial assignment `p` and a real function
`f` on assignments, `condAvg f p`, the average of `f` over the completions of `p`, is the integral
of `f` against the uniform law on the finite set of completions. -/
theorem condAvg_eq_integral_uniformOn (f : (V → Bool) → ℝ) (p : V → Option Bool) :
    condAvg f p = ∫ x, f x ∂uniformOn (completions p : Set (V → Bool)) := by
  rw [integral_uniformOn_finset, condAvg]

/-- **Probability of the completions.** For a partial assignment `p`, the set of completions of
`p` (the event that every bit fixed by `p` takes its value) has probability
`|completions p| / 2 ^ |V|` under the fair law `fairLaw V`. -/
theorem fairLaw_real_completions (p : V → Option Bool) :
    (fairLaw V).real (completions p : Set (V → Bool)) =
      (completions p).card / 2 ^ Fintype.card V := by
  rw [measureReal_def, fairLaw_eq_uniformOn, uniformOn_univ, Measure.count_apply_finset,
    Fintype.card_fun, Fintype.card_bool]
  simp

/-- **The completions have positive probability.** For every partial assignment `p`, the set of
completions of `p` has positive probability under the fair law `fairLaw V`, so conditioning the
fair law on it is meaningful. -/
theorem fairLaw_real_completions_pos (p : V → Option Bool) :
    0 < (fairLaw V).real (completions p : Set (V → Bool)) := by
  rw [fairLaw_real_completions]
  have := card_completions_pos p
  positivity

/-- **Conditioning the fair law on a partial assignment.** For a partial assignment `p`, the fair
law `fairLaw V` conditioned on the set of completions of `p` is the uniform law on that set. -/
theorem fairLaw_cond_completions (p : V → Option Bool) :
    (fairLaw V)[|(completions p : Set (V → Bool))] =
      uniformOn (completions p : Set (V → Bool)) := by
  rw [fairLaw_eq_uniformOn, uniformOn, cond_cond_eq_cond_inter' MeasurableSet.univ
    (Set.toFinite _).measurableSet (Measure.count_apply_lt_top.2 Set.finite_univ).ne,
    Set.univ_inter, uniformOn]

/-- **Conditional averages are conditional expectations.** For every partial assignment `p` and
real function `f` on assignments, `condAvg f p` is the conditional expectation of `f` under the
fair law `fairLaw V`, given the event that every bit fixed by `p` takes its value. -/
theorem condAvg_eq_integral_cond (f : (V → Bool) → ℝ) (p : V → Option Bool) :
    condAvg f p = ∫ x, f x ∂(fairLaw V)[|{x | ∀ v d, p v = some d → x v = d}] := by
  rw [← coe_completions, fairLaw_cond_completions, condAvg_eq_integral_uniformOn]

omit [DecidableEq V] in
/-- **The closed-form score is a conditional expectation under the fair law.** For every partial
assignment `p`, `cutScore G w p` is the conditional expected cut weight of an assignment drawn
from the fair law `fairLaw V` (independent fair coins at the vertices), given the event that every
bit fixed by `p` takes its value. Under another law the conditional expectation can differ: with
nothing fixed, a unit edge scores `1 / 2`, but a law supported on constant assignments gives it
expected cut weight `0`. -/
theorem cutScore_eq_integral_cond (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (p : V → Option Bool) :
    cutScore G w p =
      ∫ x, cutWeight G w x ∂(fairLaw V)[|{x | ∀ v d, p v = some d → x v = d}] := by
  classical
  rw [cutScore_eq_condAvg, condAvg_eq_integral_cond]

end Conditioning

/-! ### Independent repetitions -/

section Repetitions

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℝ}

private lemma cutWeight_mem_Icc (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (x : V → Bool) :
    cutWeight G w x ∈ Set.Icc 0 (totalWeight G w) :=
  ⟨cutWeight_nonneg hw x, cutWeight_le_totalWeight hw x⟩

private lemma iIndepFun_cutWeight {k : ℕ} {runs : Fin k → Ω → V → Bool} (hind : iIndepFun runs P) :
    iIndepFun (fun i ω => cutWeight G w (runs i ω)) P :=
  hind.comp (fun _ => cutWeight G w) fun _ => Measurable.of_discrete

private lemma avg_mean_eq {k : ℕ} (hk : 0 < k) {runs : Fin k → Ω → V → Bool}
    (hmean : ∀ i, ∫ ω, cutWeight G w (runs i ω) ∂P = totalWeight G w / 2) :
    (1 / k : ℝ) * ∑ i, ∫ ω, cutWeight G w (runs i ω) ∂P = totalWeight G w / 2 := by
  simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  field_simp

/-- **Lower tail of the best of `k` independent runs.** Let `P` be a probability measure, `k ≥ 1`,
the edge weights nonnegative with total `W`, and `t ≥ 0`. Let `runs : Fin k → Ω → V → Bool` be
mutually independent measurable random assignments, each with expected cut weight `W / 2`. Then
the probability that every run cuts at most `W / 2 - t` is at most `exp (-2 k t² / W²)`.
Independence alone does not give the mean: independent constant runs cut nothing. -/
theorem measureReal_forall_cutWeight_le_le [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k)
    {runs : Fin k → Ω → V → Bool} (hmeas : ∀ i, Measurable (runs i)) (hind : iIndepFun runs P)
    (hmean : ∀ i, ∫ ω, cutWeight G w (runs i ω) ∂P = totalWeight G w / 2)
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∀ i, cutWeight G w (runs i ω) ≤ totalWeight G w / 2 - t} ≤
      exp (-2 * k * t ^ 2 / totalWeight G w ^ 2) := by
  have hZ : ∀ i, ∀ᵐ ω ∂P, cutWeight G w (runs i ω) ∈ Set.Icc 0 (totalWeight G w) :=
    fun i => Filter.Eventually.of_forall fun ω => cutWeight_mem_Icc hw _
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le
    (iIndepFun_cutWeight hind)
    (fun i => ((Measurable.of_discrete (f := cutWeight G w)).comp (hmeas i)).aemeasurable) hZ ht
  rw [sub_zero, avg_mean_eq hk hmean] at h
  refine le_trans (measureReal_mono fun ω hω => ?_) h
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsum : ∑ i, cutWeight G w (runs i ω) ≤ ∑ _i : Fin k, (totalWeight G w / 2 - t) :=
    sum_le_sum fun i _ => hω i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have : (1 / k : ℝ) * ∑ i, cutWeight G w (runs i ω) ≤ totalWeight G w / 2 - t := by
    rw [one_div, inv_mul_le_iff₀ hk']
    linarith
  linarith

/-- **Two-sided tail of the average of `k` independent runs.** Let `P` be a probability measure,
`k ≥ 1`, the edge weights nonnegative with total `W`, and `t ≥ 0`. Let
`runs : Fin k → Ω → V → Bool` be mutually independent measurable random assignments, each with
expected cut weight `W / 2`. Then `P(|average cut weight of the runs - W / 2| ≥ t)` is at most
`2 exp (-2 k t² / W²)`. -/
theorem measureReal_abs_avg_cutWeight_sub_ge_le [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k)
    {runs : Fin k → Ω → V → Bool} (hmeas : ∀ i, Measurable (runs i)) (hind : iIndepFun runs P)
    (hmean : ∀ i, ∫ ω, cutWeight G w (runs i ω) ∂P = totalWeight G w / 2)
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(1 / k : ℝ) * ∑ i, cutWeight G w (runs i ω) - totalWeight G w / 2|} ≤
      2 * exp (-2 * k * t ^ 2 / totalWeight G w ^ 2) := by
  have hZ : ∀ i, ∀ᵐ ω ∂P, cutWeight G w (runs i ω) ∈ Set.Icc 0 (totalWeight G w) :=
    fun i => Filter.Eventually.of_forall fun ω => cutWeight_mem_Icc hw _
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
    (iIndepFun_cutWeight hind)
    (fun i => ((Measurable.of_discrete (f := cutWeight G w)).comp (hmeas i)).aemeasurable) hZ ht
  rwa [sub_zero, avg_mean_eq hk hmean] at h

/-- **Lower tail for independent fair runs.** Let `k ≥ 1`, the edge weights nonnegative with total
`W`, and `t ≥ 0`. Under the product of `k` copies of the fair law `fairLaw V`, that is, for `k`
independent assignments of independent fair coins, the probability that every run cuts at most
`W / 2 - t` is at most `exp (-2 k t² / W²)`. -/
theorem measureReal_fairRuns_forall_cutWeight_le_le {k : ℕ} (hk : 0 < k)
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin k => fairLaw V).real
        {ω | ∀ i, cutWeight G w (ω i) ≤ totalWeight G w / 2 - t} ≤
      exp (-2 * k * t ^ 2 / totalWeight G w ^ 2) := by
  have hind : iIndepFun (fun (i : Fin k) (ω : Fin k → V → Bool) => ω i)
      (Measure.pi fun _ : Fin k => fairLaw V) :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  have hmean : ∀ i, ∫ ω, cutWeight G w ((fun (j : Fin k) (ω : Fin k → V → Bool) => ω j) i ω)
      ∂(Measure.pi fun _ : Fin k => fairLaw V) = totalWeight G w / 2 := by
    intro i
    have hmap := (measurePreserving_eval (fun _ : Fin k => fairLaw V) i).map_eq
    have h := integral_map (μ := Measure.pi fun _ : Fin k => fairLaw V)
      (measurable_pi_apply i).aemeasurable
      (Measurable.of_discrete (f := cutWeight G w)).aestronglyMeasurable
    rw [hmap, integral_cutWeight_fairLaw] at h
    exact h.symm
  exact measureReal_forall_cutWeight_le_le hk (fun i => measurable_pi_apply i) hind hmean hw ht

end Repetitions

end Cslib.Algorithms.Lean.MaxCut

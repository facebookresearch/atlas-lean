/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Process.Adapted

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Asynchronous stochastic-approximation iterations

The model of Tsitsiklis (1994), Section 2: a vector `x t ∈ ℝ^ι` is updated componentwise,
`x i (t + 1) = x i t + α i t * (F i (x^i t) - x i t + w i t)`, where `x^i t` is the possibly
outdated vector `(x j (τ i j t))_j` with `τ i j t ≤ t`. The unified form takes `α i t = 0` off
the update times of component `i`, so no update sets appear.

`IsAsyncIteration.stronglyAdapted` derives adaptation of the iterates from Assumption 2(a)-(c)
and a Borel measurable iteration map `F`; measurability of `F` is what makes the measurability
that the source calls easily seen hold.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), 185-202.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace Cslib.MachineLearning.StochasticApproximation.AsyncIteration

variable {Ω ι : Type*}

/-- The real supremum `⨆ i, |x i| / v i`, which for finitely many coordinates and positive
weights is the **weighted maximum norm** `‖x‖_v = max_i |x i| / v i` (Tsitsiklis 1994, eq. (6));
`0` for an empty index type. For arbitrary real weights or infinitely many coordinates this is
only the supremum expression, not in general a norm or an attained maximum. -/
noncomputable def weightedMaxNorm (v x : ι → ℝ) : ℝ := ⨆ i, |x i| / v i

/-- **Possibly outdated state** `x^i(t) = (x_j(τ^i_j(t)))_j` read by component `i` at time `t`
(Tsitsiklis 1994, eq. (3)). -/
def delayedState (x : ℕ → Ω → ι → ℝ) (τ : ι → ι → ℕ → Ω → ℕ) (i : ι) (t : ℕ) (ω : Ω) :
    ι → ℝ :=
  fun j => x (τ i j t ω) ω j

/-- **Asynchronous update rule** (Tsitsiklis 1994, eqs. (1)-(3), unified form), on every path. -/
def IsAsyncIteration (F : (ι → ℝ) → ι → ℝ) (α w : ι → ℕ → Ω → ℝ) (τ : ι → ι → ℕ → Ω → ℕ)
    (x : ℕ → Ω → ι → ℝ) : Prop :=
  ∀ t ω i, x (t + 1) ω i = x t ω i + α i t ω * (F (delayedState x τ i t ω) i - x t ω i + w i t ω)

theorem weightedMaxNorm_nonneg {v : ι → ℝ} (hv : ∀ i, 0 < v i) (x : ι → ℝ) :
    0 ≤ weightedMaxNorm v x := by
  unfold weightedMaxNorm
  exact Real.iSup_nonneg fun i => div_nonneg (abs_nonneg _) (hv i).le

theorem div_le_weightedMaxNorm [Finite ι] (v x : ι → ℝ) (i : ι) :
    |x i| / v i ≤ weightedMaxNorm v x := by
  unfold weightedMaxNorm
  exact le_ciSup (Set.finite_range fun j => |x j| / v j).bddAbove i

theorem abs_le_mul_weightedMaxNorm [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) (x : ι → ℝ)
    (i : ι) : |x i| ≤ v i * weightedMaxNorm v x := by
  exact (div_le_iff₀' (hv i)).mp (div_le_weightedMaxNorm v x i)

theorem weightedMaxNorm_le {v : ι → ℝ} (hv : ∀ i, 0 < v i) {x : ι → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |x i| ≤ v i * r) : weightedMaxNorm v x ≤ r := by
  unfold weightedMaxNorm
  exact Real.iSup_le (fun i => (div_le_iff₀' (hv i)).mpr (h i)) hr

/-- **Unit weights give the supremum norm.** The weighted maximum norm with all weights
$1$ is the supremum norm on a finite type $\iota$.

Source: Tsitsiklis (1994), Section 2, after eq. (6) ("in the special case where all
components of $v$ are equal to $1$, $\|\cdot\|_v$ is the same as the maximum norm"). -/
theorem weightedMaxNorm_one_eq_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    weightedMaxNorm (fun _ => 1) x = ‖x‖ := by
  apply le_antisymm
  · refine weightedMaxNorm_le (fun _ => zero_lt_one) ?_ ?_
    · exact norm_nonneg _
    · intro i
      show |x i| ≤ 1 * ‖x‖
      rw [one_mul, ← Real.norm_eq_abs]
      exact norm_le_pi_norm x i
  · rw [pi_norm_le_iff_of_nonneg (weightedMaxNorm_nonneg (fun _ => zero_lt_one) x)]
    intro i
    rw [Real.norm_eq_abs]
    have h := div_le_weightedMaxNorm (fun _ => 1) x i
    simpa using h

private theorem sa_s1_eval_measurable {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (x : ℕ → Ω → ι → ℝ) (τ : Ω → ℕ) (j : ι) (t : ℕ)
    (hx : ∀ s ≤ t, Measurable[ℱ t] fun ω => x s ω j)
    (hτ : Measurable[ℱ t] τ) (hτ_le : ∀ ω, τ ω ≤ t) :
    Measurable[ℱ t] fun ω => x (τ ω) ω j := by
  have hset : ∀ s, MeasurableSet[ℱ t] {ω | τ ω = s} :=
    fun s => hτ (MeasurableSingletonClass.measurableSet_singleton s)
  have hsum : Measurable[ℱ t] fun ω => ∑ s ∈ Finset.range (t + 1),
      Set.indicator {ω | τ ω = s} (fun ω => x s ω j) ω := by
    apply Finset.measurable_sum
    intro s hs
    have hlt : s < t + 1 := Finset.mem_range.mp hs
    have hs_le : s ≤ t := by omega
    exact Measurable.indicator (hx s hs_le) (hset s)
  have heq : (fun ω => x (τ ω) ω j) = fun ω => ∑ s ∈ Finset.range (t + 1),
      Set.indicator {ω | τ ω = s} (fun ω => x s ω j) ω := by
    funext ω
    have hle : τ ω ≤ t := hτ_le ω
    have hlt : τ ω < t + 1 := by omega
    have hmem : τ ω ∈ Finset.range (t + 1) := Finset.mem_range.mpr hlt
    have hsingle : (∑ s ∈ Finset.range (t + 1),
        Set.indicator {ω | τ ω = s} (fun ω => x s ω j) ω) =
        Set.indicator {ω | τ ω = τ ω} (fun ω => x (τ ω) ω j) ω := by
      apply Finset.sum_eq_single (τ ω)
      · intro s _ hsne
        exact Set.indicator_of_notMem (Ne.symm hsne) _
      · intro hcon
        exact absurd hmem hcon
    rw [hsingle]
    have hmem2 : ω ∈ {ω | τ ω = τ ω} := rfl
    exact (Set.indicator_of_mem hmem2 fun ω => x (τ ω) ω j).symm
  rw [heq]
  exact hsum

/-- **Adaptation of the iterates** from the declared algorithm and filtration hypotheses
(Tsitsiklis 1994, Assumption 2(a)-(c), with a Borel iteration map). -/
theorem IsAsyncIteration.stronglyAdapted [Finite ι] {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ}
    {τ : ι → ι → ℕ → Ω → ℕ} {x : ℕ → Ω → ι → ℝ}
    (hx : IsAsyncIteration F α w τ x) (hF : Measurable F)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hα : ∀ i, StronglyAdapted ℱ (α i))
    (hw : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hτ : ∀ i j t, Measurable[ℱ t] (τ i j t)) (hτ_le : ∀ i j t ω, τ i j t ω ≤ t) :
    StronglyAdapted ℱ x := by
  have key : ∀ t s, s ≤ t → Measurable[ℱ t] (x s) := by
    intro t
    induction t with
    | zero =>
      intro s hs
      have hs0 : s = 0 := Nat.le_zero.mp hs
      subst hs0
      exact hx0.measurable
    | succ t ih =>
      intro s hs
      by_cases hst : s ≤ t
      · exact Measurable.mono (ih s hst) (ℱ.mono (Nat.le_succ t)) le_rfl
      · have hseq : s = t + 1 := by omega
        subst hseq
        have heq : x (t + 1) = fun ω i => x t ω i + α i t ω *
            (F (delayedState x τ i t ω) i - x t ω i + w i t ω) := by
          funext ω i
          exact hx t ω i
        rw [heq]
        exact @Measurable.of_eval Ω ι (fun _ => ℝ) (ℱ (t + 1)) _ _ fun i => by
          have hxt : Measurable[ℱ (t + 1)] (x t) :=
            Measurable.mono (ih t le_rfl) (ℱ.mono (Nat.le_succ t)) le_rfl
          have hxti : Measurable[ℱ (t + 1)] fun ω => x t ω i :=
            (measurable_pi_apply i).comp hxt
          have ha : Measurable[ℱ (t + 1)] fun ω => α i t ω :=
            ((hα i t).mono (ℱ.mono (Nat.le_succ t))).measurable
          have hwi : Measurable[ℱ (t + 1)] fun ω => w i t ω :=
            (hw i t).measurable
          have hdel : Measurable[ℱ (t + 1)] fun ω =>
              delayedState x τ i t ω := by
            have hdel0 : Measurable[ℱ t] fun ω =>
                delayedState x τ i t ω := by
              exact @Measurable.of_eval Ω ι (fun _ => ℝ) (ℱ t) _
                (fun ω => delayedState x τ i t ω) fun j =>
                sa_s1_eval_measurable ℱ x (τ i j t) j t
                  (fun s hs => (measurable_pi_apply j).comp (ih s hs))
                  (hτ i j t) (hτ_le i j t)
            exact Measurable.mono hdel0 (ℱ.mono (Nat.le_succ t)) le_rfl
          have hfi : Measurable[ℱ (t + 1)] fun ω =>
              F (delayedState x τ i t ω) i :=
            (measurable_pi_apply i).comp (hF.comp hdel)
          have hsub : Measurable[ℱ (t + 1)] fun ω =>
              F (delayedState x τ i t ω) i - x t ω i :=
            hfi.sub hxti
          have hadd : Measurable[ℱ (t + 1)] fun ω =>
              F (delayedState x τ i t ω) i - x t ω i + w i t ω :=
            hsub.add hwi
          have hmul : Measurable[ℱ (t + 1)] fun ω => α i t ω *
              (F (delayedState x τ i t ω) i - x t ω i + w i t ω) :=
            ha.mul hadd
          exact hxti.add hmul
  intro t
  exact (key t t le_rfl).stronglyMeasurable

end Cslib.MachineLearning.StochasticApproximation.AsyncIteration

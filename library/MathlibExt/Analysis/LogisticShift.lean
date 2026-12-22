/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Logarithmic escape of a strictly distance-decreasing real map -/

@[expose] public section

open Real Filter Function Topology Finset

namespace MathlibExt.Analysis.LogisticShift

/-- **A real shift with a decreasing positive increment.**
At each real $x$, the map adds $1/(1+e^x)$ to $x$. It is defined on the entire real line,
not on a bounded interval.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.2, pp. 112–113, specifies this self-map of the real line. -/
noncomputable def shift (x : ℝ) : ℝ := x + (1 + exp x)⁻¹

private theorem shift_eq (x : ℝ) : shift x = x + 1 - sigmoid x := by
  have h := sigmoid_neg x
  rw [sigmoid_def, neg_neg] at h
  unfold shift; linarith

private theorem hasDeriv (x : ℝ) : HasDerivAt shift (1 - sigmoid x * (1 - sigmoid x)) x := by
  rw [show shift = (fun z : ℝ => z + 1) - sigmoid from funext shift_eq]
  exact ((hasDerivAt_id x).add_const 1).sub (hasDerivAt_sigmoid x)

private theorem increases (x : ℝ) : x < shift x := by
  rw [shift_eq]; linarith [sigmoid_lt_one x]

private theorem mono : StrictMono shift := strictMono_of_deriv_pos fun x => by
  rw [(hasDeriv x).deriv]; nlinarith [sq_nonneg (sigmoid x - 1/2)]

private theorem shrink {x y : ℝ} (h : x < y) : dist (shift x) (shift y) < dist x y := by
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (mono h).le),
    abs_of_nonpos (sub_nonpos.mpr h.le), shift_eq, shift_eq]
  linarith [sigmoid_strictMono h]

/-- **Strict distance decrease without a fixed point or a uniform contraction factor.**
On the real line with its usual metric, let $T(x)=x+1/(1+e^x)$. Every distinct pair moves
strictly closer after one application, but no real $x$ satisfies $T(x)=x$. Nor is there a
constant $0\le K<1$ with $|T(x)-T(y)|\le K|x-y|$ for every pair. Strict decrease at each
pair is therefore different from a uniform contraction on this noncompact domain.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.2, pp. 112–113, asks for the strict decrease and absence of fixed points. Theorem
5.2.2, p. 102, assumes a compact metric space. The proof and the explicit exclusion of every
uniform contraction factor on the real line are supplied here. -/
theorem strict_decrease_no_fixed_point :
    (∀ x y : ℝ, x ≠ y → dist (shift x) (shift y) < dist x y) ∧
    (∀ x, ¬ IsFixedPt shift x) ∧ ¬ ∃ K, ContractingWith K shift := by
  have none x : ¬ IsFixedPt shift x := (increases x).ne'
  refine ⟨?_, none, ?_⟩
  · intro x y ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact shrink h
    · simpa only [dist_comm (shift x), dist_comm x] using shrink h
  · rintro ⟨K, h⟩; exact none _ h.fixedPoint_isFixedPt

private theorem exp_step (x : ℝ) :
    sigmoid x < exp (shift x) - exp x ∧ exp (shift x) - exp x < 1 := by
  let d := (1 + exp x)⁻¹
  have E := exp_pos x
  have den : 0 < 1 + exp x := by linarith
  have hd : 0 < d := inv_pos.mpr den
  have cancel : (1 + exp x) * d = 1 := mul_inv_cancel₀ den.ne'
  have factor : exp x = (1 + exp x) * (1-d) := by nlinarith [cancel]
  have comp : sigmoid x = exp x * d := by
    have eq := sigmoid_neg x
    rw [sigmoid_def, neg_neg] at eq
    change d = 1 - sigmoid x at eq
    nlinarith [cancel]
  change _ < exp (x + d) - exp x ∧ exp (x + d) - exp x < 1
  rw [exp_add, comp]
  constructor
  · linarith [mul_lt_mul_of_pos_left (add_one_lt_exp hd.ne') E]
  · have small := mul_lt_mul_of_pos_left (one_sub_lt_exp_neg hd.ne') den
    rw [← factor, exp_neg, ← div_eq_mul_inv] at small
    linarith [(lt_div_iff₀ (exp_pos d)).mp small]

/-- **Finite bounds on exponentiated iterates.**
For any real starting value $x$ and natural $n$, put $x_0=x$ and
$x_{k+1}=x_k+1/(1+e^{x_k})$. Then $e^x+n/(1+e^{-x})\le e^{x_n}\le e^x+n$.
The lower slope is positive even when the starting point is negative.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.2, pp. 112–113, specifies the map and asks about distances and fixed points.
These finite orbit estimates are derived here. -/
theorem exp_iterate_bounds (x : ℝ) (n : ℕ) :
    exp x + n * sigmoid x ≤ exp (shift^[n] x) ∧ exp (shift^[n] x) ≤ exp x + n := by
  have grow : StrictMono (fun k : ℕ => shift^[k] x) := strictMono_nat_of_lt_succ fun k => by
    rw [iterate_succ_apply']; exact increases _
  induction n with
  | zero => simp
  | succ k ih =>
    have h := exp_step (shift^[k] x)
    have hbase := sigmoid_monotone (grow.monotone (Nat.zero_le k))
    change sigmoid x ≤ sigmoid (shift^[k] x) at hbase
    rw [iterate_succ_apply', Nat.cast_succ]; constructor <;> nlinarith [ih.1, ih.2, h.1, h.2]

/-- **Every orbit escapes with additive logarithmic error tending to zero.**
Fix any $x\in\mathbb R$ and iterate $x_0=x$, $x_{n+1}=x_n+1/(1+e^{x_n})$. The sequence
increases strictly to positive infinity. More precisely, $e^{x_n}/n\to1$ and
$x_n-\log n\to0$ for the natural logarithm. The rescaled step $n(x_{n+1}-x_n)$ tends to
one as well. All limits are as natural $n$ tends to infinity; no division at $n=0$ affects
them. The rate is asserted for each fixed starting point, not uniformly over all real starts.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.2, pp. 112–113, asks only about distance decrease and fixed points for this map.
The divergence and all three normalized orbit limits are derived here. -/
theorem logarithmic_escape (x : ℝ) :
    let a := fun n : ℕ => shift^[n] x
    StrictMono a ∧ Tendsto a atTop atTop ∧
      Tendsto (fun n : ℕ => exp (a n) / n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => a n - log n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => n * (a (n+1) - a n)) atTop (𝓝 1) := by
  intro a
  have next n : a (n+1) = shift (a n) := iterate_succ_apply' ..
  have grow : StrictMono a := strictMono_nat_of_lt_succ fun n =>
    (increases _).trans_eq (next n).symm
  have esc : Tendsto a atTop atTop := by
    rcases tendsto_atTop_of_monotone grow.monotone with h | ⟨l, hl⟩
    · exact h
    · have hs := (hasDeriv l).continuousAt.tendsto.comp hl
      have he := hl.comp (tendsto_add_atTop_nat 1)
      have : shift l = l := tendsto_nhds_unique (show Tendsto (fun n => a (n+1)) atTop (𝓝 (shift l))
        by simpa only [next, Function.comp_def] using hs) he
      exact False.elim ((increases l).ne' this)
  let b n := exp (a n)
  have inc : Tendsto (fun n => b (n+1) - b n) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_sigmoid_atTop.comp esc) tendsto_const_nhds
      (fun n => by dsimp [b]; rw [next]; exact (exp_step _).1.le)
      (fun n => by dsimp [b]; rw [next]; exact (exp_step _).2.le)
  have invN : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have center := inc.cesaro
  simp only [sum_range_sub] at center
  have scaled : Tendsto (fun n : ℕ => b n / n) atTop (𝓝 1) := by
    have H := center.add (invN.mul_const (b 0))
    rw [zero_mul, add_zero] at H
    apply H.congr
    intro n; ring
  have logs := (continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp scaled
  have logLim : Tendsto (fun n : ℕ => a n - log n) atTop (𝓝 0) := by
    rw [← log_one]
    refine logs.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [b, log_div (exp_pos _).ne' (Nat.cast_ne_zero.mpr hn.ne')]
  refine ⟨grow, esc, scaled, logLim, ?_⟩
  have reciprocal := (invN.add scaled).inv₀ (by norm_num)
  refine (show Tendsto _ atTop (𝓝 (1 : ℝ)) by
    simpa only [zero_add, inv_one] using reciprocal).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [next]; dsimp [shift, b]; field_simp [(Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne']; ring

end MathlibExt.Analysis.LogisticShift

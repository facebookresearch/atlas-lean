/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A maximum principle under a Foster–Lyapunov drift condition

Let a state space `X` carry, at each state `x` other than a state `o`, finitely many moves
`x ↦ next x i` (`i : ι`, with `ι` finite) whose weights `w x i ≥ 0` sum to `1`, as one step of a
Markov chain that jumps from `x` to `next x i` with probability `w x i`. Let `L : X → ℕ` be a
level whose sublevel sets `{L ≤ n}` are finite, such that at every state `x ≠ o` some move of
positive weight lowers the level, and the level does not grow in mean,
`∑ᵢ w x i L (next x i) ≤ L x`, at every state `x ≠ o` of level at least `m`.

## Main results

* `ProbabilityTheory.le_zero_of_le_average_of_drift`: under these conditions, every function `g`
  that is bounded above, with `g o ≤ 0` and `g x ≤ ∑ᵢ w x i g (next x i)` at every state `x ≠ o`,
  satisfies `g ≤ 0`.

The probabilities `h x` that a Markov chain with these moves reaches `o` from `x` satisfy
`h o = 1` and the first-step equations `h x = ∑ᵢ w x i h (next x i)` for `x ≠ o`
(J. R. Norris, *Markov Chains*, 1997, §1.3). Applied to `g = 1 - h`, which is bounded above by `1`,
the theorem gives `h = 1` under these conditions: from every state the chain reaches `o` with
probability one, a drift criterion in the manner of Foster (1953).

## Proof outline

Let `c` be the maximum of `g` on the finite set `{L ≤ m} ∪ {o}`. For `ε > 0`, the function
`g - ε L` does not exceed `c`: otherwise it has a maximum `W > c`, attained in the finite set
where it exceeds `c`, since `g` is bounded above. At every state where `g - ε L = W`, the level is
above `m`, so the sub-mean property of `g` and the drift condition give `g - ε L` the sub-mean
property there, and `g - ε L = W` after every move of positive weight; following moves that lower
the level then reaches a state of smaller and smaller level where `g - ε L = W`, which cannot go
on forever. Letting `ε → 0` gives `g ≤ c`, and the same descent from a state of
`{L ≤ m} ∪ {o}` where `g = c` gives `c ≤ 0`.

## References

* F. G. Foster, *On the stochastic matrices associated with certain queuing processes*, Ann.
  Math. Statist. 24 (1953), 355–360 (drift criteria).
* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §1.3 (hitting probabilities and
  their first-step equations).
-/

public section

namespace ProbabilityTheory

variable {X ι : Type*} [Fintype ι] {o : X} {next : X → ι → X} {w : X → ι → ℝ} {L : X → ℕ}

/-- If `f ≤ W` everywhere and `W ≤ ∑ᵢ wᵢ f (nextᵢ)` at a state where the weights are a
probability vector, then `f (nextᵢ) = W` for every move of positive weight. -/
private theorem eq_of_le_average (hw0 : ∀ x i, 0 ≤ w x i) {x : X} (hw1 : ∑ i, w x i = 1)
    {f : X → ℝ} {W : ℝ} (hf : ∀ y, f y ≤ W) (hW : W ≤ ∑ i, w x i * f (next x i)) {i : ι}
    (hi : 0 < w x i) : f (next x i) = W := by
  have hsum : ∑ j, w x j * (W - f (next x j)) = 0 := by
    have h0 : 0 ≤ ∑ j, w x j * (W - f (next x j)) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw0 x j) (by linarith [hf (next x j)])
    have h1 : ∑ j, w x j * (W - f (next x j)) = W - ∑ j, w x j * f (next x j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hw0 x j) (by linarith [hf (next x j)])).1 hsum i (Finset.mem_univ i)
  have := (mul_eq_zero.1 this).resolve_left hi.ne'
  linarith

/-- Descent: if `f ≤ W` everywhere and every state where `f = W` is not `o` and has the sub-mean
property `W ≤ ∑ᵢ wᵢ f (nextᵢ)`, then `f` never equals `W`, since some move of positive weight
lowers `L`. -/
private theorem ne_of_descent (hw0 : ∀ x i, 0 ≤ w x i) (hw1 : ∀ x, x ≠ o → ∑ i, w x i = 1)
    (hdown : ∀ x, x ≠ o → ∃ i, 0 < w x i ∧ L (next x i) < L x) {f : X → ℝ} {W : ℝ}
    (hf : ∀ y, f y ≤ W) (hsub : ∀ x, f x = W → x ≠ o ∧ W ≤ ∑ i, w x i * f (next x i))
    (x : X) : f x ≠ W := by
  suffices h : ∀ n, ∀ x, L x = n → f x ≠ W from h _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hfx
    obtain ⟨hxo, hW⟩ := hsub x hfx
    obtain ⟨i, hi, hLi⟩ := hdown x hxo
    exact ih _ (hx ▸ hLi) (next x i) rfl (eq_of_le_average hw0 (hw1 x hxo) hf hW hi)

/-- **Maximum principle under a Foster–Lyapunov drift condition.** Let `o : X`, let each state
`x` have finitely many moves `next x i` (`i : ι`) with weights `w x i ≥ 0`, and let `L : X → ℕ`
be a level whose sublevel sets `{x | L x ≤ n}` are finite, such that at every state `x ≠ o` the
weights sum to `1`, some move of positive weight lowers the level (`L (next x i) < L x`), and, if
`m ≤ L x`, the level does not grow in mean: `∑ᵢ w x i L (next x i) ≤ L x`. Then every
`g : X → ℝ` that is bounded above by some `B`, with `g o ≤ 0` and
`g x ≤ ∑ᵢ w x i g (next x i)` at every `x ≠ o`, satisfies `g x ≤ 0` at every state `x`.

Source: derived here. It is a deterministic form of a drift criterion in the manner of
F. G. Foster, Ann. Math. Statist. 24 (1953), 355–360: one minus the probabilities of reaching `o`
satisfies its hypotheses, by the first-step equations of the hitting probabilities
(J. R. Norris, *Markov Chains*, 1997, §1.3). -/
theorem le_zero_of_le_average_of_drift (hw0 : ∀ x i, 0 ≤ w x i)
    (hw1 : ∀ x, x ≠ o → ∑ i, w x i = 1) (hL : ∀ n, {x | L x ≤ n}.Finite)
    (hdown : ∀ x, x ≠ o → ∃ i, 0 < w x i ∧ L (next x i) < L x) {m : ℕ}
    (hdrift : ∀ x, x ≠ o → m ≤ L x → ∑ i, w x i * (L (next x i) : ℝ) ≤ L x)
    {g : X → ℝ} {B : ℝ} (hgB : ∀ x, g x ≤ B) (hgo : g o ≤ 0)
    (hsub : ∀ x, x ≠ o → g x ≤ ∑ i, w x i * g (next x i)) (x : X) : g x ≤ 0 := by
  classical
  -- the maximum `c` of `g` over the finite set `T = {L ≤ m} ∪ {o}`
  set T : Finset X := insert o (hL m).toFinset with hT
  have hTne : T.Nonempty := ⟨o, Finset.mem_insert_self _ _⟩
  set c := T.sup' hTne g with hc
  have hgc : ∀ y ∈ T, g y ≤ c := fun y hy => Finset.le_sup' g hy
  have hmemT : ∀ y, L y ≤ m → y ∈ T := fun y hy =>
    Finset.mem_insert_of_mem ((hL m).mem_toFinset.2 hy)
  -- step 1: `g ≤ c + ε L` for every `ε > 0`
  have hstep1 : ∀ ε : ℝ, 0 < ε → ∀ y, g y - ε * L y ≤ c := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    obtain ⟨y₀, hy₀⟩ := hcon
    set f : X → ℝ := fun y => g y - ε * L y with hfdef
    -- the states with `f > c` lie in a finite sublevel set of `L`
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (B - c) / ε < N := exists_nat_gt _
    have hE : ∀ y, c < f y → L y ≤ N := fun y hy => by
      have h1 : ε * L y < B - c := by have := hgB y; simp only [hfdef] at hy; linarith
      have h2 : (L y : ℝ) < N := by
        rw [div_lt_iff₀ hε] at hN
        nlinarith
      exact_mod_cast h2.le
    set E : Finset X := (hL N).toFinset.filter fun y => c < f y
    have hy₀E : y₀ ∈ E := Finset.mem_filter.2 ⟨(hL N).mem_toFinset.2 (hE y₀ hy₀), hy₀⟩
    obtain ⟨xs, hxsE, hxs⟩ := E.exists_max_image f ⟨y₀, hy₀E⟩
    set W := f xs
    have hfW : ∀ y, f y ≤ W := fun y => by
      by_cases hy : c < f y
      · exact hxs y (Finset.mem_filter.2 ⟨(hL N).mem_toFinset.2 (hE y hy), hy⟩)
      · linarith [(Finset.mem_filter.1 hxsE).2]
    refine ne_of_descent hw0 hw1 hdown hfW (fun z hz => ?_) xs rfl
    have hcW : c < W := (Finset.mem_filter.1 hxsE).2
    have hzT : z ∉ T := fun hzT => by
      have := hgc z hzT
      have : 0 ≤ ε * L z := by positivity
      simp only [hfdef] at hz
      linarith
    have hzo : z ≠ o := fun h => hzT (h ▸ Finset.mem_insert_self _ _)
    have hzm : m ≤ L z := by
      by_contra h
      exact hzT (hmemT z (by omega))
    refine ⟨hzo, ?_⟩
    have hd := hdrift z hzo hzm
    have hh := hsub z hzo
    calc W = g z - ε * L z := hz.symm
      _ ≤ ∑ i, w z i * g (next z i) - ε * ∑ i, w z i * (L (next z i) : ℝ) := by nlinarith
      _ = ∑ i, w z i * f (next z i) := by
        simp only [hfdef, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
  -- step 2: `g ≤ c`
  have hgle : ∀ y, g y ≤ c := fun y => by
    by_contra h
    push Not at h
    have hpos : 0 < g y - c := by linarith
    have := hstep1 ((g y - c) / (2 * ((L y : ℝ) + 1))) (by positivity) y
    have hL0 : (0 : ℝ) ≤ L y := Nat.cast_nonneg _
    have : (g y - c) / (2 * ((L y : ℝ) + 1)) * L y ≤ (g y - c) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  -- step 3: `c ≤ 0`
  have hc_le : c ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_sup' hTne g
    refine ne_of_descent hw0 hw1 hdown hgle (fun z hz => ?_) x₀ hx₀.symm
    have hzo : z ≠ o := fun h => by rw [h] at hz; linarith
    exact ⟨hzo, hz ▸ hsub z hzo⟩
  exact (hgle x).trans hc_le

end ProbabilityTheory

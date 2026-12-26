/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The score of a selected candidate

Candidates `x` of a finite set `Ω` have a score `S(x)` (from a reward model or an evaluation) and
a true value `V(x)` that is not seen. Draw `n ≥ 1` candidates `ω_1, …, ω_n` independently, keep
the first one of largest score, `ω_I` (`pick`, through `firstBest`), and report its score. The
weights `p` on `Ω` are real numbers, a law when they are nonnegative with sum `1`, and the mean of
a function of the draws is the sum over all draws weighted by `∏_i p(ω_i)`. The selection depends
on the scores only.

* `sum_prod_mul_pick` (for `n ≥ 1`): the kept score is the largest score; if `g(s)` is the mean of
  `V` among the candidates of score `s` (`∑_{S(x) = s} p(x)(V(x) - g(s)) = 0` for every `s`), the
  mean of `V(ω_I)` is the mean of `g(S(ω_I))`, for weights of any sign; so if the score is
  calibrated (`g(s) = s`), the reported score is right on average for every `n`. If instead the
  weights are nonnegative and the score is right on average given the true value
  (`∑_{V(x) = v} p(x)(S(x) - v) = 0` for every `v`), the reported score is on average at least the
  value of the kept candidate. The two conditions are different: the first averages the value
  over the candidates of the same score, the second the score over the candidates of the same
  value.
* `sum_prod_mul_pick_le_succ` (for `n ≥ 1`, a law `p`, and `g` as above nondecreasing on the
  scores of positive probability): one more candidate does not lower the mean value kept.

The size of the bias under the second condition and candidates that are not independent are not
treated.

## Proof outline

* The mean of `V(ω_I)` is the sum over `i` of the means of `V(ω_i) 1{I = i}`. With the other
  draws fixed, `1{I = i}` is a function `K` of the score `S(ω_i)`, nondecreasing because raising
  the score of the selected draw keeps it selected. The sum over `Ω^n` is split at the coordinate
  `i` (`Fin.insertNthEquiv`).
* Grouping the candidates by score, `∑_u p(u)(V(u) - g(S(u))) K(S(u)) = 0`. Grouping them by
  value, `∑_u p(u)(S(u) - V(u)) K(V(u)) = 0`, and
  `∑_u p(u)(S(u) - V(u))(K(S(u)) - K(V(u))) ≥ 0` because `K` is nondecreasing.
* For one more candidate, the largest score of `n + 1` draws is at least that of the last `n`,
  and the first draw is marginalized out.

## References

* J. E. Smith and R. L. Winkler, *The Optimizer's Curse: Skepticism and Postdecision Surprise in
  Decision Analysis*, Management Science 52, 2006 (not read; unverified)
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.SelectedScoreBias

variable {Ω : Type*} [Fintype Ω]

/-! ### The selection -/

-- The first index of a largest score: the least `i` with `t j ≤ t i` for every `j`.
@[nolint docBlame]
noncomputable def firstBest {n : ℕ} [NeZero n] (t : Fin n → ℝ) : Fin n :=
  ({i | ∀ j, t j ≤ t i} : Finset (Fin n)).min' (by
    obtain ⟨i, -, hi⟩ := exists_max_image univ t univ_nonempty
    exact ⟨i, by simpa using fun j ↦ hi j (mem_univ j)⟩)

-- The candidate kept among the draws `ω`: the first draw of largest score `S`.
@[nolint docBlame]
noncomputable def pick {n : ℕ} [NeZero n] (S : Ω → ℝ) (ω : Fin n → Ω) : Ω :=
  ω (firstBest fun i ↦ S (ω i))

/-! ### The first largest score -/

section Selection

variable {n : ℕ} [NeZero n]

-- The first index of a largest score has a largest score, and every earlier index a smaller one.
private theorem firstBest_eq_iff (t : Fin n → ℝ) (i : Fin n) :
    firstBest t = i ↔ (∀ j, t j ≤ t i) ∧ ∀ j, j < i → t j < t i := by
  have hmem : firstBest t ∈ ({i | ∀ j, t j ≤ t i} : Finset (Fin n)) := min'_mem _ _
  simp only [mem_filter, mem_univ, true_and] at hmem
  have hle : ∀ j, (∀ k, t k ≤ t j) → firstBest t ≤ j := fun j hj ↦
    min'_le _ _ (by simpa using hj)
  constructor
  · rintro rfl
    refine ⟨hmem, fun j hj ↦ lt_of_not_ge fun h ↦ ?_⟩
    exact absurd (hle j fun k ↦ (hmem k).trans h) (not_le.2 hj)
  · rintro ⟨h1, h2⟩
    refine le_antisymm (hle i h1) (le_of_not_gt fun h ↦ ?_)
    exact absurd (hmem i) (not_le.2 (h2 _ h))

-- The first index of a largest score has a largest score.
private theorem le_firstBest (t : Fin n → ℝ) (j : Fin n) : t j ≤ t (firstBest t) :=
  ((firstBest_eq_iff t _).1 rfl).1 j

-- Raising the score of the selected index keeps it selected.
private theorem firstBest_update (t : Fin n → ℝ) (i : Fin n) {s s' : ℝ} (hss : s ≤ s')
    (h : firstBest (Function.update t i s) = i) : firstBest (Function.update t i s') = i := by
  obtain ⟨h1, h2⟩ := (firstBest_eq_iff _ i).1 h
  refine (firstBest_eq_iff _ i).2 ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hj : j = i
    · rw [hj]
    · have := h1 j
      simp only [Function.update_of_ne hj, Function.update_self] at this ⊢
      linarith
  · have hj' : j ≠ i := ne_of_lt hj
    have := h2 j hj
    simp only [Function.update_of_ne hj', Function.update_self] at this ⊢
    linarith

omit [Fintype Ω] in
-- A function of the kept candidate as a sum over the indices.
private theorem apply_pick_eq_sum (S F : Ω → ℝ) (ω : Fin n → Ω) :
    F (pick S ω) = ∑ i, F (ω i) * (if firstBest (fun k ↦ S (ω k)) = i then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, pick]

end Selection

/-! ### Independent draws -/

section Tuples

variable {T : Type*} [Fintype T]

-- If a function of the draws depends on the draw `i` only through a factor of mean `0`, its
-- expectation is `0`.
private theorem sum_prod_mul_eq_zero (π : T → ℝ) {n : ℕ} (i : Fin n) (G : T → (Fin n → T) → ℝ)
    (hG : ∀ z, ∑ u, π u * G u z = 0)
    (hind : ∀ u y z, (∀ k, k ≠ i → y k = z k) → G u y = G u z) :
    ∑ y : Fin n → T, (∏ k, π (y k)) * G (y i) y = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [← (Fin.insertNthEquiv (fun _ ↦ T) i).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
  have hprod : ∀ (u : T) (y : Fin m → T),
      ∏ k, π (Fin.insertNth (α := fun _ ↦ T) i u y k) = π u * ∏ k, π (y k) :=
    fun u y ↦ by rw [Fin.prod_univ_succAbove _ i]; simp
  simp only [hprod]
  rcases isEmpty_or_nonempty T with hT | ⟨⟨w⟩⟩
  · simp
  have hrw : ∀ (u : T) (y : Fin m → T), G u (Fin.insertNth (α := fun _ ↦ T) i u y) =
      G u (Fin.insertNth (α := fun _ ↦ T) i w y) :=
    fun u y ↦ hind u _ _ fun k hk ↦ by
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      simp
  simp only [hrw]
  rw [sum_comm]
  refine sum_eq_zero fun y _ ↦ ?_
  have := hG (Fin.insertNth (α := fun _ ↦ T) i w y)
  calc ∑ u, π u * (∏ k, π (y k)) * G u (Fin.insertNth (α := fun _ ↦ T) i w y)
      = (∏ k, π (y k)) * ∑ u, π u * G u (Fin.insertNth (α := fun _ ↦ T) i w y) := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ ↦ by ring
    _ = 0 := by rw [this, mul_zero]

-- If a function of the draws depends on the draw `i` only through a factor of nonnegative mean,
-- its expectation under nonnegative weights is nonnegative.
private theorem sum_prod_mul_nonneg (π : T → ℝ) (hπ : ∀ u, 0 ≤ π u) {n : ℕ} (i : Fin n)
    (G : T → (Fin n → T) → ℝ) (hG : ∀ z, 0 ≤ ∑ u, π u * G u z)
    (hind : ∀ u y z, (∀ k, k ≠ i → y k = z k) → G u y = G u z) :
    0 ≤ ∑ y : Fin n → T, (∏ k, π (y k)) * G (y i) y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [← (Fin.insertNthEquiv (fun _ ↦ T) i).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
  have hprod : ∀ (u : T) (y : Fin m → T),
      ∏ k, π (Fin.insertNth (α := fun _ ↦ T) i u y k) = π u * ∏ k, π (y k) :=
    fun u y ↦ by rw [Fin.prod_univ_succAbove _ i]; simp
  simp only [hprod]
  rcases isEmpty_or_nonempty T with hT | ⟨⟨w⟩⟩
  · simp
  have hrw : ∀ (u : T) (y : Fin m → T), G u (Fin.insertNth (α := fun _ ↦ T) i u y) =
      G u (Fin.insertNth (α := fun _ ↦ T) i w y) :=
    fun u y ↦ hind u _ _ fun k hk ↦ by
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      simp
  simp only [hrw]
  rw [sum_comm]
  refine sum_nonneg fun y _ ↦ ?_
  have := hG (Fin.insertNth (α := fun _ ↦ T) i w y)
  calc (0 : ℝ) ≤ (∏ k, π (y k)) * ∑ u, π u * G u (Fin.insertNth (α := fun _ ↦ T) i w y) :=
        mul_nonneg (prod_nonneg fun k _ ↦ hπ _) this
    _ = ∑ u, π u * (∏ k, π (y k)) * G u (Fin.insertNth (α := fun _ ↦ T) i w y) := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ ↦ by ring

end Tuples

/-! ### Grouping the candidates by score -/

-- If `g(s)` is the mean of `B` among the candidates with `A = s`, then `B - g(A)` is orthogonal
-- to every function of `A`.
private theorem sum_mul_sub_mul_eq_zero (p A B : Ω → ℝ) (g : ℝ → ℝ)
    (hg : ∀ s, ∑ x ∈ {x | A x = s}, p x * (B x - g s) = 0) (K : ℝ → ℝ) :
    ∑ u, p u * ((B u - g (A u)) * K (A u)) = 0 := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image A) (g := A)
    (fun x _ ↦ mem_image_of_mem A (mem_univ x))]
  refine sum_eq_zero fun s _ ↦ ?_
  have e : ∑ u ∈ {u | A u = s}, p u * ((B u - g (A u)) * K (A u)) =
      K s * ∑ u ∈ {u | A u = s}, p u * (B u - g s) := by
    rw [mul_sum]
    refine sum_congr rfl fun u hu ↦ ?_
    rw [(mem_filter.1 hu).2]
    ring
  rw [e, hg s, mul_zero]

/-- **The score of the selected candidate is right on average if the scores are calibrated, and
at least the true value on average if they are only right on average given the true value.** Let
$\Omega$ be a finite set of candidates with real weights $p(x)$ (a law when they are nonnegative
with sum $1$), a score $S(x)$ and a true value $V(x)$. For $n \ge 1$ and draws
$\omega_1, \dots, \omega_n \in \Omega$, let $I$ be the first index of a largest score and
$\omega_I$ the kept candidate; the mean of a function $F$ of the draws is the weighted sum
$\sum_{\omega} \prod_i p(\omega_i)\, F(\omega)$ over all $\omega \in \Omega^n$. Then:

1. $S(\omega_I) = \max_i S(\omega_i)$ for all draws;
2. for every function $g$ with $\sum_{x : S(x) = s} p(x) (V(x) - g(s)) = 0$ for every $s$ (for a
   law, $g(s)$ is then the mean of $V$ given the score $s$, whenever this score has positive
   probability), the mean of $V(\omega_I)$ is the mean of $g(S(\omega_I))$;
3. if the score is calibrated, $\sum_{x : S(x) = s} p(x) (V(x) - s) = 0$ for every $s$ (for a law,
   the mean of $V$ given the score $s$ is $s$), the mean of $V(\omega_I)$ is the mean of
   $S(\omega_I)$;
4. if the weights are nonnegative and the score is right on average given the true value,
   $\sum_{x : V(x) = v} p(x) (S(x) - v) = 0$ for every $v$, the mean of $V(\omega_I)$ is at most
   the mean of $S(\omega_I)$.

The conditions of items 3 and 4 are different: the first averages the value over the candidates
of the same score, the second the score over the candidates of the same value. Under the first,
the reported largest score is right on average for every $n$; under the second it is on average at
least the value of the kept candidate.

Source: derived here. Background: J. E. Smith and R. L. Winkler, *The Optimizer's Curse:
Skepticism and Postdecision Surprise in Decision Analysis*, Management Science 52, 2006 (not read;
unverified). -/
theorem sum_prod_mul_pick {n : ℕ} [NeZero n] (p S V : Ω → ℝ) :
    (∀ ω : Fin n → Ω, S (pick S ω) = univ.sup' univ_nonempty fun i ↦ S (ω i)) ∧
    (∀ g : ℝ → ℝ, (∀ s, ∑ x ∈ {x | S x = s}, p x * (V x - g s) = 0) →
      ∑ ω : Fin n → Ω, (∏ i, p (ω i)) * V (pick S ω) =
        ∑ ω : Fin n → Ω, (∏ i, p (ω i)) * g (S (pick S ω))) ∧
    ((∀ s, ∑ x ∈ {x | S x = s}, p x * (V x - s) = 0) →
      ∑ ω : Fin n → Ω, (∏ i, p (ω i)) * V (pick S ω) =
        ∑ ω : Fin n → Ω, (∏ i, p (ω i)) * S (pick S ω)) ∧
    ((∀ x, 0 ≤ p x) → (∀ v, ∑ x ∈ {x | V x = v}, p x * (S x - v) = 0) →
      ∑ ω : Fin n → Ω, (∏ i, p (ω i)) * V (pick S ω) ≤
        ∑ ω : Fin n → Ω, (∏ i, p (ω i)) * S (pick S ω)) := by
  -- the indicator that the index `i` is selected, as a function of its score
  set K : (Fin n → Ω) → Fin n → ℝ → ℝ := fun ω i s ↦
    if firstBest (Function.update (fun k ↦ S (ω k)) i s) = i then 1 else 0 with hK
  have hKself : ∀ ω i, K ω i (S (ω i)) =
      if firstBest (fun k ↦ S (ω k)) = i then 1 else 0 := fun ω i ↦ by
    simp only [K]
    rw [Function.update_eq_self]
  have hKind : ∀ i (u : ℝ) (y z : Fin n → Ω), (∀ k, k ≠ i → y k = z k) → K y i u = K z i u :=
    fun i u y z h ↦ by
      simp only [K]
      congr 3
      funext k
      by_cases hk : k = i
      · rw [hk, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, h k hk]
  have hKmono : ∀ ω i {s s' : ℝ}, s ≤ s' → K ω i s ≤ K ω i s' := fun ω i s s' hss ↦ by
    simp only [K]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (firstBest_update _ i hss h1) h2
    · norm_num
    · exact le_rfl
  -- a difference of two functions of the kept candidate
  have hdiff : ∀ F₁ F₂ : Ω → ℝ, ∑ ω : Fin n → Ω, (∏ i, p (ω i)) * F₁ (pick S ω) -
      ∑ ω : Fin n → Ω, (∏ i, p (ω i)) * F₂ (pick S ω) =
        ∑ i, ∑ ω : Fin n → Ω, (∏ k, p (ω k)) * ((F₁ (ω i) - F₂ (ω i)) * K ω i (S (ω i))) := by
    intro F₁ F₂
    rw [← sum_sub_distrib, sum_comm]
    refine sum_congr rfl fun ω _ ↦ ?_
    rw [← mul_sub, apply_pick_eq_sum S F₁, apply_pick_eq_sum S F₂, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hKself]
    ring
  have hitem2 : ∀ g : ℝ → ℝ, (∀ s, ∑ x ∈ {x | S x = s}, p x * (V x - g s) = 0) →
      ∑ ω : Fin n → Ω, (∏ i, p (ω i)) * V (pick S ω) =
        ∑ ω : Fin n → Ω, (∏ i, p (ω i)) * g (S (pick S ω)) := by
    intro g hg
    rw [← sub_eq_zero, hdiff V (fun x ↦ g (S x))]
    refine sum_eq_zero fun i _ ↦ ?_
    exact sum_prod_mul_eq_zero p i (fun u ω ↦ (V u - g (S u)) * K ω i (S u))
      (fun z ↦ sum_mul_sub_mul_eq_zero p S V g hg (K z i))
      (fun u y z h ↦ by rw [hKind i _ y z h])
  refine ⟨fun ω ↦ le_antisymm ?_ ?_, hitem2, fun h ↦ hitem2 id h, fun hp0 hu ↦ ?_⟩
  · exact le_sup' (fun i ↦ S (ω i)) (mem_univ (firstBest fun k ↦ S (ω k)))
  · exact sup'_le _ _ fun j _ ↦ le_firstBest (fun k ↦ S (ω k)) j
  · rw [← sub_nonneg, hdiff S V]
    refine sum_nonneg fun i _ ↦ ?_
    refine sum_prod_mul_nonneg p hp0 i (fun u ω ↦ (S u - V u) * K ω i (S u))
      (fun z ↦ ?_) (fun u y z h ↦ by rw [hKind i _ y z h])
    have h0 := sum_mul_sub_mul_eq_zero p V S id hu (K z i)
    have e : ∑ u, p u * ((S u - V u) * K z i (S u)) =
        ∑ u, p u * ((S u - V u) * (K z i (S u) - K z i (V u))) +
          ∑ u, p u * ((S u - id (V u)) * K z i (V u)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ ↦ by simp only [id]; ring
    rw [e, h0, add_zero]
    refine sum_nonneg fun u _ ↦ mul_nonneg (hp0 u) ?_
    rcases le_total (V u) (S u) with h | h
    · exact mul_nonneg (by linarith) (by linarith [hKmono z i h])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hKmono z i h])

/-- **With a nondecreasing conditional mean, one more candidate does not lower the value kept.**
Let $\Omega$ be a finite set of candidates with a law $p$ (nonnegative weights with sum $1$), a
score $S(x)$ and a true value $V(x)$, and let $g$ be a function with
$\sum_{x : S(x) = s} p(x) (V(x) - g(s)) = 0$ for every $s$ (the mean of $V$ among the candidates of
score $s$), nondecreasing on the scores of the candidates of positive probability:
$g(S(x)) \le g(S(y))$ whenever $p(x) > 0$, $p(y) > 0$ and $S(x) \le S(y)$. For $m \ge 1$ draws,
let $\omega_I$ be the first draw of largest score, and let the mean of a function $F$ of the draws
be $\sum_{\omega} \prod_i p(\omega_i)\, F(\omega)$ over all $\omega \in \Omega^m$. Then for
every $n \ge 1$ the mean of $V(\omega_I)$ with $n + 1$ draws is at least its mean with $n$ draws:
one more candidate does not lower the mean value kept.

Source: derived here. Background: J. E. Smith and R. L. Winkler, *The Optimizer's Curse:
Skepticism and Postdecision Surprise in Decision Analysis*, Management Science 52, 2006 (not read;
unverified). -/
theorem sum_prod_mul_pick_le_succ {n : ℕ} [NeZero n] {p : Ω → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (S V : Ω → ℝ) (g : ℝ → ℝ)
    (hg : ∀ s, ∑ x ∈ {x | S x = s}, p x * (V x - g s) = 0)
    (hmono : ∀ x y, 0 < p x → 0 < p y → S x ≤ S y → g (S x) ≤ g (S y)) :
    ∑ ω : Fin n → Ω, (∏ i, p (ω i)) * V (pick S ω) ≤
      ∑ ω : Fin (n + 1) → Ω, (∏ i, p (ω i)) * V (pick S ω) := by
  rw [(sum_prod_mul_pick p S V).2.1 g hg, (sum_prod_mul_pick p S V).2.1 g hg]
  -- the extra draw is marginalized out
  have hmarg : ∑ ω : Fin (n + 1) → Ω, (∏ i, p (ω i)) * g (S (pick S (Fin.tail ω))) =
      ∑ ω : Fin n → Ω, (∏ i, p (ω i)) * g (S (pick S ω)) := by
    rw [← (Fin.consEquiv fun _ ↦ Ω).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.tail_cons, mul_assoc, ← mul_sum, ← sum_mul, hp1, one_mul]
  rw [← hmarg]
  refine sum_le_sum fun ω _ ↦ ?_
  rcases (prod_nonneg fun i _ ↦ hp0 (ω i) : 0 ≤ ∏ i, p (ω i)).lt_or_eq with hw | hw
  · refine mul_le_mul_of_nonneg_left ?_ hw.le
    have hpos : ∀ i, 0 < p (ω i) := fun i ↦ (hp0 _).lt_of_ne fun h ↦
      (prod_ne_zero_iff.1 hw.ne' i (mem_univ i)) h.symm
    have hle : S (pick S (Fin.tail ω)) ≤ S (pick S ω) := by
      unfold pick
      exact le_firstBest (fun k ↦ S (ω k)) _
    exact hmono _ _ (hpos _) (hpos _) hle
  · rw [← hw, zero_mul, zero_mul]

end Cslib.MachineLearning.SelectedScoreBias

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Fixed tolls for efficient parallel routes with affine latencies -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UniversalAffineTolls

open Finset

/-- **Equilibrium under fixed tolls.** On a finite parallel network, route $i$ has latency
$a_i x_i+b_i$ at its own load $x_i$ and toll $t_i$. An allocation of a given nonnegative
total demand is an equilibrium if every used route has a generalized cost no greater than
that of any other route. Toll payments are transfers, not part of social travel cost.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 8.1.3, p. 152, gives the used-route
cost comparison. This affine posted-toll convention is defined here. -/
def Wardrop {I : Type*} (a b t x : I → ℝ) :=
  ∀ i j, 0 < x i → a i * x i + b i + t i ≤ a j * x j + b j + t j

/-- **Exact social-cost gap at a marginal-cost allocation.** On finitely many routes with slopes
$a_i>0$, let $x,y≥0$ be allocations of the same total demand. Suppose marginal social cost
$2a_i x_i+b_i$ is at least $m$ on every route and equals $m$ on each route used by $x$. The
increase in total travel cost from $x$ to $y$ is the sum of $a_i(y_i-x_i)^2$ plus the sum of
$(2a_i x_i+b_i-m)y_i$. The second sum charges the flow $y$ with the excess of marginal cost at $x$
over $m$; it is not a travel cost. The allocation $x$ is the unique cost minimizer at its demand.
Tolls $t_i=K-b_i/2$ support $x$ at its demand for every common $K$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 8.1.7, p. 152, compares a Wardrop flow to
alternative routings. The affine social-cost identity and fixed tolls are proved here. -/
theorem efficient {I : Type*} [Fintype I] (a b x y : I → ℝ) (positive : ∀ i, 0 < a i)
    (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i) (mass : (∑ i, x i) = ∑ i, y i) (m K : ℝ) :
    let M := fun i => 2 * a i * x i + b i
    let cost := fun z : I → ℝ => ∑ i, z i * (a i * z i + b i)
    (∀ i, m ≤ M i) → (∀ i, 0 < x i → M i=m) →
      Wardrop a b (fun i => K - b i / 2) x ∧
      cost y - cost x = (∑ i, a i * (y i - x i) ^ 2)+∑ i, (M i - m) * y i ∧
      cost x ≤ cost y ∧ (cost x=cost y ↔ x=y) := by
  intro M cost lower used
  have term (i) : (M i - m) * x i=0 := by
    rcases (nx i).eq_or_lt with h | h
    · rw [← h, mul_zero]
    · rw [used i h, sub_self, zero_mul]
  have eq (i) : y i * (a i * y i + b i) - x i * (a i * x i + b i) =
      a i * (y i - x i) ^ 2 + (M i - m) * y i + m * (y i - x i) := by
    have z := term i; dsimp [M] at z ⊢; linarith
  have gap : cost y - cost x = (∑ i, a i * (y i - x i) ^ 2)+∑ i, (M i - m) * y i := by
    dsimp [cost]; rw [← sum_sub_distrib]
    simp_rw [eq, sum_add_distrib,← mul_sum, sum_sub_distrib, mass]; ring
  have n₁ (i) : 0 ≤ a i * (y i - x i) ^ 2 := mul_nonneg (positive i).le (sq_nonneg _)
  have n₂ (i) : 0 ≤ (M i - m) * y i := mul_nonneg (sub_nonneg.mpr (lower i)) (ny i)
  have u₁ := sum_nonneg (s := univ) fun i _ => n₁ i
  have u₂ := sum_nonneg (s := univ) fun i _ => n₂ i
  refine ⟨?_, gap, by linarith, ?_⟩
  · intro i j hi; have u := used i hi; have l := lower j; dsimp [M] at u l; linarith
  · constructor
    · intro h; have z : (∑ i, a i * (y i - x i) ^ 2)=0 := by linarith
      have e := (sum_eq_zero_iff_of_nonneg (fun i _ => n₁ i)).1 z
      funext i; have z := (mul_eq_zero.mp (e i (mem_univ _))).resolve_left (positive i).ne'
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp z)).symm
    · rintro rfl; rfl

/-- **Identification from a single fully used demand.** In a nonempty finite network, let
all route flows be positive at an allocation with equal marginal social costs. A fixed toll
vector supports that allocation exactly when $t_i+b_i/2$ is constant across routes. The
least supporting nonnegative vector in coordinate order is $(\max_j b_j-b_i)/2$. Thus
observing one fully used efficient flow identifies all demand-independent toll differences;
an inactive route would not yield this equality from that observation alone.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 8.1.3, p. 152, compares used routes.
The one-demand identification and least nonnegative toll are proved here. -/
theorem identify {I : Type*} [Fintype I] [Nonempty I] (a b x : I → ℝ) (pos : ∀ i, 0 < x i)
    (m : ℝ) (mc : ∀ i, 2 * a i * x i + b i = m) : let H := univ.sup' univ_nonempty b
    (∀ t, Wardrop a b t x ↔ ∃ K, ∀ i, t i=K - b i / 2) ∧
      IsLeast {t : I → ℝ | (∀ i, 0 ≤ t i) ∧ Wardrop a b t x} (fun i => (H - b i) / 2) := by
  intro H; obtain ⟨j, _, hit⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty b
  change H=b j at hit
  have id (t) : Wardrop a b t x ↔ ∃ K, ∀ i, t i=K - b i / 2 := by
    constructor
    · intro w; refine ⟨t j + b j / 2, ?_⟩; intro i
      linarith [w i j (pos i), w j i (pos j), mc i, mc j]
    · rintro ⟨K, h⟩ i k _; rw [h i, h k]; linarith [mc i, mc k]
  refine ⟨id,⟨⟨fun i => by have le : b i ≤ H := le_sup' b (mem_univ _); linarith,
    (id _).2 ⟨H / 2, fun i => by ring⟩⟩, ?_⟩⟩
  rintro t ⟨nn, w⟩ i; obtain ⟨K, h⟩ := (id t).1 w; linarith [nn j, h j, h i]

end MathlibExt.GameTheory.UniversalAffineTolls

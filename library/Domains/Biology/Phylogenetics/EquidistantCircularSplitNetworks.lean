/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Instances.Matrix
public import MathlibExt.Combinatorics.SimpleGraph.SplitDecompositionCanonicalDecompResidueEqZeroOfTreeLike
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Equidistant circular split networks

The taxa are the natural numbers $0, 1, \dots, n$: the root $0$ and the leaves $1, \dots, n$,
placed on a circle in the order $0, 1, \dots, n$. A split of the taxa is recorded by its side
that avoids the root, and it is circular for this order exactly when that side is an interval
$\{p, \dots, q\}$ with $1 \le p \le q \le n$. Its largest system, `completeSplitSystem n`,
takes every such interval except $\{1, \dots, n\}$, the split that cuts the root off. For a
split system `N` and weights `a`, `splitDistance N a x y` adds the weights of the splits of `N`
separating `x` from `y`. The weighting is equidistant (`IsEquidistant`) when all leaves are
equally far from the root, and `equidistantCone n N` collects the leaf-pair distance vectors
of the nonnegative equidistant weightings of `N`, a pointed cone in $\mathbb R^{\binom n2}$.

## Main results

* `card_completeSplitSystem`, `card_filter_completeSplitSystem`: for $n \ge 1$ the complete
  system has $\binom{n+1}2 - 1$ splits, and for $n = 0$ it has none; for $n \ge 2$, $n$ of them
  cut off one leaf.
* `facetInequalities_nonneg`: every point of the equidistant cone of a rooted circular split
  system satisfies the left, right, triangle and covering inequalities.
* `equidistantCone_complete_eq`: for $n \ne 2$ leaves, the equidistant cone of the complete
  system is the set of points satisfying these inequalities.
* `equidistantCone_isFaceOf`, `exists_eq_equidistantCone_of_isFaceOf`: the equidistant cones of
  the rooted circular split systems are exactly the faces of the cone of the complete system.
* `equidistantCone_two`, `facetInequalities_eq_empty_of_le_two`: with two leaves the cone is the
  half-line $\delta(1, 2) \ge 0$, and for at most two leaves the four families of inequalities
  have no members.
* `IsCircularSplitDistance.isKalmanson`: the distance function of a weighted circular split
  system satisfies the Kalmanson condition for its circular order.
* `chanRobbinsYuen_nonempty_and_isExposed`: the Chan–Robbins–Yuen polytope is a nonempty exposed
  face of the polytope of doubly stochastic matrices.

## References

* [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*][kagy2024equidistant]
* [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
  Geom. 9 (2025), 1–32 (not read; unverified)][kagy2025equidistant]
-/

public section

namespace Domains.Biology.Phylogenetics.EquidistantCircularSplitNetworks

open Finset

/-! ### Split systems and their distances -/

/-- The **complete circular split system** on the root $0$ and the leaves $1, \dots, n$, written
$KN_n$, with each split recorded by its side avoiding the root: all intervals $\{p, \dots, q\}$ with
$1 \le p \le q \le n$ except $\{1, \dots, n\}$.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Definition 2.10, p. 5, and
Definition 3.14, p. 14)][kagy2024equidistant]. -/
def completeSplitSystem (n : ℕ) : Finset (Finset ℕ) :=
  (((Icc 1 n ×ˢ Icc 1 n).filter fun pq => pq.1 ≤ pq.2 ∧ pq ≠ (1, n)).image
    fun pq => Icc pq.1 pq.2)

-- Unfolds `completeSplitSystem`, whose body importers cannot see.
theorem completeSplitSystem_def (n : ℕ) :
    completeSplitSystem n = (((Icc 1 n ×ˢ Icc 1 n).filter fun pq => pq.1 ≤ pq.2 ∧ pq ≠ (1, n)).image
      fun pq => Icc pq.1 pq.2) := by
  rw [completeSplitSystem]

-- Membership in `completeSplitSystem`, in arithmetic form.
theorem mem_completeSplitSystem {n : ℕ} {A : Finset ℕ} :
    A ∈ completeSplitSystem n ↔ ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ n ∧ (p, q) ≠ (1, n) ∧ Icc p q = A := by
  simp only [completeSplitSystem, mem_image, mem_filter, mem_product, mem_Icc, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨⟨⟨hp1, -⟩, -, hqn⟩, hpq, hne⟩, rfl⟩
    exact ⟨p, q, hp1, hpq, hqn, hne, rfl⟩
  · rintro ⟨p, q, hp1, hpq, hqn, hne, rfl⟩
    exact ⟨p, q, ⟨⟨⟨hp1, by omega⟩, by omega, hqn⟩, hpq, hne⟩, rfl⟩

/-- The **split distance** $\delta_{N,a}(x, y)$ for a finite family $N$ of finite sets of natural
numbers, each $A \in N$ standing for the split of the natural numbers into $A$ and its complement,
and for any real weights $a$ on these sets: the sum of the weights $a(A)$ of the members $A \in N$
that separate $x$ from $y$, that is, that contain exactly one of $x$ and $y$.

Source: introduced here, for the distance function $\delta_{N,a}$ of [B. Kagy and S. Sullivant,
*Equidistant Circular Split Networks* (Definitions 3.4, 3.5 and 3.7, pp.
10–11)][kagy2024equidistant], which is defined there for nonnegative weights on the splits of a
split system. -/
noncomputable def splitDistance (N : Finset (Finset ℕ)) (a : Finset ℕ → ℝ) (x y : ℕ) : ℝ :=
  ∑ A ∈ N, if (x ∈ A ↔ y ∈ A) then 0 else a A

-- Unfolds `splitDistance`.
theorem splitDistance_def (N : Finset (Finset ℕ)) (a : Finset ℕ → ℝ) (x y : ℕ) :
    splitDistance N a x y = ∑ A ∈ N, if (x ∈ A ↔ y ∈ A) then 0 else a A := by
  rw [splitDistance]

/-- For any real weights $a$ on a finite family $N$ of finite sets of natural numbers, each set
standing for a split of the taxa into its members and the others, the weighting is **equidistant**
for the leaves $1, \dots, n$ when every leaf $i$ lies at the same split distance
$\delta_{N,a}(0, i)$ from the root $0$, where $\delta_{N,a}(x, y)$ is the total weight of the
members of $N$ that contain exactly one of $x$ and $y$.

Source: introduced here, for the equidistance of $\delta_{N,a}$ in [B. Kagy and S. Sullivant,
*Equidistant Circular Split Networks* (Definition 3.10, p. 13)][kagy2024equidistant], which is
defined there for rooted circular split systems carrying nonnegative weights. -/
def IsEquidistant (n : ℕ) (N : Finset (Finset ℕ)) (a : Finset ℕ → ℝ) : Prop :=
  ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, splitDistance N a 0 i = splitDistance N a 0 j

-- Unfolds `IsEquidistant`.
theorem isEquidistant_iff {n : ℕ} {N : Finset (Finset ℕ)} {a : Finset ℕ → ℝ} :
    IsEquidistant n N a ↔
      ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, splitDistance N a 0 i = splitDistance N a 0 j :=
  Iff.rfl

/-- The pairs $(i, j)$ of leaves with $1 \le i < j \le n$.

Source: derived here. -/
def leafPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 < p.2

-- Membership in `leafPairs`, in arithmetic form.
theorem mem_leafPairs {n : ℕ} {p : ℕ × ℕ} : p ∈ leafPairs n ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n := by
  simp only [leafPairs, mem_filter, mem_product, mem_Icc]
  omega

/-- For natural numbers $i$ and $j$, the coordinate $\delta(i, j)$ of a real vector $\delta$ indexed
by the leaf pairs $1 \le i < j \le n$, as a linear functional; it is zero when $(i, j)$ is not such
a pair.

Source: derived here. -/
noncomputable def leafCoord (n i j : ℕ) : (leafPairs n → ℝ) →ₗ[ℝ] ℝ :=
  if h : (i, j) ∈ leafPairs n then LinearMap.proj ⟨(i, j), h⟩ else 0

/-- The split distance is additive in the weights (`Finset.sum_add_distrib` with `ite_add_ite`). -/
private theorem splitDistance_add (N : Finset (Finset ℕ)) (a b : Finset ℕ → ℝ) (x y : ℕ) :
    splitDistance N (a + b) x y = splitDistance N a x y + splitDistance N b x y := by
  simp only [splitDistance, Pi.add_apply, ← Finset.sum_add_distrib, ite_add_ite, add_zero]

/-- Scaling all weights by `c` scales the split distance by `c` (`Finset.mul_sum` with
`mul_ite`). -/
private theorem splitDistance_const_mul (N : Finset (Finset ℕ)) (c : ℝ) (a : Finset ℕ → ℝ)
    (x y : ℕ) : splitDistance N (fun A => c * a A) x y = c * splitDistance N a x y := by
  simp only [splitDistance, Finset.mul_sum, mul_ite, mul_zero]

/-- The **equidistant cone** $EDC_N$ of a finite family $N$ of finite sets of natural numbers, each
$A \in N$ standing for the split of the taxa (the root $0$ and the leaves $1, \dots, n$) into those
in $A$ and the others: the set of the vectors $(\delta_{N,a}(i, j))_{1 \le i < j \le n}$, indexed by
the leaf pairs, for the weightings $a \ge 0$ of $N$ that are equidistant, that is, under which all
leaves are equally far from the root. Here $\delta_{N,a}(x, y)$ is the total weight of the members
of $N$ that contain exactly one of $x$ and $y$. It is a pointed cone in the space
$\mathbb R^{\binom n2}$ of real vectors indexed by the $\binom n2$ leaf pairs.

Source: introduced here, for the equidistant cone of [B. Kagy and S. Sullivant, *Equidistant
Circular Split Networks* (Definitions 3.7, 3.10 and 3.12 and Proposition 3.13, pp.
11–13)][kagy2024equidistant], which is defined there for a rooted circular split system $N$. -/
noncomputable def equidistantCone (n : ℕ) (N : Finset (Finset ℕ)) :
    PointedCone ℝ (leafPairs n → ℝ) where
  carrier := {v | ∃ a : Finset ℕ → ℝ, (∀ A ∈ N, 0 ≤ a A) ∧ IsEquidistant n N a ∧
    ∀ p : leafPairs n, v p = splitDistance N a p.1.1 p.1.2}
  add_mem' := by
    rintro v w ⟨a, ha, hae, hav⟩ ⟨b, hb, hbe, hbw⟩
    refine ⟨a + b, fun A hA => add_nonneg (ha A hA) (hb A hA), fun i hi j hj => ?_,
      fun p => ?_⟩
    · rw [splitDistance_add, splitDistance_add, hae i hi j hj, hbe i hi j hj]
    · rw [Pi.add_apply, hav p, hbw p, splitDistance_add]
  zero_mem' := ⟨0, fun _ _ => le_rfl, fun _ _ _ _ => by simp [splitDistance],
    fun p => by simp [splitDistance]⟩
  smul_mem' := by
    rintro c v ⟨a, ha, hae, hav⟩
    refine ⟨fun A => (c : ℝ) * a A, fun A hA => mul_nonneg c.2 (ha A hA),
      fun i hi j hj => ?_, fun p => ?_⟩
    · rw [splitDistance_const_mul, splitDistance_const_mul, hae i hi j hj]
    · rw [Pi.smul_apply, ← Nonneg.coe_smul, smul_eq_mul, hav p, splitDistance_const_mul]

-- Unfolds membership in `equidistantCone`.
theorem mem_equidistantCone {n : ℕ} {N : Finset (Finset ℕ)} {v : leafPairs n → ℝ} :
    v ∈ equidistantCone n N ↔ ∃ a : Finset ℕ → ℝ, (∀ A ∈ N, 0 ≤ a A) ∧ IsEquidistant n N a ∧
      ∀ p : leafPairs n, v p = splitDistance N a p.1.1 p.1.2 :=
  Iff.rfl

/-- For finite families $N \subseteq N'$ of finite sets of natural numbers, each set standing for
the split of the root $0$ and the leaves $1, \dots, n$ into those in it and the others, the
equidistant cone $EDC_N$ is contained in $EDC_{N'}$. Here $EDC_M$, for $M = N$ or $M = N'$, is the
set of the vectors $(\delta_{M,a}(i, j))_{1 \le i < j \le n}$ for the weightings $a \ge 0$ of $M$
under which all leaves are equally far from the root, $\delta_{M,a}(s, t)$ being the total weight of
the members of $M$ that contain exactly one of $s$ and $t$.

Source: derived here. -/
theorem equidistantCone_mono {n : ℕ} {N N' : Finset (Finset ℕ)} (h : N ⊆ N') :
    equidistantCone n N ≤ equidistantCone n N' := by
  classical
  rintro v ⟨a, ha, hae, hav⟩
  have hd : ∀ x y, splitDistance N' (fun A => if A ∈ N then a A else 0) x y =
      splitDistance N a x y := by
    intro x y
    rw [splitDistance, splitDistance, ← sum_subset h]
    · refine sum_congr rfl fun A hA => ?_
      simp [hA]
    · intro A _ hA
      simp [hA]
  refine ⟨fun A => if A ∈ N then a A else 0, fun A _ => ?_, fun i hi j hj => ?_, fun p => ?_⟩
  · dsimp only
    split_ifs with hA
    · exact ha A hA
    · exact le_rfl
  · rw [hd, hd, hae i hi j hj]
  · rw [hav p, hd]

/-! ### The left, right, triangle and covering inequalities -/

/-- For a leaf pair $(i, j)$ with $1 \le i < j \le n$, the coordinate functional at $(i, j)$ sends a
real vector $\delta$ indexed by the leaf pairs to its coordinate $\delta(i, j)$. This is a corollary
of Mathlib's `LinearMap.proj_apply`.

Source: derived here. -/
theorem leafCoord_apply {n i j : ℕ} (h : (i, j) ∈ leafPairs n) (v : leafPairs n → ℝ) :
    leafCoord n i j v = v ⟨(i, j), h⟩ := by
  rw [leafCoord, dite_eq_left h, LinearMap.proj_apply]

-- `leafCoord` off the leaf pairs; with `leafCoord_apply` it unfolds `leafCoord`.
theorem leafCoord_of_notMem {n i j : ℕ} (h : (i, j) ∉ leafPairs n) : leafCoord n i j = 0 := by
  rw [leafCoord, dite_eq_right h]

/-- The **left, right, triangle and covering inequalities** for the leaves $1, \dots, n$, each
written $0 \le \ell(\delta)$ for a linear functional $\ell$ on real vectors $\delta$ indexed by the
leaf pairs, by moving all terms to the larger side: for every $i$ with $2 \le i \le n - 1$ the three
conditions $\delta(1, i) \le \delta(1, i + 1)$ (left), $\delta(i, n) \le \delta(i - 1, n)$ (right)
and $\delta(i - 1, i + 1) \le \delta(i - 1, i) + \delta(i, i + 1)$ (triangle), and for all $i < j$
with $2 \le i < j \le n - 1$ the condition
$\delta(i, j) + \delta(i - 1, j + 1) \le \delta(i, j + 1) + \delta(i - 1, j)$ (covering).

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Theorem 4.1, p.
15)][kagy2024equidistant].

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
Geom. 9 (2025) (Theorem 4.1, numbered as in arXiv:2402.11032)
(not read; unverified)][kagy2025equidistant]. -/
def facetInequalities (n : ℕ) : Set ((leafPairs n → ℝ) →ₗ[ℝ] ℝ) :=
  {ℓ | (∃ i ∈ Icc 2 (n - 1), ℓ = leafCoord n 1 (i + 1) - leafCoord n 1 i) ∨
    (∃ i ∈ Icc 2 (n - 1), ℓ = leafCoord n (i - 1) n - leafCoord n i n) ∨
    (∃ i ∈ Icc 2 (n - 1),
      ℓ = leafCoord n (i - 1) i + leafCoord n i (i + 1) - leafCoord n (i - 1) (i + 1)) ∨
    (∃ i j, 2 ≤ i ∧ i < j ∧ j ≤ n - 1 ∧
      ℓ = leafCoord n i (j + 1) + leafCoord n (i - 1) j - leafCoord n i j -
        leafCoord n (i - 1) (j + 1))}

-- Unfolds membership in `facetInequalities`.
theorem mem_facetInequalities {n : ℕ} {ℓ : (leafPairs n → ℝ) →ₗ[ℝ] ℝ} :
    ℓ ∈ facetInequalities n ↔
      (∃ i ∈ Icc 2 (n - 1), ℓ = leafCoord n 1 (i + 1) - leafCoord n 1 i) ∨
      (∃ i ∈ Icc 2 (n - 1), ℓ = leafCoord n (i - 1) n - leafCoord n i n) ∨
      (∃ i ∈ Icc 2 (n - 1),
        ℓ = leafCoord n (i - 1) i + leafCoord n i (i + 1) - leafCoord n (i - 1) (i + 1)) ∨
      (∃ i j, 2 ≤ i ∧ i < j ∧ j ≤ n - 1 ∧
        ℓ = leafCoord n i (j + 1) + leafCoord n (i - 1) j - leafCoord n i j -
          leafCoord n (i - 1) (j + 1)) :=
  Iff.rfl

/-- **The left, right, triangle and covering inequalities hold on the equidistant cone of every
rooted circular split system.** Write $KN_n$ for the complete circular split system on the root $0$
and the leaves $1, \dots, n$: its splits, each recorded by its side avoiding the root, are the
intervals $\{p, \dots, q\}$ with $1 \le p \le q \le n$ other than $\{1, \dots, n\}$. Let
$N \subseteq KN_n$ be any rooted circular split system, and write $EDC_M$, for $M = N$ or
$M = KN_n$, for the equidistant cone of $M$: the set of the vectors
$(\delta_{M,a}(i, j))_{1 \le i < j \le n}$ for the weightings $a \ge 0$ of $M$ under which all
leaves are equally far from the root, $\delta_{M,a}(s, t)$ being the total weight of the members of
$M$ that contain exactly one of $s$ and $t$. Every point $\delta$ of $EDC_N$ satisfies, for every
$i$ with $2 \le i \le n - 1$ the three conditions $\delta(1, i) \le \delta(1, i + 1)$ (left),
$\delta(i, n) \le \delta(i - 1, n)$ (right) and
$\delta(i - 1, i + 1) \le \delta(i - 1, i) + \delta(i, i + 1)$ (triangle), and for all $i < j$ with
$2 \le i < j \le n - 1$ the condition
$\delta(i, j) + \delta(i - 1, j + 1) \le \delta(i, j + 1) + \delta(i - 1, j)$ (covering).

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Lemma 4.4 and Theorem 4.1,
p. 15)][kagy2024equidistant], stated there for $KN_n$; the extension to every $N \subseteq KN_n$ is
derived here.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
Geom. 9 (2025) (Theorem 4.1, numbered as in arXiv:2402.11032)
(not read; unverified)][kagy2025equidistant]. -/
theorem facetInequalities_nonneg {n : ℕ} {N : Finset (Finset ℕ)}
    (hN : N ⊆ completeSplitSystem n) {v : leafPairs n → ℝ} (hv : v ∈ equidistantCone n N)
    {ℓ : (leafPairs n → ℝ) →ₗ[ℝ] ℝ} (hℓ : ℓ ∈ facetInequalities n) : 0 ≤ ℓ v := by
  obtain ⟨a, ha, hae, hav⟩ := hv
  have hint : ∀ A ∈ N, ∃ p q, 1 ≤ p ∧ A = Icc p q := fun A hA => by
    obtain ⟨p, q, hp, -, -, -, rfl⟩ := mem_completeSplitSystem.1 (hN hA)
    exact ⟨p, q, hp, rfl⟩
  have hc : ∀ i j, 1 ≤ i → i < j → j ≤ n → leafCoord n i j v = splitDistance N a i j := by
    intro i j hi hij hj
    have h : (i, j) ∈ leafPairs n := by simp [leafPairs]; omega
    rw [leafCoord_apply h, hav]
  rcases hℓ with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, j, hi, hij, hj, rfl⟩
  · simp only [mem_Icc] at hi
    have h0 := hae i (by simp; omega) (i + 1) (by simp; omega)
    simp only [LinearMap.sub_apply]
    rw [hc 1 (i + 1) le_rfl (by omega) (by omega), hc 1 i le_rfl (by omega) (by omega)]
    suffices 0 ≤ splitDistance N a 1 (i + 1) - splitDistance N a 1 i +
        (splitDistance N a 0 i - splitDistance N a 0 (i + 1)) by linarith
    simp only [splitDistance, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_nonneg fun A hA => ?_
    obtain ⟨p, q, hp, rfl⟩ := hint A hA
    have := ha _ hA
    simp only [mem_Icc]
    split_ifs <;> first | linarith | (exfalso; omega)
  · simp only [mem_Icc] at hi
    have h0 := hae i (by simp; omega) (i - 1) (by simp; omega)
    simp only [LinearMap.sub_apply]
    rw [hc (i - 1) n (by omega) (by omega) le_rfl, hc i n (by omega) (by omega) le_rfl]
    suffices 0 ≤ splitDistance N a (i - 1) n - splitDistance N a i n +
        (splitDistance N a 0 i - splitDistance N a 0 (i - 1)) by linarith
    simp only [splitDistance, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_nonneg fun A hA => ?_
    obtain ⟨p, q, hp, rfl⟩ := hint A hA
    have := ha _ hA
    simp only [mem_Icc]
    split_ifs <;> first | linarith | (exfalso; omega)
  · simp only [mem_Icc] at hi
    simp only [LinearMap.sub_apply, LinearMap.add_apply]
    rw [hc (i - 1) i (by omega) (by omega) (by omega), hc i (i + 1) (by omega) (by omega)
      (by omega), hc (i - 1) (i + 1) (by omega) (by omega) (by omega)]
    simp only [splitDistance, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_nonneg fun A hA => ?_
    obtain ⟨p, q, hp, rfl⟩ := hint A hA
    have := ha _ hA
    simp only [mem_Icc]
    split_ifs <;> first | linarith | (exfalso; omega)
  · simp only [LinearMap.sub_apply, LinearMap.add_apply]
    rw [hc i (j + 1) (by omega) (by omega) (by omega), hc (i - 1) j (by omega) (by omega)
      (by omega), hc i j (by omega) (by omega) (by omega),
      hc (i - 1) (j + 1) (by omega) (by omega) (by omega)]
    simp only [splitDistance, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_nonneg fun A hA => ?_
    obtain ⟨p, q, hp, rfl⟩ := hint A hA
    have := ha _ hA
    simp only [mem_Icc]
    split_ifs <;> first | linarith | (exfalso; omega)

/-! ### Recovering the weights from the distances -/

/-
How the weights are recovered.

Write $r(x)$ for $\delta(0, x)$, how far $x$ lies from the root, and $m(x, y)$ for the total
weight of the splits whose root-free side holds both $x$ and $y$. A split avoiding the root
separates $x$ from $y$ exactly when it holds one of them, so
$\delta(x, y) = r(x) + r(y) - 2 m(x, y)$. For an interval split, the indicator combinations of
the four inequalities are nonnegative, which gives `facetInequalities_nonneg`. Conversely, from
a point $\delta$ satisfying the inequalities, put $c = \delta(1, n)/2$ and, for
$0 \le x \le y \le n + 1$, $m(x, y) = 0$ when $x = 0$ or $y = n + 1$, and otherwise $m(x, x) = c$
and $m(x, y) = c - \delta(x, y)/2$ for $x < y$; the weight of $\{p, \dots, q\}$ is the mixed
difference $m(p, q) - m(p - 1, q) - m(p, q + 1) + m(p - 1, q + 1)$, which telescopes back to $m$.
-/

/-- The index pairs `(p, q)` with `1 ≤ p ≤ q ≤ n` of the intervals of leaves. -/
private def intervalIndex (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun pq => pq.1 ≤ pq.2

private theorem eq_of_Icc_eq {p q p' q' : ℕ} (h : p ≤ q) (he : Icc p q = Icc p' q') :
    p = p' ∧ q = q' :=
  (Set.Icc_eq_Icc_iff h).mp (by rw [← coe_Icc, ← coe_Icc, he])

private theorem sum_completeSplitSystem (n : ℕ) (f : Finset ℕ → ℝ) :
    ∑ A ∈ completeSplitSystem n, f A =
      ∑ pq ∈ (intervalIndex n).erase (1, n), f (Icc pq.1 pq.2) := by
  have hset : completeSplitSystem n =
      ((intervalIndex n).erase (1, n)).image fun pq => Icc pq.1 pq.2 := by
    simp only [completeSplitSystem]
    congr 1
    ext ⟨p, q⟩
    simp only [intervalIndex, mem_filter, mem_erase, mem_product]
    tauto
  rw [hset, sum_image]
  intro pq hpq pq' hpq' he
  simp only [intervalIndex, coe_erase, Set.mem_sdiff, mem_coe, mem_filter] at hpq hpq'
  have := eq_of_Icc_eq hpq.1.2 he
  exact Prod.ext this.1 this.2

/-- The values `m(x, y)` read off a point `v`, with `c = leafCoord n 1 n v / 2`: `0` if `x = 0` or
`y > n`; otherwise `c` if `x = y`, and `c - leafCoord n x y v / 2` if `x ≠ y`, where
`leafCoord n x y v` is `0` unless `(x, y)` is a leaf pair. -/
private noncomputable def mixVal (n : ℕ) (v : leafPairs n → ℝ) (x y : ℕ) : ℝ :=
  if x = 0 ∨ n < y then 0
  else if x = y then leafCoord n 1 n v / 2 else leafCoord n 1 n v / 2 - leafCoord n x y v / 2

/-- The mixed difference
`mixVal n v p q - mixVal n v (p - 1) q - mixVal n v p (q + 1) + mixVal n v (p - 1) (q + 1)`, with
natural-number subtraction. -/
private noncomputable def mixWeight (n : ℕ) (v : leafPairs n → ℝ) (p q : ℕ) : ℝ :=
  mixVal n v p q - mixVal n v (p - 1) q - mixVal n v p (q + 1) + mixVal n v (p - 1) (q + 1)

private theorem mixVal_zero {n : ℕ} (v : leafPairs n → ℝ) (y : ℕ) : mixVal n v 0 y = 0 := by
  simp [mixVal]

private theorem mixVal_succ {n : ℕ} (v : leafPairs n → ℝ) (x : ℕ) :
    mixVal n v x (n + 1) = 0 := by
  simp [mixVal]

private theorem mixVal_diag {n : ℕ} (v : leafPairs n → ℝ) {x : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n) :
    mixVal n v x x = leafCoord n 1 n v / 2 := by
  simp only [mixVal]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem mixVal_lt {n : ℕ} (v : leafPairs n → ℝ) {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (hy : y ≤ n) : mixVal n v x y = leafCoord n 1 n v / 2 - leafCoord n x y v / 2 := by
  simp only [mixVal]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem sum_Icc_sub_succ (g : ℕ → ℝ) {n y : ℕ} (h : y ≤ n) :
    ∑ q ∈ Icc y n, (g q - g (q + 1)) = g y - g (n + 1) := by
  have := sum_Icc_sub h g
  rw [show ∑ q ∈ Icc y n, (g q - g (q + 1)) = -∑ q ∈ Icc y n, (g (q + 1) - g q) by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring, this]
  ring

private theorem sum_Icc_sub_pred (h : ℕ → ℝ) (x : ℕ) :
    ∑ p ∈ Icc 1 x, (h p - h (p - 1)) = h x - h 0 := by
  rw [← sum_range_sub h x, range_eq_Ico, ← Ico_add_one_right_eq_Icc]
  have := sum_Ico_add' (fun p => h p - h (p - 1)) 0 x 1
  simp only [Nat.add_sub_cancel, zero_add] at this
  exact this.symm

private theorem sum_box_mixWeight {n : ℕ} (v : leafPairs n → ℝ) (x : ℕ) {y : ℕ} (hy : y ≤ n) :
    ∑ p ∈ Icc 1 x, ∑ q ∈ Icc y n, mixWeight n v p q = mixVal n v x y := by
  have inner : ∀ p, ∑ q ∈ Icc y n, mixWeight n v p q =
      (mixVal n v p y - mixVal n v p (n + 1)) -
        (mixVal n v (p - 1) y - mixVal n v (p - 1) (n + 1)) := by
    intro p
    have := sum_Icc_sub_succ (fun q => mixVal n v p q - mixVal n v (p - 1) q) hy
    rw [← sub_sub_sub_comm, ← this]
    refine sum_congr rfl fun q _ => ?_
    simp only [mixWeight]
    ring
  rw [sum_congr rfl fun p _ => inner p,
    sum_Icc_sub_pred (fun p => mixVal n v p y - mixVal n v p (n + 1)) x]
  simp [mixVal_zero, mixVal_succ]

private theorem sum_intervalIndex_box {n : ℕ} (w : ℕ → ℕ → ℝ) {x y : ℕ} (hxy : x ≤ y)
    (hxn : x ≤ n) (hy : 1 ≤ y) :
    ∑ pq ∈ intervalIndex n, (if pq.1 ≤ x ∧ y ≤ pq.2 then w pq.1 pq.2 else 0) =
      ∑ p ∈ Icc 1 x, ∑ q ∈ Icc y n, w p q := by
  rw [← sum_filter]
  have : (intervalIndex n).filter (fun pq => pq.1 ≤ x ∧ y ≤ pq.2) = Icc 1 x ×ˢ Icc y n := by
    ext ⟨p, q⟩
    simp only [intervalIndex, mem_filter, mem_product, mem_Icc]
    omega
  rw [this, sum_product]

/-- The weights read off a point `v`: a set `A` gets `mixWeight n v p q` if `A = {p, …, q}` with
`1 ≤ p ≤ q ≤ n`, and `0` if `A` is no such interval. -/
private noncomputable def recWeight (n : ℕ) (v : leafPairs n → ℝ) (A : Finset ℕ) : ℝ :=
  ∑ pq ∈ (intervalIndex n).filter (fun pq => Icc pq.1 pq.2 = A), mixWeight n v pq.1 pq.2

private theorem recWeight_Icc {n : ℕ} (v : leafPairs n → ℝ) {pq : ℕ × ℕ}
    (hpq : pq ∈ intervalIndex n) : recWeight n v (Icc pq.1 pq.2) = mixWeight n v pq.1 pq.2 := by
  rw [recWeight, sum_eq_single_of_mem pq (by simp [hpq])]
  intro pq' hpq' hne
  simp only [intervalIndex, mem_filter, mem_product, mem_Icc] at hpq hpq'
  have := eq_of_Icc_eq hpq'.1.2 hpq'.2
  exact absurd (Prod.ext this.1 this.2) hne

private theorem mixWeight_one_last {n : ℕ} (hn : 2 ≤ n) (v : leafPairs n → ℝ) :
    mixWeight n v 1 n = 0 := by
  rw [mixWeight, mixVal_lt v le_rfl (by omega) le_rfl, show (1 : ℕ) - 1 = 0 from rfl,
    mixVal_zero, mixVal_zero, mixVal_succ]
  ring

private theorem splitDistance_recWeight {n : ℕ} (hn : 2 ≤ n) (v : leafPairs n → ℝ) (x y : ℕ) :
    splitDistance (completeSplitSystem n) (recWeight n v) x y =
      ∑ pq ∈ intervalIndex n,
        if (x ∈ Icc pq.1 pq.2 ↔ y ∈ Icc pq.1 pq.2) then 0 else mixWeight n v pq.1 pq.2 := by
  rw [splitDistance, sum_completeSplitSystem, ← sum_erase (intervalIndex n) (a := (1, n))]
  · exact sum_congr rfl fun pq hpq => by rw [recWeight_Icc v (mem_of_mem_erase hpq)]
  · simp only [mixWeight_one_last hn v]
    split_ifs <;> rfl

private theorem splitDistance_recWeight_root {n : ℕ} (hn : 2 ≤ n) (v : leafPairs n → ℝ) {x : ℕ}
    (hx : 1 ≤ x) (hxn : x ≤ n) :
    splitDistance (completeSplitSystem n) (recWeight n v) 0 x = leafCoord n 1 n v / 2 := by
  rw [splitDistance_recWeight hn, sum_congr rfl fun pq hpq => ?_,
    sum_intervalIndex_box (mixWeight n v) le_rfl hxn hx, sum_box_mixWeight v x hxn,
    mixVal_diag v hx hxn]
  have : 1 ≤ pq.1 := by
    simp only [intervalIndex, mem_filter, mem_product, mem_Icc] at hpq
    omega
  simp only [mem_Icc]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem splitDistance_recWeight_leaf {n : ℕ} (hn : 2 ≤ n) (v : leafPairs n → ℝ)
    {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ n) :
    splitDistance (completeSplitSystem n) (recWeight n v) x y = leafCoord n x y v := by
  have key : ∀ pq ∈ intervalIndex n,
      (if (x ∈ Icc pq.1 pq.2 ↔ y ∈ Icc pq.1 pq.2) then 0 else mixWeight n v pq.1 pq.2) =
        (if pq.1 ≤ x ∧ x ≤ pq.2 then mixWeight n v pq.1 pq.2 else 0) +
          (if pq.1 ≤ y ∧ y ≤ pq.2 then mixWeight n v pq.1 pq.2 else 0) -
            2 * (if pq.1 ≤ x ∧ y ≤ pq.2 then mixWeight n v pq.1 pq.2 else 0) := by
    intro pq _
    simp only [mem_Icc]
    split_ifs <;> first | (exfalso; omega) | ring
  rw [splitDistance_recWeight hn, sum_congr rfl key, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_intervalIndex_box _ le_rfl (by omega) hx, sum_intervalIndex_box _ le_rfl hy (by omega),
    sum_intervalIndex_box _ hxy.le (by omega) (by omega), sum_box_mixWeight v x (by omega),
    sum_box_mixWeight v y hy, sum_box_mixWeight v x hy, mixVal_diag v hx (by omega),
    mixVal_diag v (by omega) hy, mixVal_lt v hx hxy hy]
  ring

private theorem equidistantCone_complete_eq_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (equidistantCone n (completeSplitSystem n) : Set (leafPairs n → ℝ)) =
      {v | ∀ ℓ ∈ facetInequalities n, 0 ≤ ℓ v} := by
  ext v
  refine ⟨fun hv ℓ hℓ => facetInequalities_nonneg subset_rfl hv hℓ, fun hv => ?_⟩
  have hL : ∀ i, 2 ≤ i → i ≤ n - 1 → leafCoord n 1 i v ≤ leafCoord n 1 (i + 1) v :=
    fun i h1 h2 => by
      have := hv _ (Or.inl ⟨i, by simp only [mem_Icc]; omega, rfl⟩)
      simp only [LinearMap.sub_apply] at this
      linarith
  have hR : ∀ i, 2 ≤ i → i ≤ n - 1 → leafCoord n i n v ≤ leafCoord n (i - 1) n v :=
    fun i h1 h2 => by
      have := hv _ (Or.inr (Or.inl ⟨i, by simp only [mem_Icc]; omega, rfl⟩))
      simp only [LinearMap.sub_apply] at this
      linarith
  have hT : ∀ i, 2 ≤ i → i ≤ n - 1 →
      leafCoord n (i - 1) (i + 1) v ≤ leafCoord n (i - 1) i v + leafCoord n i (i + 1) v :=
    fun i h1 h2 => by
      have := hv _ (Or.inr (Or.inr (Or.inl ⟨i, by simp only [mem_Icc]; omega, rfl⟩)))
      simp only [LinearMap.sub_apply, LinearMap.add_apply] at this
      linarith
  have hC : ∀ i j, 2 ≤ i → i < j → j ≤ n - 1 →
      leafCoord n i j v + leafCoord n (i - 1) (j + 1) v ≤
        leafCoord n i (j + 1) v + leafCoord n (i - 1) j v :=
    fun i j h1 h2 h3 => by
      have := hv _ (Or.inr (Or.inr (Or.inr ⟨i, j, h1, h2, h3, rfl⟩)))
      simp only [LinearMap.sub_apply, LinearMap.add_apply] at this
      linarith
  -- the weights of the intervals other than `{1}`, `{n}` and `{1, …, n}` are slacks
  have hw : ∀ p q, 1 ≤ p → p ≤ q → q ≤ n → (p, q) ≠ (1, 1) → (p, q) ≠ (n, n) →
      (p, q) ≠ (1, n) → 0 ≤ mixWeight n v p q := by
    intro p q hp hpq hq h11 hnn h1n
    simp only [ne_eq, Prod.mk.injEq] at h11 hnn h1n
    rw [mixWeight]
    rcases Nat.lt_or_ge 1 p with hp1 | hp1
    · rcases Nat.lt_or_ge q n with hqn | hqn
      · rcases Nat.lt_or_ge p q with hpq' | hpq'
        · rw [mixVal_lt v hp hpq' hq, mixVal_lt v (by omega) (by omega) hq,
            mixVal_lt v hp (by omega) (by omega), mixVal_lt v (by omega) (by omega) (by omega)]
          linarith [hC p q hp1 hpq' (by omega)]
        · obtain rfl : p = q := by omega
          rw [mixVal_diag v hp hq, mixVal_lt v (by omega) (by omega) hq,
            mixVal_lt v hp (by omega) (by omega), mixVal_lt v (by omega) (by omega) (by omega)]
          linarith [hT p hp1 (by omega)]
      · obtain rfl : q = n := by omega
        rw [mixVal_lt v hp (by omega) le_rfl, mixVal_lt v (by omega) (by omega) le_rfl,
          mixVal_succ, mixVal_succ]
        linarith [hR p hp1 (by omega)]
    · obtain rfl : p = 1 := by omega
      rw [show (1 : ℕ) - 1 = 0 from rfl, mixVal_zero, mixVal_zero,
        mixVal_lt v le_rfl (by omega) (by omega), mixVal_lt v le_rfl (by omega) (by omega)]
      linarith [hL q (by omega) (by omega)]
  have hsplit : ∀ f : ℕ → ℝ, ∑ q ∈ Icc 1 n, f q = f 1 + ∑ q ∈ Icc 2 n, f q := fun f => by
    rw [show Icc 1 n = insert 1 (Icc 2 n) by ext; simp only [mem_insert, mem_Icc]; omega,
      sum_insert (by simp)]
  have hsplit' : ∀ f : ℕ → ℝ, ∑ p ∈ Icc 1 n, f p = ∑ p ∈ Icc 1 (n - 1), f p + f n := fun f => by
    rw [show Icc 1 n = insert n (Icc 1 (n - 1)) by ext; simp only [mem_insert, mem_Icc]; omega,
      sum_insert (by simp; omega), add_comm]
  -- the weight of `{1}`
  have h11 : 0 ≤ mixWeight n v 1 1 := by
    have e1 := sum_box_mixWeight v 1 (by omega : 1 ≤ n)
    have e2 := sum_box_mixWeight v 2 (by omega : 2 ≤ n)
    rw [mixVal_diag v le_rfl (by omega)] at e1
    rw [mixVal_diag v (by omega) (by omega)] at e2
    rw [show Icc 1 1 = {1} from rfl, sum_singleton, hsplit] at e1
    rw [show Icc 1 2 = {1, 2} by decide, sum_pair (by omega)] at e2
    have : mixWeight n v 1 1 = ∑ q ∈ Icc 2 n, mixWeight n v 2 q := by linarith
    rw [this]
    exact sum_nonneg fun q hq => by
      simp only [mem_Icc] at hq
      exact hw 2 q (by omega) hq.1 hq.2 (by simp) (by simp; omega) (by simp)
  -- the weight of `{n}`
  have hnn : 0 ≤ mixWeight n v n n := by
    have e1 := sum_box_mixWeight v n (le_refl n)
    have e2 := sum_box_mixWeight v (n - 1) (by omega : n - 1 ≤ n)
    rw [mixVal_diag v (by omega) le_rfl] at e1
    rw [mixVal_diag v (by omega) (by omega)] at e2
    rw [show Icc n n = {n} by simp, sum_comm, sum_singleton, hsplit'] at e1
    rw [show Icc (n - 1) n = {n - 1, n} by
      ext; simp only [mem_Icc, mem_insert, mem_singleton]; omega] at e2
    simp only [sum_pair (show n - 1 ≠ n by omega), sum_add_distrib] at e2
    have : mixWeight n v n n = ∑ p ∈ Icc 1 (n - 1), mixWeight n v p (n - 1) := by linarith
    rw [this]
    exact sum_nonneg fun p hp => by
      simp only [mem_Icc] at hp
      exact hw p (n - 1) hp.1 hp.2 (by omega) (by simp; omega) (by simp; omega) (by simp; omega)
  refine ⟨recWeight n v, fun A hA => ?_, fun i hi j hj => ?_, fun p => ?_⟩
  · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hA
    simp only [mem_filter, mem_product, mem_Icc, ne_eq] at hpq
    rw [recWeight_Icc v (by simp only [intervalIndex, mem_filter, mem_product, mem_Icc]; omega)]
    by_cases e11 : (p, q) = (1, 1)
    · simp only [Prod.mk.injEq] at e11
      rw [e11.1, e11.2]
      exact h11
    by_cases enn : (p, q) = (n, n)
    · simp only [Prod.mk.injEq] at enn
      rw [enn.1, enn.2]
      exact hnn
    exact hw p q hpq.1.1.1 hpq.2.1 hpq.1.2.2 e11 enn hpq.2.2
  · simp only [mem_Icc] at hi hj
    rw [splitDistance_recWeight_root (by omega) v hi.1 hi.2,
      splitDistance_recWeight_root (by omega) v hj.1 hj.2]
  · obtain ⟨⟨x, y⟩, hxy⟩ := p
    have h := hxy
    simp only [leafPairs, mem_filter, mem_product, mem_Icc] at h
    rw [splitDistance_recWeight_leaf (by omega) v h.1.1.1 h.2 h.1.2.2, leafCoord_apply hxy]

/-- For $n \le 2$ leaves there is no left, right, triangle or covering inequality. Those
inequalities are indexed as follows: for every $i$ with $2 \le i \le n - 1$ the three conditions
$\delta(1, i) \le \delta(1, i + 1)$ (left), $\delta(i, n) \le \delta(i - 1, n)$ (right) and
$\delta(i - 1, i + 1) \le \delta(i - 1, i) + \delta(i, i + 1)$ (triangle), and for all $i < j$ with
$2 \le i < j \le n - 1$ the condition
$\delta(i, j) + \delta(i - 1, j + 1) \le \delta(i, j + 1) + \delta(i - 1, j)$ (covering).

Source: derived here. -/
theorem facetInequalities_eq_empty_of_le_two {n : ℕ} (hn : n ≤ 2) : facetInequalities n = ∅ := by
  ext ℓ
  simp only [facetInequalities, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro (⟨i, hi, -⟩ | ⟨i, hi, -⟩ | ⟨i, hi, -⟩ | ⟨i, j, hi, hij, hj, -⟩)
  all_goals first | (rw [mem_Icc] at hi; omega) | omega

/-- **Inequality description of the equidistant cone of the complete circular split system.** Let
$n \ne 2$. Write $KN_n$ for the complete circular split system on the root $0$ and the leaves
$1, \dots, n$: its splits, each recorded by its side avoiding the root, are the intervals
$\{p, \dots, q\}$ with $1 \le p \le q \le n$ other than $\{1, \dots, n\}$. Its equidistant cone
$EDC_{KN_n}$, the set of the vectors $(\delta_{KN_n,a}(i, j))_{1 \le i < j \le n}$ for the
weightings $a \ge 0$ of its splits under which all leaves are equally far from the root, where
$\delta_{KN_n,a}(s, t)$ is the total weight of the splits that contain exactly one of $s$ and $t$,
consists of the real vectors $\delta$ indexed by the leaf pairs that satisfy, for every $i$ with
$2 \le i \le n - 1$ the three conditions $\delta(1, i) \le \delta(1, i + 1)$ (left),
$\delta(i, n) \le \delta(i - 1, n)$ (right) and
$\delta(i - 1, i + 1) \le \delta(i - 1, i) + \delta(i, i + 1)$ (triangle), and for all $i < j$ with
$2 \le i < j \le n - 1$ the condition
$\delta(i, j) + \delta(i - 1, j + 1) \le \delta(i, j + 1) + \delta(i - 1, j)$ (covering). The value
$n = 2$ is excluded: for $n = 2$ there is no left, right, triangle or covering inequality, while
$EDC_{KN_2}$ is the half-line $\delta(1, 2) \ge 0$.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Theorem 4.1, p.
15)][kagy2024equidistant].

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
Geom. 9 (2025) (Theorem 4.1, numbered as in arXiv:2402.11032)
(not read; unverified)][kagy2025equidistant]. -/
theorem equidistantCone_complete_eq {n : ℕ} (hn : n ≠ 2) :
    (equidistantCone n (completeSplitSystem n) : Set (leafPairs n → ℝ)) =
      {v | ∀ ℓ ∈ facetInequalities n, 0 ≤ ℓ v} := by
  rcases Nat.lt_or_ge n 2 with hn1 | hn3
  · have h0 : ∀ v : leafPairs n → ℝ, v = 0 := fun v => funext fun p => by
      have := p.2
      simp only [leafPairs, mem_filter, mem_product, mem_Icc] at this
      omega
    rw [facetInequalities_eq_empty_of_le_two hn1.le]
    ext v
    rw [h0 v]
    simp only [SetLike.mem_coe, zero_mem, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      false_implies, implies_true]
  · exact equidistantCone_complete_eq_of_three_le (by omega)

/-! ### Faces -/

/-- For `n ≥ 2`, if `a` is an equidistant weighting (any real weights) of the complete system
whose split distances on the leaf pairs are `v`, then each split `{p, …, q}` of the complete
system, `1 ≤ p ≤ q ≤ n` with `(p, q) ≠ (1, n)`, has weight `mixWeight n v p q`. -/
private theorem weight_eq_mixWeight {n : ℕ} (hn : 2 ≤ n) {v : leafPairs n → ℝ}
    {a : Finset ℕ → ℝ} (hae : IsEquidistant n (completeSplitSystem n) a)
    (hav : ∀ p : leafPairs n, v p = splitDistance (completeSplitSystem n) a p.1.1 p.1.2)
    {p q : ℕ} (hpq : (p, q) ∈ (intervalIndex n).erase (1, n)) :
    a (Icc p q) = mixWeight n v p q := by
  classical
  set K := completeSplitSystem n
  let m : ℕ → ℕ → ℝ := fun x y => ∑ A ∈ K, if x ∈ A ∧ y ∈ A then a A else 0
  have hK : ∀ A ∈ K, ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ n ∧ A = Icc p q := fun A hA => by
    obtain ⟨p, q, hp, hpq, hqn, -, rfl⟩ := mem_completeSplitSystem.1 hA
    exact ⟨p, q, hp, hpq, hqn, rfl⟩
  have hroot : ∀ x, splitDistance K a 0 x = m x x := fun x => sum_congr rfl fun A hA => by
    obtain ⟨p, q, hp, -, -, rfl⟩ := hK A hA
    simp only [mem_Icc]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hleaf : ∀ x y, splitDistance K a x y = m x x + m y y - 2 * m x y := fun x y => by
    simp only [splitDistance, m, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun A _ => ?_
    split_ifs <;> first | (exfalso; tauto) | ring1
  have hm0 : ∀ y, m 0 y = 0 := fun y => sum_eq_zero fun A hA => by
    obtain ⟨p, q, hp, -, -, rfl⟩ := hK A hA
    simp only [mem_Icc]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hmn : ∀ x, m x (n + 1) = 0 := fun x => sum_eq_zero fun A hA => by
    obtain ⟨p, q, -, -, hq, rfl⟩ := hK A hA
    simp only [mem_Icc]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hm1n : m 1 n = 0 := sum_eq_zero fun A hA => by
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hA
    simp only [mem_filter, mem_product, mem_Icc, ne_eq, Prod.mk.injEq] at hpq
    simp only [mem_Icc]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hc : ∀ x, 1 ≤ x → x ≤ n → m x x = leafCoord n 1 n v / 2 := by
    intro x hx hxn
    have h1 : (1, n) ∈ leafPairs n := by simp [leafPairs]; omega
    have e : leafCoord n 1 n v = m 1 1 + m n n - 2 * m 1 n := by
      rw [leafCoord_apply h1, hav, hleaf]
    have r1 : m 1 1 = m x x := by
      rw [← hroot, ← hroot, hae 1 (by simp; omega) x (by simp; omega)]
    have rn : m n n = m x x := by
      rw [← hroot, ← hroot, hae n (by simp; omega) x (by simp; omega)]
    rw [e, r1, rn, hm1n]
    ring
  have hmix : ∀ x y, (x = 0 ∨ y = n + 1 ∨ (1 ≤ x ∧ x ≤ y ∧ y ≤ n)) →
      mixVal n v x y = m x y := by
    rintro x y (rfl | rfl | ⟨hx, hxy, hy⟩)
    · rw [mixVal_zero, hm0]
    · rw [mixVal_succ, hmn]
    · rcases hxy.lt_or_eq with hxy | rfl
      · have hp : (x, y) ∈ leafPairs n := by simp [leafPairs]; omega
        rw [mixVal_lt v hx hxy hy, leafCoord_apply hp, hav, hleaf, hc x hx (by omega),
          hc y (by omega) hy]
        ring
      · rw [mixVal_diag v hx hy, hc x hx hy]
  have hpqE := hpq
  simp only [intervalIndex, mem_erase, mem_filter, mem_product, mem_Icc, ne_eq,
    Prod.mk.injEq] at hpq
  rw [mixWeight, hmix p q (by omega), hmix (p - 1) q (by omega), hmix p (q + 1) (by omega),
    hmix (p - 1) (q + 1) (by omega)]
  simp only [m, ← sum_sub_distrib, ← sum_add_distrib]
  rw [sum_completeSplitSystem, sum_eq_single_of_mem (p, q) hpqE]
  · simp only [mem_Icc]
    split_ifs <;> first | (exfalso; omega) | ring1
  · rintro ⟨p', q'⟩ hmem hne
    simp only [intervalIndex, mem_erase, mem_filter, mem_product, mem_Icc, ne_eq,
      Prod.mk.injEq] at hmem hne
    simp only [mem_Icc]
    split_ifs <;> first | (exfalso; omega) | ring1

private theorem mixVal_add_smul {n : ℕ} (c : ℝ) (v w : leafPairs n → ℝ) (x y : ℕ) :
    mixVal n (c • v + w) x y = c * mixVal n v x y + mixVal n w x y := by
  simp only [mixVal]
  split_ifs <;> (try simp only [map_add, map_smul, smul_eq_mul]) <;> ring

private theorem recWeight_add_smul {n : ℕ} (c : ℝ) (v w : leafPairs n → ℝ) (A : Finset ℕ) :
    recWeight n (c • v + w) A = c * recWeight n v A + recWeight n w A := by
  simp only [recWeight, mul_sum, ← sum_add_distrib, mixWeight, mixVal_add_smul]
  refine sum_congr rfl fun _ _ => ?_
  ring

private theorem recWeight_sum {n : ℕ} {ι : Type*} (s : Finset ι) (z : ι → leafPairs n → ℝ)
    (A : Finset ℕ) : recWeight n (∑ i ∈ s, z i) A = ∑ i ∈ s, recWeight n (z i) A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, recWeight, mixWeight, mixVal, map_zero, zero_div, sub_zero]
    simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, ← ih]
    simpa using recWeight_add_smul 1 (z i) (∑ i ∈ s, z i) A

/-- For `n ≥ 2` and a point `v` of the cone of the complete system, the weights `recWeight n v`
are nonnegative on its splits and agree there with every equidistant weighting whose split
distances are `v`; they are equidistant, and their split distances are `v`. -/
private theorem recWeight_valid {n : ℕ} (hn : 2 ≤ n) {v : leafPairs n → ℝ}
    (hv : v ∈ equidistantCone n (completeSplitSystem n)) :
    (∀ A ∈ completeSplitSystem n, 0 ≤ recWeight n v A ∧ ∀ (a : Finset ℕ → ℝ),
      IsEquidistant n (completeSplitSystem n) a →
      (∀ p : leafPairs n, v p = splitDistance (completeSplitSystem n) a p.1.1 p.1.2) →
        a A = recWeight n v A) ∧
      IsEquidistant n (completeSplitSystem n) (recWeight n v) ∧
      ∀ p : leafPairs n,
        v p = splitDistance (completeSplitSystem n) (recWeight n v) p.1.1 p.1.2 := by
  obtain ⟨a, ha, hae, hav⟩ := hv
  have key : ∀ A ∈ completeSplitSystem n, ∀ (b : Finset ℕ → ℝ),
      IsEquidistant n (completeSplitSystem n) b →
      (∀ p : leafPairs n, v p = splitDistance (completeSplitSystem n) b p.1.1 p.1.2) →
        b A = recWeight n v A := by
    intro A hA b hbe hbv
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hA
    have hpq' : (p, q) ∈ (intervalIndex n).erase (1, n) := by
      simp only [mem_filter, mem_product, mem_Icc, ne_eq] at hpq
      simp only [intervalIndex, mem_erase, mem_filter, mem_product, mem_Icc, ne_eq]
      tauto
    rw [weight_eq_mixWeight hn hbe hbv hpq', recWeight_Icc v (mem_of_mem_erase hpq')]
  have hsame : ∀ x y, splitDistance (completeSplitSystem n) (recWeight n v) x y =
      splitDistance (completeSplitSystem n) a x y := fun x y =>
    sum_congr rfl fun A hA => by rw [key A hA a hae hav]
  refine ⟨fun A hA => ⟨?_, fun b hbe hbv => key A hA b hbe hbv⟩, fun i hi j hj => ?_,
    fun p => ?_⟩
  · rw [← key A hA a hae hav]
    exact ha A hA
  · rw [hsame, hsame, hae i hi j hj]
  · rw [hsame, hav]

/-- For `n ≥ 2` and `N ⊆ KN_n`, a point `v` of the cone of the complete system lies in the cone
of `N` when `recWeight n v` vanishes on the splits of the complete system outside `N`. -/
private theorem mem_equidistantCone_of_recWeight {n : ℕ} (hn : 2 ≤ n) {N : Finset (Finset ℕ)}
    (hN : N ⊆ completeSplitSystem n) {v : leafPairs n → ℝ}
    (hv : v ∈ equidistantCone n (completeSplitSystem n))
    (h0 : ∀ A ∈ completeSplitSystem n, A ∉ N → recWeight n v A = 0) :
    v ∈ equidistantCone n N := by
  obtain ⟨hpos, hve, hvv⟩ := recWeight_valid hn hv
  have hsame : ∀ x y, splitDistance N (recWeight n v) x y =
      splitDistance (completeSplitSystem n) (recWeight n v) x y := by
    intro x y
    rw [splitDistance, splitDistance, sum_subset hN]
    intro A hA hAN
    simp [h0 A hA hAN]
  refine ⟨recWeight n v, fun A hA => (hpos A (hN hA)).1, fun i hi j hj => ?_, fun p => ?_⟩
  · rw [hsame, hsame, hve i hi j hj]
  · rw [hsame, hvv]

/-- **Equidistant cones of rooted circular split systems are faces.** Write $KN_n$ for the complete
circular split system on the root $0$ and the leaves $1, \dots, n$: its splits, each recorded by its
side avoiding the root, are the intervals $\{p, \dots, q\}$ with $1 \le p \le q \le n$ other than
$\{1, \dots, n\}$. Let $N \subseteq KN_n$ be any rooted circular split system, and write $EDC_M$,
for $M = N$ or $M = KN_n$, for the equidistant cone of $M$: the set of the vectors
$(\delta_{M,a}(i, j))_{1 \le i < j \le n}$ for the weightings $a \ge 0$ of $M$ under which all
leaves are equally far from the root, $\delta_{M,a}(s, t)$ being the total weight of the members of
$M$ that contain exactly one of $s$ and $t$. The cone $EDC_N$ is a face of the larger cone
$EDC_{KN_n}$: it is contained in $EDC_{KN_n}$, and whenever $\lambda u + w \in EDC_N$ for
$u, w \in EDC_{KN_n}$ and a real $\lambda > 0$, also $u \in EDC_N$.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Corollary 4.8, p.
20)][kagy2024equidistant].

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
Geom. 9 (2025) (Corollary 4.8, numbered as in arXiv:2402.11032)
(not read; unverified)][kagy2025equidistant]. -/
theorem equidistantCone_isFaceOf {n : ℕ} {N : Finset (Finset ℕ)}
    (hN : N ⊆ completeSplitSystem n) :
    (equidistantCone n N).IsFaceOf (equidistantCone n (completeSplitSystem n)) := by
  classical
  refine ⟨equidistantCone_mono hN, fun {x y c} hx hy hc hz => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : x = 0 := funext fun p => by
      have := p.2
      simp only [leafPairs, mem_filter, mem_product, mem_Icc] at this
      omega
    rw [this]
    exact (equidistantCone n N).zero_mem
  refine mem_equidistantCone_of_recWeight hn hN hx fun A hA hAN => ?_
  have hz' := equidistantCone_mono hN hz
  obtain ⟨b, hb, hbe, hbv⟩ := hz
  -- the weights of `c • x + y`, extended by zero, vanish at `A`
  have hext : recWeight n (c • x + y) A = 0 := by
    have hd : ∀ x y, splitDistance (completeSplitSystem n)
        (fun A => if A ∈ N then b A else 0) x y = splitDistance N b x y := by
      intro x y
      rw [splitDistance, splitDistance, ← sum_subset hN]
      · exact sum_congr rfl fun B hB => by simp [hB]
      · intro B _ hB
        simp [hB]
    have := ((recWeight_valid hn hz').1 A hA).2 (fun A => if A ∈ N then b A else 0)
      (fun i hi j hj => by rw [hd, hd, hbe i hi j hj]) (fun p => by rw [hbv p, hd])
    rw [← this]
    simp [hAN]
  rw [recWeight_add_smul] at hext
  have h1 := ((recWeight_valid hn hx).1 A hA).1
  have h2 := ((recWeight_valid hn hy).1 A hA).1
  have : c * recWeight n x A = 0 := by linarith [mul_nonneg hc.le h1]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hc.ne'
  · exact h

/-- **Every face of the equidistant cone of the complete circular split system is an equidistant
cone.** Write $KN_n$ for the complete circular split system on the root $0$ and the leaves
$1, \dots, n$: its splits, each recorded by its side avoiding the root, are the intervals
$\{p, \dots, q\}$ with $1 \le p \le q \le n$ other than $\{1, \dots, n\}$. Write $EDC_M$, for
$M \subseteq KN_n$, for the equidistant cone of $M$: the set of the vectors
$(\delta_{M,a}(i, j))_{1 \le i < j \le n}$ for the weightings $a \ge 0$ of $M$ under which all
leaves are equally far from the root, $\delta_{M,a}(s, t)$ being the total weight of the members of
$M$ that contain exactly one of $s$ and $t$. Every face $F$ of $EDC_{KN_n}$ equals $EDC_N$ for some
rooted circular split system $N \subseteq KN_n$. Here a face is a pointed subcone $F$ of
$EDC_{KN_n}$ such that $\lambda u + w \in F$ for $u, w \in EDC_{KN_n}$ and a real $\lambda > 0$
forces $u \in F$.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Corollary 4.8, p.
20)][kagy2024equidistant].

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
Geom. 9 (2025) (Corollary 4.8, numbered as in arXiv:2402.11032)
(not read; unverified)][kagy2025equidistant]. -/
theorem exists_eq_equidistantCone_of_isFaceOf {n : ℕ} {F : PointedCone ℝ (leafPairs n → ℝ)}
    (hF : F.IsFaceOf (equidistantCone n (completeSplitSystem n))) :
    ∃ N ⊆ completeSplitSystem n, F = equidistantCone n N := by
  classical
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hsub : ∀ x : leafPairs n → ℝ, x = 0 := fun x => funext fun p => by
      have := p.2
      simp only [leafPairs, mem_filter, mem_product, mem_Icc] at this
      omega
    refine ⟨∅, empty_subset _, ?_⟩
    ext x
    rw [hsub x]
    simp only [zero_mem]
  set K := completeSplitSystem n
  let N := K.filter fun A : Finset ℕ => ∃ z ∈ F, recWeight n z A ≠ 0
  have hNK : N ⊆ K := filter_subset _ _
  refine ⟨N, hNK, le_antisymm (fun z hz => ?_) (fun u hu => ?_)⟩
  · refine mem_equidistantCone_of_recWeight hn hNK (hF.le hz) fun A hA hAN => ?_
    by_contra h
    exact hAN (mem_filter.mpr ⟨hA, z, hz, h⟩)
  · -- a point of `F` whose weights are positive exactly on `N`
    have hpick : ∀ A ∈ N, ∃ z ∈ F, recWeight n z A ≠ 0 := fun A hA => (mem_filter.mp hA).2
    choose! z hzF hz0 using hpick
    set s := ∑ A ∈ N, z A
    have hsF : s ∈ F := sum_mem fun A hA => hzF A hA
    have hsC := hF.le hsF
    have hzC : ∀ A ∈ N, z A ∈ equidistantCone n K := fun A hA => hF.le (hzF A hA)
    have hpos : ∀ A ∈ N, 0 < recWeight n s A := by
      intro A hA
      rw [recWeight_sum]
      have hnn : ∀ B ∈ N, 0 ≤ recWeight n (z B) A := fun B hB =>
        ((recWeight_valid hn (hzC B hB)).1 A (hNK hA)).1
      exact lt_of_lt_of_le (lt_of_le_of_ne (hnn A hA) (hz0 A hA).symm)
        (single_le_sum hnn hA)
    have huC : u ∈ equidistantCone n K := equidistantCone_mono hNK hu
    have hu0 : ∀ A ∈ K, A ∉ N → recWeight n u A = 0 := by
      intro A hA hAN
      obtain ⟨b, hb, hbe, hbv⟩ := hu
      have hd : ∀ x y, splitDistance K (fun A => if A ∈ N then b A else 0) x y =
          splitDistance N b x y := by
        intro x y
        rw [splitDistance, splitDistance, ← sum_subset hNK]
        · exact sum_congr rfl fun B hB => by simp [hB]
        · intro B _ hB
          simp [hB]
      have := ((recWeight_valid hn huC).1 A hA).2 (fun A => if A ∈ N then b A else 0)
        (fun i hi j hj => by rw [hd, hd, hbe i hi j hj]) (fun p => by rw [hbv p, hd])
      rw [← this]
      simp [hAN]
    have hs0 : ∀ A ∈ K, A ∉ N → recWeight n s A = 0 := by
      intro A hA hAN
      by_contra h
      exact hAN (mem_filter.mpr ⟨hA, s, hsF, h⟩)
    set t : ℝ := ∑ A ∈ N, recWeight n u A / recWeight n s A
    have hut : ∀ A ∈ N, 0 ≤ recWeight n u A := fun A hA =>
      ((recWeight_valid hn huC).1 A (hNK hA)).1
    have ht : 0 ≤ t := sum_nonneg fun A hA => div_nonneg (hut A hA) (hpos A hA).le
    have hle : ∀ A ∈ N, recWeight n u A ≤ t * recWeight n s A := by
      intro A hA
      have h1 : recWeight n u A / recWeight n s A ≤ t :=
        single_le_sum (fun B hB => div_nonneg (hut B hB) (hpos B hB).le) hA
      have h2 := hpos A hA
      calc recWeight n u A = recWeight n u A / recWeight n s A * recWeight n s A := by
            field_simp
        _ ≤ t * recWeight n s A := mul_le_mul_of_nonneg_right h1 h2.le
    -- `t • s - u` lies in the cone of the complete system
    have hwC : t • s + (-1 : ℝ) • u ∈ equidistantCone n K := by
      obtain ⟨-, hse, hsv⟩ := recWeight_valid hn hsC
      obtain ⟨-, hue, huv⟩ := recWeight_valid hn huC
      have hlin : ∀ x y, splitDistance K (fun A => t * recWeight n s A +
          -1 * recWeight n u A) x y = t * splitDistance K (recWeight n s) x y +
            -1 * splitDistance K (recWeight n u) x y := by
        intro x y
        rw [show (fun A => t * recWeight n s A + -1 * recWeight n u A) =
          (fun A => t * recWeight n s A) + fun A => -1 * recWeight n u A from rfl,
          splitDistance_add, splitDistance_const_mul, splitDistance_const_mul]
      refine ⟨fun A => t * recWeight n s A + -1 * recWeight n u A, fun A hA => ?_,
        fun i hi j hj => ?_, fun p => ?_⟩
      · change 0 ≤ t * recWeight n s A + -1 * recWeight n u A
        by_cases hAN : A ∈ N
        · linarith [hle A hAN]
        · rw [hs0 A hA hAN, hu0 A hA hAN]
          simp
      · rw [hlin, hlin, hse i hi j hj, hue i hi j hj]
      · rw [hlin, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hsv, huv]
    have hsum : (1 : ℝ) • u + (t • s + (-1 : ℝ) • u) ∈ F := by
      have : (1 : ℝ) • u + (t • s + (-1 : ℝ) • u) = t • s := by module
      rw [this]
      exact F.smul_mem ht hsF
    exact hF.mem_of_smul_add_mem huC hwC one_pos hsum

/-! ### Counting, and two leaves -/

/-- There are $\binom n2$ pairs of leaves $(i, j)$ with $1 \le i < j \le n$. This is a corollary of
Mathlib's `Finset.card_product_filter_lt` for the set $\{1, \dots, n\}$.

Source: derived here. -/
theorem card_leafPairs (n : ℕ) : (leafPairs n).card = n.choose 2 := by
  simpa [leafPairs, Nat.card_Icc] using (Finset.card_product_filter_lt (s := Icc 1 n))

/-- Write $KN_n$ for the complete circular split system on the root $0$ and the leaves
$1, \dots, n$: its splits, each recorded by its side avoiding the root, are the intervals
$\{p, \dots, q\}$ with $1 \le p \le q \le n$ other than $\{1, \dots, n\}$. For $n \ge 1$ it has
$\binom{n+1}2 - 1$ splits; for $n = 0$ it has none.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Definition 3.14, p.
14)][kagy2024equidistant]. -/
theorem card_completeSplitSystem (n : ℕ) :
    (completeSplitSystem n).card = (n + 1).choose 2 - 1 := by
  have hdiag : intervalIndex n = leafPairs n ∪ (Icc 1 n).image fun i => (i, i) := by
    ext ⟨p, q⟩
    simp only [intervalIndex, leafPairs, mem_union, mem_filter, mem_product, mem_Icc, mem_image,
      Prod.mk.injEq]
    constructor
    · intro h
      rcases h.2.lt_or_eq with h' | rfl
      · exact Or.inl ⟨h.1, h'⟩
      · exact Or.inr ⟨p, h.1.1, rfl, rfl⟩
    · rintro (h | ⟨k, hk, rfl, rfl⟩)
      · exact ⟨h.1, h.2.le⟩
      · exact ⟨⟨hk, hk⟩, le_rfl⟩
  have hdisj : Disjoint (leafPairs n) ((Icc 1 n).image fun i => (i, i)) := by
    rw [disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [leafPairs, mem_filter, mem_image, Prod.mk.injEq] at h1 h2
    omega
  have hcard : (intervalIndex n).card = (n + 1).choose 2 := by
    rw [hdiag, card_union_of_disjoint hdisj, card_leafPairs,
      card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, Nat.card_Icc, Nat.add_sub_cancel,
      Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
  have himage : completeSplitSystem n =
      ((intervalIndex n).erase (1, n)).image fun pq => Icc pq.1 pq.2 := by
    simp only [completeSplitSystem]
    congr 1
    ext ⟨p, q⟩
    simp only [intervalIndex, mem_filter, mem_erase, mem_product]
    tauto
  rw [himage, card_image_of_injOn]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · rw [card_erase_of_mem (by simp [intervalIndex]; omega), hcard]
  · intro pq hpq pq' hpq' he
    simp only [intervalIndex, coe_erase, Set.mem_sdiff, mem_coe, mem_filter] at hpq hpq'
    have := eq_of_Icc_eq hpq.1.2 he
    exact Prod.ext this.1 this.2

/-- Write $KN_n$ for the complete circular split system on the root $0$ and the leaves
$1, \dots, n$: its splits, each recorded by its side avoiding the root, are the intervals
$\{p, \dots, q\}$ with $1 \le p \le q \le n$ other than $\{1, \dots, n\}$. For $n \ge 2$, exactly
$n$ of its splits cut off a single leaf, that is, have a side avoiding the root with one element,
and exactly $\binom n2 - 1$ have at least two taxa on each side: their sides avoiding the root have
at least two elements and leave at least two taxa, counting the root, on the other side. The bound
$n \ge 2$ is needed: for $n = 1$ the only interval is $\{1\} = \{1, \dots, n\}$, which $KN_1$ leaves
out, so $KN_1$ has no split.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Definition 3.14, p.
14)][kagy2024equidistant]. -/
theorem card_filter_completeSplitSystem {n : ℕ} (hn : 2 ≤ n) :
    ((completeSplitSystem n).filter fun A => A.card = 1).card = n ∧
      ((completeSplitSystem n).filter fun A => 2 ≤ A.card ∧ A.card + 2 ≤ n + 1).card =
        n.choose 2 - 1 := by
  have hmem : ∀ A ∈ completeSplitSystem n, 1 ≤ A.card ∧ A.card + 1 ≤ n := by
    intro A hA
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hA
    simp only [mem_filter, mem_product, mem_Icc, ne_eq, Prod.mk.injEq] at hpq
    rw [Nat.card_Icc]
    omega
  have hleaf : (completeSplitSystem n).filter (fun A => A.card = 1) =
      (Icc 1 n).image fun i => {i} := by
    ext A
    simp only [completeSplitSystem, mem_filter, mem_image, mem_product, mem_Icc, ne_eq,
      Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨p, q, hpq, rfl⟩, hc⟩
      rw [Nat.card_Icc] at hc
      refine ⟨p, by omega, ?_⟩
      rw [show q = p by omega, Icc_self]
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, i, ⟨⟨hi, hi⟩, le_rfl, by omega⟩, Icc_self i⟩, card_singleton i⟩
  have hcardleaf : ((completeSplitSystem n).filter fun A => A.card = 1).card = n := by
    rw [hleaf, card_image_of_injective _ singleton_injective, Nat.card_Icc]
    omega
  have hrest : (completeSplitSystem n).filter (fun A => 2 ≤ A.card ∧ A.card + 2 ≤ n + 1) =
      (completeSplitSystem n).filter (fun A => ¬A.card = 1) := by
    refine filter_congr fun A hA => ?_
    have := hmem A hA
    omega
  refine ⟨hcardleaf, ?_⟩
  have htot := card_filter_add_card_filter_not (s := completeSplitSystem n) (fun A => A.card = 1)
  rw [hrest]
  have e : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ' n 1
  rw [hcardleaf, card_completeSplitSystem, e, Nat.choose_one_right] at htot
  have hpos : 1 ≤ n.choose 2 := Nat.choose_pos hn
  omega

/-- **The equidistant cone for two leaves.** For the root $0$ and the leaves $1$ and $2$, let $KN_2$
be the complete circular split system, whose splits are recorded by their sides $\{1\}$ and $\{2\}$
avoiding the root. Its equidistant cone $EDC_{KN_2}$, the set of the values $\delta_{KN_2,a}(1, 2)$
for the weightings $a \ge 0$ of these two splits under which both leaves are equally far from the
root, where $\delta_{KN_2,a}(s, t)$ is the total weight of the splits that contain exactly one of
$s$ and $t$, is the half-line $\{\delta \in \mathbb R : \delta(1, 2) \ge 0\}$ of
$\mathbb R^{\binom 22} = \mathbb R$.

Source: derived here. -/
theorem equidistantCone_two :
    (equidistantCone 2 (completeSplitSystem 2) : Set (leafPairs 2 → ℝ)) =
      {v | 0 ≤ leafCoord 2 1 2 v} := by
  have h12 : ((1 : ℕ), (2 : ℕ)) ∈ leafPairs 2 := by decide
  have hK : completeSplitSystem 2 = {{1}, {2}} := by decide
  ext v
  constructor
  · rintro ⟨a, ha, -, hav⟩
    simp only [Set.mem_ofPred_eq, leafCoord_apply h12, hav]
    exact Finset.sum_nonneg fun A hA => by
      split_ifs
      exacts [le_rfl, ha A hA]
  · intro hv
    simp only [Set.mem_ofPred_eq, leafCoord_apply h12] at hv
    refine ⟨fun _ => v ⟨(1, 2), h12⟩ / 2, fun _ _ => div_nonneg hv zero_le_two,
      fun i hi j hj => ?_, fun p => ?_⟩
    · obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
      obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
      interval_cases i <;> interval_cases j <;> simp [splitDistance, hK]
    · obtain ⟨⟨x, y⟩, hp⟩ := p
      have hxy : x = 1 ∧ y = 2 := by
        simp only [leafPairs, mem_filter, mem_product, mem_Icc] at hp
        omega
      obtain ⟨rfl, rfl⟩ := hxy
      simp [splitDistance, hK]

/-! ### Kalmanson metrics -/

open WantedExt.Biology.ComputationalBiology.SplitDecompositionWanted (splitMetric)

/-- A function $\delta$ on the points $0, 1, \dots, m - 1$, placed around a circle in this order,
satisfies the **Kalmanson condition** when every $i < j < k < l$ give
$\delta(i, j) + \delta(k, l) \le \delta(i, k) + \delta(j, l)$ together with
$\delta(i, l) + \delta(j, k) \le \delta(i, k) + \delta(j, l)$.

Source: introduced here, for the Kalmanson condition of [B. Kagy and S. Sullivant, *Equidistant
Circular Split Networks* (Section 1, p. 2, and Theorem 3.8, p. 12)][kagy2024equidistant], which is
stated there for metrics.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
Geom. 9 (2025) (Theorem 3.8, numbered as in arXiv:2402.11032)
(not read; unverified)][kagy2025equidistant]. -/
def IsKalmanson {m : ℕ} (δ : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j k l : Fin m, i < j → j < k → k < l →
    δ i j + δ k l ≤ δ i k + δ j l ∧ δ i l + δ j k ≤ δ i k + δ j l

-- Unfolds `IsKalmanson`.
theorem isKalmanson_iff {m : ℕ} {δ : Fin m → Fin m → ℝ} :
    IsKalmanson δ ↔ ∀ i j k l : Fin m, i < j → j < k → k < l →
      δ i j + δ k l ≤ δ i k + δ j l ∧ δ i l + δ j k ≤ δ i k + δ j l :=
  Iff.rfl

/-- A function $\delta$ on the points $0, 1, \dots, m - 1$, placed around a circle in this order, is
the **distance function of a weighted circular split system** when
$\delta = \sum_A a_A \, \mathbf 1_A$ for real weights $a_A \ge 0$ on the subsets $A$ of
$\{0, \dots, m - 1\}$ that are nonzero only on intervals $\{p, \dots, q\}$; here $\mathbf 1_A(x, y)$
is $1$ when exactly one of $x$ and $y$ lies in $A$ and $0$ otherwise (`splitMetric`). Each split is
encoded here by a side $A$ that is an interval $\{p, \dots, q\}$.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Definitions 2.10, 3.5 and
3.7, pp. 5–11)][kagy2024equidistant]. -/
def IsCircularSplitDistance {m : ℕ} (δ : Fin m → Fin m → ℝ) : Prop :=
  ∃ a : Finset (Fin m) → ℝ, (∀ A, 0 ≤ a A) ∧ (∀ A, a A ≠ 0 → ∃ p q, A = Icc p q) ∧
    ∀ x y, δ x y = ∑ A, a A * splitMetric A x y

-- Unfolds `IsCircularSplitDistance`.
theorem isCircularSplitDistance_iff {m : ℕ} {δ : Fin m → Fin m → ℝ} :
    IsCircularSplitDistance δ ↔ ∃ a : Finset (Fin m) → ℝ, (∀ A, 0 ≤ a A) ∧
      (∀ A, a A ≠ 0 → ∃ p q, A = Icc p q) ∧ ∀ x y, δ x y = ∑ A, a A * splitMetric A x y :=
  Iff.rfl

/-- **Circular split distances satisfy the Kalmanson condition.** Let $\delta$ be the distance
function of a weighted circular split system for the circular order $0, 1, \dots, m - 1$:
$\delta = \sum_A a_A \, \mathbf 1_A$ for real weights $a_A \ge 0$ that are nonzero only on intervals
$A = \{p, \dots, q\}$, where $\mathbf 1_A(x, y)$ is $1$ when exactly one of $x$ and $y$ lies in $A$
and $0$ otherwise. Then $\delta$ satisfies the Kalmanson condition for that order: for all
$i < j < k < l$, $\delta(i, j) + \delta(k, l) \le \delta(i, k) + \delta(j, l)$ together with
$\delta(i, l) + \delta(j, k) \le \delta(i, k) + \delta(j, l)$.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Section 1, p. 2, and
Theorem 3.8, p. 12)][kagy2024equidistant].

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
Geom. 9 (2025) (Theorem 3.8, numbered as in arXiv:2402.11032)
(not read; unverified)][kagy2025equidistant]. -/
theorem IsCircularSplitDistance.isKalmanson {m : ℕ} {δ : Fin m → Fin m → ℝ}
    (h : IsCircularSplitDistance δ) : IsKalmanson δ := by
  obtain ⟨a, ha, hint, hδ⟩ := h
  intro i j k l hij hjk hkl
  simp only [hδ, ← sum_add_distrib]
  rw [Fin.lt_def] at hij hjk hkl
  have key : ∀ A : Finset (Fin m), ∀ x y z w : Fin m, (x : ℕ) < y → (y : ℕ) < z → (z : ℕ) < w →
      (∀ p q : Fin m, A = Icc p q →
        splitMetric A x y + splitMetric A z w ≤ splitMetric A x z + splitMetric A y w ∧
        splitMetric A x w + splitMetric A y z ≤ splitMetric A x z + splitMetric A y w) := by
    intro A x y z w hxy hyz hzw p q hA
    subst hA
    simp only [splitMetric, mem_Icc, Fin.le_def]
    constructor <;> split_ifs <;> first | (exfalso; omega) | norm_num
  constructor <;> refine sum_le_sum fun A _ => ?_
  · by_cases h0 : a A = 0
    · simp [h0]
    · obtain ⟨p, q, hA⟩ := hint A h0
      have := (key A i j k l hij hjk hkl p q hA).1
      nlinarith [ha A]
  · by_cases h0 : a A = 0
    · simp [h0]
    · obtain ⟨p, q, hA⟩ := hint A h0
      have := (key A i j k l hij hjk hkl p q hA).2
      nlinarith [ha A]

/-! ### Chan–Robbins–Yuen polytope; truncated equidistant cone -/

open scoped Pointwise

/-- The **Chan–Robbins–Yuen polytope**, written $CRY_n$, consists of the doubly stochastic real
$n \times n$ matrices $x$ (nonnegative entries, and every row sum and every column sum equal to $1$)
with $x_{ij} = 0$ whenever $i - j > 1$, rows and columns being numbered $0, \dots, n - 1$.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Definition 6.1, p.
32)][kagy2024equidistant]. -/
def chanRobbinsYuen (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {x | x ∈ doublyStochastic ℝ (Fin n) ∧ ∀ i j : Fin n, (j : ℕ) + 1 < i → x i j = 0}

-- Unfolds membership in `chanRobbinsYuen`.
theorem mem_chanRobbinsYuen {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ} :
    x ∈ chanRobbinsYuen n ↔
      x ∈ doublyStochastic ℝ (Fin n) ∧ ∀ i j : Fin n, (j : ℕ) + 1 < i → x i j = 0 :=
  Iff.rfl

/-- The sum of the entries $x_{ij}$ with $i - j > 1$, as a linear functional. -/
private noncomputable def lowerMass (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin n, ∑ j : Fin n, if (j : ℕ) + 1 < i then x i j else 0
  map_add' x y := by
    simp only [Matrix.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  map_smul' c x := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

private theorem lowerMass_apply (n : ℕ) (x : Matrix (Fin n) (Fin n) ℝ) :
    lowerMass n x = ∑ i : Fin n, ∑ j : Fin n, if (j : ℕ) + 1 < i then x i j else 0 := rfl

/-- **$CRY_n$ is an exposed face of the doubly stochastic matrices.** Let $CRY_n$ consist of the
doubly stochastic real $n \times n$ matrices $x$ (nonnegative entries, and every row sum and every
column sum equal to $1$) with $x_{ij} = 0$ whenever $i - j > 1$, rows and columns being numbered
$0, \dots, n - 1$. Then $CRY_n$ is nonempty, and it is an exposed face of the polytope of doubly
stochastic real $n \times n$ matrices: some continuous linear functional on the real $n \times n$
matrices takes its largest value over the doubly stochastic matrices exactly at the points of
$CRY_n$.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Section 6, p.
32)][kagy2024equidistant]. -/
theorem chanRobbinsYuen_nonempty_and_isExposed (n : ℕ) :
    (chanRobbinsYuen n).Nonempty ∧
      IsExposed ℝ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
        (chanRobbinsYuen n) := by
  have hnn : ∀ x ∈ doublyStochastic ℝ (Fin n), 0 ≤ lowerMass n x := fun x hx => by
    rw [lowerMass_apply]
    exact sum_nonneg fun (i : Fin n) _ => sum_nonneg fun (j : Fin n) _ => by
      split_ifs
      · exact nonneg_of_mem_doublyStochastic hx
      · exact le_rfl
  have hzero : ∀ x ∈ doublyStochastic ℝ (Fin n), (lowerMass n x = 0 ↔
      ∀ i j : Fin n, (j : ℕ) + 1 < i → x i j = 0) := by
    intro x hx
    constructor
    · intro h i j hij
      rw [lowerMass_apply] at h
      have h1 := (sum_eq_zero_iff_of_nonneg (fun (i : Fin n) _ =>
        sum_nonneg fun (j : Fin n) _ => by
          split_ifs
          · exact nonneg_of_mem_doublyStochastic hx
          · exact le_rfl)).mp h i (mem_univ _)
      have h2 := (sum_eq_zero_iff_of_nonneg (fun (j : Fin n) _ => by
          split_ifs
          · exact nonneg_of_mem_doublyStochastic hx
          · exact le_rfl)).mp h1 j (mem_univ _)
      simpa [hij] using h2
    · intro h
      rw [lowerMass_apply]
      exact sum_eq_zero fun (i : Fin n) _ => sum_eq_zero fun (j : Fin n) _ => by
        split_ifs with hij
        · exact h i j hij
        · rfl
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ chanRobbinsYuen n :=
    ⟨(doublyStochastic ℝ (Fin n)).one_mem, fun i j hij => Matrix.one_apply_ne fun h => by
      subst h
      omega⟩
  refine ⟨⟨1, hone⟩, fun _ => ⟨-(LinearMap.toContinuousLinearMap (lowerMass n)), ?_⟩⟩
  ext x
  simp only [chanRobbinsYuen, Set.mem_ofPred_eq, neg_apply,
    LinearMap.coe_toContinuousLinearMap', neg_le_neg_iff]
  constructor
  · rintro ⟨hx, h0⟩
    exact ⟨hx, fun y hy => by rw [(hzero x hx).mpr h0]; exact hnn y hy⟩
  · rintro ⟨hx, hle⟩
    refine ⟨hx, (hzero x hx).mp (le_antisymm ?_ (hnn x hx))⟩
    have := hle 1 (doublyStochastic ℝ (Fin n)).one_mem
    have h1 : lowerMass n 1 = 0 := (hzero 1 (doublyStochastic ℝ (Fin n)).one_mem).mpr hone.2
    linarith

/-- The **truncated equidistant cone** $PEDC_n$, the set of points $\delta$ of $EDC_{KN_n}$ with
$\delta(1, n) \le 1$; for $n \le 1$, where $(1, n)$ is not a leaf pair, it is all of $EDC_{KN_n}$.
Write $KN_n$ for the complete circular split system on the root $0$ and the leaves $1, \dots, n$:
its splits, each recorded by its side avoiding the root, are the intervals $\{p, \dots, q\}$ with
$1 \le p \le q \le n$ other than $\{1, \dots, n\}$. Its equidistant cone $EDC_{KN_n}$ is the set of
the vectors $(\delta_{KN_n,a}(i, j))_{1 \le i < j \le n}$ for the weightings $a \ge 0$ of its splits
under which all leaves are equally far from the root, where $\delta_{KN_n,a}(s, t)$ is the total
weight of the splits that contain exactly one of $s$ and $t$.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Section 6, p.
33)][kagy2024equidistant]. -/
def truncatedEquidistantCone (n : ℕ) : Set (leafPairs n → ℝ) :=
  {v | v ∈ equidistantCone n (completeSplitSystem n) ∧ leafCoord n 1 n v ≤ 1}

-- Unfolds membership in `truncatedEquidistantCone`.
theorem mem_truncatedEquidistantCone {n : ℕ} {v : leafPairs n → ℝ} :
    v ∈ truncatedEquidistantCone n ↔
      v ∈ equidistantCone n (completeSplitSystem n) ∧ leafCoord n 1 n v ≤ 1 :=
  Iff.rfl

/-- For a set $P$ in a real vector space and $k \in \mathbb N$, the number of points of the dilate
$kP = \{k x : x \in P\}$ that are integer combinations of extreme points of $P$ (for a polytope, of
its vertices); it is $0$ when there are infinitely many such points.

Source: derived here. -/
noncomputable def vertexLatticeCount {V : Type*} [AddCommGroup V] [Module ℝ V] (P : Set V)
    (k : ℕ) : ℕ :=
  Nat.card ↥(((k : ℝ) • P) ∩ (AddSubgroup.closure (Set.extremePoints ℝ P) : Set V))

-- Unfolds `vertexLatticeCount`.
theorem vertexLatticeCount_def {V : Type*} [AddCommGroup V] [Module ℝ V] (P : Set V) (k : ℕ) :
    vertexLatticeCount P k =
      Nat.card ↥(((k : ℝ) • P) ∩ (AddSubgroup.closure (Set.extremePoints ℝ P) : Set V)) := by
  rw [vertexLatticeCount]

end Domains.Biology.Phylogenetics.EquidistantCircularSplitNetworks

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSum
public import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSumCyclic
public import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSumZModTwo
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Logic.Relation
public import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSumHalfGoodThresholdPiZmodPrimePowLe
public import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSumCubePebblingThresholdBounds

namespace MetaMathlibExt

@[expose] public section

/-- **Zero-sum subsequences of cross number at most one (Geroldinger; Elledge–Hurlbert).** Let
$\Gamma$ be a finite abelian group of order $|\Gamma|$. Every sequence $g_1, \dots, g_{|\Gamma|}$
of $|\Gamma|$ elements of $\Gamma$ has a nonempty zero-sum subsequence with cross number at most
one: there is a nonempty set $S \subseteq \{1, \dots, |\Gamma|\}$ of indices with
$\sum_{i \in S} g_i = 0$ and $\sum_{i \in S} 1/\operatorname{ord}(g_i) \le 1$, where
$\operatorname{ord}(g_i)$ is the order of $g_i$.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small
Cross Numbers in Abelian Groups*, INTEGERS 24 (2024), Article A93, Theorem 3
(`integers-2024-A93-thm-3`). -/
public theorem_wanted exists_zero_sum_cross_number_le_one {Γ : Type*} [AddCommGroup Γ]
    [Fintype Γ] (g : Fin (Fintype.card Γ) → Γ) :
    ∃ s : Finset (Fin (Fintype.card Γ)), s.Nonempty ∧ ∑ i ∈ s, g i = 0 ∧
      ∑ i ∈ s, (1 : ℚ) / addOrderOf (g i) ≤ 1

/-- **Good-sequence probability at length zero.** For every finite abelian group $\Gamma$, the
probability that a uniformly random sequence of length $0$ in $\Gamma$ is good equals $0$: the
empty sequence has no nonempty zero-sum subsequence, so it is not good.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, characteristic lemma of the Section 1.1
definition. -/
theorem goodSequenceProb_zero (Γ : Type*) [AddCommGroup Γ] [Finite Γ] :
    goodSequenceProb Γ 0 = 0 := by
  have h : {g : Fin 0 → Γ | IsGoodSequence g} = ∅ :=
    Set.eq_empty_of_subset_empty fun g (hg : IsGoodSequence g) =>
      Exists.elim hg fun _ hs => Exists.elim hs.1 fun i _ => i.elim0
  unfold goodSequenceProb
  rw [h, Set.ncard_empty, Nat.cast_zero, zero_div]

/-- **Half-good threshold of a group of order at most two.** If $\Gamma$ is a finite abelian
group with at most two elements, then its half-good threshold $P_{1/2}(\Gamma)$ equals $1$.

The empty sequence is not good, while the one-term sequence $(0)$ is good, so a uniformly random
sequence of length one is good with probability at least $1/|\Gamma| \ge 1/2$.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, characteristic lemma of the Section 1.1
definition of `P_{1/2}(Γ)`. -/
theorem halfGoodThreshold_eq_one_of_card_le_two (Γ : Type*) [AddCommGroup Γ] [Finite Γ]
    (h : Nat.card Γ ≤ 2) : halfGoodThreshold Γ = 1 := by
  have h0 : (0 : ℕ) ∉ {t : ℕ | (1 : ℝ) / 2 ≤ goodSequenceProb Γ t} := by
    simp only [Set.mem_ofPred_eq, goodSequenceProb_zero]
    norm_num
  have h1 : (1 : ℕ) ∈ {t : ℕ | (1 : ℝ) / 2 ≤ goodSequenceProb Γ t} := by
    have hgood : (fun _ => (0 : Γ)) ∈ {g : Fin 1 → Γ | IsGoodSequence g} :=
      ⟨Finset.univ, Finset.univ_nonempty, by simp, by simp⟩
    have hpos : 0 < {g : Fin 1 → Γ | IsGoodSequence g}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨_, hgood⟩
    have hcard : 0 < Nat.card Γ := Nat.card_pos
    have hpos' : (1 : ℝ) ≤ ({g : Fin 1 → Γ | IsGoodSequence g}.ncard : ℝ) := by
      exact_mod_cast hpos
    have hcard' : (0 : ℝ) < (Nat.card Γ : ℝ) := by exact_mod_cast hcard
    have h2 : (Nat.card Γ : ℝ) ≤ 2 := by exact_mod_cast h
    change (1 : ℝ) / 2 ≤ goodSequenceProb Γ 1
    rw [goodSequenceProb, pow_one, le_div_iff₀ hcard']
    linarith
  refine le_antisymm (Nat.sInf_le h1) (Nat.one_le_iff_ne_zero.2 fun hz => ?_)
  rcases Nat.sInf_eq_zero.1 hz with h | h
  · exact h0 h
  · rw [h] at h1
    exact h1

/-- **Positive multiples of threshold functions.** Let $P : \mathbb{N} \times \mathbb{N} \to
\mathbb{R}$ and $t : \mathbb{N} \to \mathbb{R}$. If $t$ is a threshold function for $P$ and
$c > 0$ is a real number, then $k \mapsto c \, t(k)$ is also a threshold function for $P$.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, characteristic lemma of the Section 1.1
definition of a threshold. -/
theorem IsThresholdFunction.const_mul {P : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (h : IsThresholdFunction P t) {c : ℝ} (hc : 0 < c) :
    IsThresholdFunction P (fun k => c * t k) :=
  ⟨h.1.mono fun _ hk => mul_pos hc hk, fun f =>
    ⟨fun hf => (h.2 f).1 ((Asymptotics.isLittleO_const_mul_left_iff hc.ne').1 hf),
      fun hf => (h.2 f).2 ((Asymptotics.isLittleO_const_mul_right_iff hc.ne').1 hf)⟩⟩

/-- **Configurations covering every vertex are solvable.** Let $G$ be a simple graph with
natural-number edge costs $w$. Every pebbling configuration $C$ on $G$ with $C(r) \ge 1$ for
every vertex $r$ is solvable with respect to $G$ and $w$.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, characteristic lemma of the Section 2.2
definition. -/
theorem pebblingSolvable_of_forall_pos {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℕ) {C : V → ℕ} (hC : ∀ r, 1 ≤ C r) : PebblingSolvable G w C :=
  fun r => ⟨C, Relation.ReflTransGen.refl, hC r⟩

/-- **The solvability probability is at most one.** For every simple graph $G$ on a finite
vertex set with natural-number edge costs $w$ and every $t \ge 0$, the probability that a
uniformly random configuration of $t$ pebbles on $G$ is solvable is at most $1$.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, characteristic lemma of the Section 3.1
definition. -/
theorem solvableConfigurationProb_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℕ) (t : ℕ) : solvableConfigurationProb G w t ≤ 1 := by
  have hfin : {C : V → ℕ | ∑ v, C v = t}.Finite := by
    refine (Set.Finite.pi (t := fun _ : V => Set.Iic t) fun _ => Set.finite_Iic t).subset ?_
    intro C hC v _
    rw [Set.mem_ofPred_eq] at hC
    rw [Set.mem_Iic, ← hC]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have hle := Set.ncard_le_ncard (fun C (hC : C ∈ {C : V → ℕ | ∑ v, C v = t ∧
    PebblingSolvable G w C}) => (show C ∈ {C : V → ℕ | ∑ v, C v = t} from hC.1)) hfin
  exact div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg _)

/-- **Grid cost of a pair differing in one coordinate.** Let $d$ and $k$ be natural numbers, let
$w_0, \dots, w_{d-1}$ be natural numbers, let $x, y \in \{0, \dots, k-1\}^d$, and let
$i \in \{0, \dots, d-1\}$. If $x_i \ne y_i$ and $x_j = y_j$ for every $j \ne i$, then the grid
cost of the pair $\{x, y\}$ with cost $w_j$ in coordinate $j$ is $w_i$.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, characteristic lemma of the Section 3.2
grid costs. -/
theorem gridCost_eq_of_eq_off {d k : ℕ} (w : Fin d → ℕ) {x y : Fin d → Fin k} {i : Fin d}
    (hj : ∀ j, j ≠ i → x j = y j) (hi : x i ≠ y i) : gridCost w s(x, y) = w i := by
  change (∑ j, if x j = y j then 0 else w j) = w i
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [hj j hji]) (by simp)]
  simp [hi]

/-- **Bushaw–Kettle pebbling threshold for grids.** Let $d \ge 1$ and let $w_0, \dots, w_{d-1}$
be natural numbers with $w_i \ge 2$ for every $i$. For each $k$ give the grid $P_k^d$ on
$\{0, \dots, k-1\}^d$ the cost $w_i$ on every edge in coordinate $i$, and let
$t : \mathbb{N} \to \mathbb{R}$ be a threshold function, as $k \to \infty$, for the probability
that a uniformly random configuration of $s$ pebbles on $P_k^d$ is solvable. Write $\lg = \log_2$
and

$$
A(k) = \left(\frac{(d+1)! \prod_{i<d} \lg w_i}{2} \lg k\right)^{1/(d+1)} -
\frac{d}{d+1} \lg \lg k.
$$

Then there is a real constant $C$ such that for all sufficiently large $k$,

$$
k^d e^{A(k) - C} \le t(k) \le k^d e^{A(k) + C},
$$

that is, with $n = k^d$, $t(k) = n \exp[A(k) + O(1)]$.

The hypothesis $w_i \ge 2$ is not part of the quoted statement: with all costs equal to $1$
every nonempty configuration is solvable, so the thresholds are bounded while the right side
tends to infinity. Likewise $d \ge 1$ excludes $d = 0$, where the grid is a single vertex.

Source: Neal Bushaw and Glenn Hurlbert, *Thresholds for Zero-Sums with Small Cross Numbers in
Abelian Groups*, INTEGERS 24 (2024), Article A93, Theorem 9 (quoting Bushaw and Kettle,
`integers-2024-A93-thm-9`). -/
public theorem_wanted gridGraph_pebbling_threshold_eq (d : ℕ) (hd : 1 ≤ d) (w : Fin d → ℕ)
    (hw : ∀ i, 2 ≤ w i) (t : ℕ → ℝ)
    (ht : IsThresholdFunction
      (fun k s => solvableConfigurationProb (gridGraph d k) (gridCost w) s) t) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop,
      (k : ℝ) ^ d * Real.exp ((((d + 1).factorial : ℝ) * (∏ i, Real.logb 2 (w i)) / 2 *
            Real.logb 2 k) ^ ((1 : ℝ) / (d + 1)) -
          (d : ℝ) / (d + 1) * Real.logb 2 (Real.logb 2 k) - C) ≤ t k ∧
        t k ≤ (k : ℝ) ^ d * Real.exp ((((d + 1).factorial : ℝ) * (∏ i, Real.logb 2 (w i)) / 2 *
            Real.logb 2 k) ^ ((1 : ℝ) / (d + 1)) -
          (d : ℝ) / (d + 1) * Real.logb 2 (Real.logb 2 k) + C)

end

end MetaMathlibExt

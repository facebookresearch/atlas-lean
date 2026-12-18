/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Infimum semantics of weighted nondeterministic automata

A path carries weights only on enabled edges. A finite accepting path contributes its sum;
any infinite path contributes its upper limiting average. The choice of path is made on the
whole word, not by a strategy on its prefixes.

Source: J. Michaliszyn and J. Otop, *Non-deterministic weighted automata evaluated over
Markov chains*, arXiv:1908.04625v2, §2.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open Filter

/-- A finite NFA with a rational weight on each enabled transition. -/
structure WeightedNFA (α Q : Type*) [Fintype α] [Fintype Q] extends NFA α Q where
  weight : (s : Q) → (a : α) → (t : Q) → t ∈ step s a → ℚ

namespace WeightedNFA

variable {α Q : Type*} [Fintype α] [Fintype Q] (A : WeightedNFA α Q)

/-- Sum along a particular path, including zero along the empty path. -/
def pathSum {s t : Q} {w : List α} : A.toNFA.Path s t w → ℚ
  | .nil _ => 0
  | .cons t s _ a _ h p => A.weight s a t h + pathSum p

@[simp] theorem pathSum_nil (s : Q) : A.pathSum (.nil s) = 0 := rfl

@[simp] theorem pathSum_cons {s t u : Q} {a : α} {w : List α} (h : t ∈ A.step s a)
    (p : A.toNFA.Path t u w) :
    A.pathSum (.cons t s u a w h p) = A.weight s a t h + A.pathSum p := rfl

/-- A finite accepting run, recording both endpoints and the actual path. -/
structure FiniteRun (w : List α) where
  first : Q
  last : Q
  starts : first ∈ A.start
  accepts : last ∈ A.accept
  path : A.toNFA.Path first last w

/-- An infinite run needs no final-state or recurrence condition. -/
structure InfiniteRun (w : ℕ → α) where
  state : ℕ → Q
  starts : state 0 ∈ A.start
  follows : ∀ i, state (i + 1) ∈ A.step (state i) (w i)

/-- The mean of the first `n + 1` edge weights, never an empty average. -/
noncomputable def prefixMean (c : ℕ → ℚ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), (c i : ℝ)) / (n + 1)

/-- The upper limit $\limsup_{n \to \infty} \mathrm{prefixMean}(c)(n)$ of the nonempty prefix means
of an infinite run's weights, taken in `ℝ`: when that upper limit is infinite ($+\infty$ or
$-\infty$), the real `limsup` is the junk value $0$. The finite transition set bounds the weights,
hence also the means. -/
noncomputable def upperMean (c : ℕ → ℚ) : ℝ := limsup (prefixMean c) atTop

/-- Upper limiting average of a run; only enabled transitions contribute. -/
noncomputable def runMean {w : ℕ → α} (r : A.InfiniteRun w) : ℝ :=
  upperMean fun i => A.weight (r.state i) (w i) (r.state (i + 1)) (r.follows i)

/-- The infimum of the sums of accepting paths, or positive infinity if none exists. -/
noncomputable def sumValue (w : List α) : EReal :=
  ⨅ r : A.FiniteRun w, ((A.pathSum r.path : ℝ) : EReal)

/-- Infimum of the run means `runMean` over all runs on this infinite word, before any averaging
over words; it is $\top$ when the word has no run. -/
noncomputable def limAvgValue (w : ℕ → α) : EReal :=
  ⨅ r : A.InfiniteRun w, (A.runMean r : EReal)

/-- The finite-word value is infinite exactly outside the underlying NFA's language. -/
theorem sumValue_eq_top_iff (w : List α) : A.sumValue w = ⊤ ↔ w ∉ A.toNFA.accepts := by
  rw [sumValue, iInf_eq_top]
  constructor
  · intro h ⟨t, ht, hreach⟩
    obtain ⟨s, hs, hst⟩ := NFA.mem_evalFrom_iff_exists.mp hreach
    obtain ⟨p⟩ := NFA.mem_evalFrom_iff_nonempty_path.mp hst
    exact EReal.coe_ne_top _ (h ⟨s, t, hs, ht, p⟩)
  · intro h r
    exact (h ⟨r.last, r.accepts, NFA.mem_evalFrom_iff_exists.mpr
      ⟨r.first, r.starts, NFA.mem_evalFrom_iff_nonempty_path.mpr ⟨r.path⟩⟩⟩).elim

/-- A missing infinite run, not a high-cost run, is the only reason for a top word value. -/
theorem limAvgValue_eq_top_iff (w : ℕ → α) :
    A.limAvgValue w = ⊤ ↔ ¬ Nonempty (A.InfiniteRun w) := by
  rw [limAvgValue, iInf_eq_top]
  exact ⟨fun h ⟨r⟩ => EReal.coe_ne_top _ (h r), fun h r => (h ⟨r⟩).elim⟩

/-- On a constant weight sequence every nonempty prefix already has the limiting mean. -/
@[simp] theorem prefixMean_const (c : ℚ) (n : ℕ) : prefixMean (fun _ => c) n = c := by
  simp [prefixMean, nsmul_eq_mul, Nat.cast_add_one, mul_div_cancel_left₀, Nat.cast_add_one_ne_zero]

@[simp] theorem upperMean_const (c : ℚ) : upperMean (fun _ => c) = c := by
  simp [upperMean, funext (prefixMean_const c)]

/-- Bounds on every weight give the same bounds on every nonempty prefix mean. -/
theorem prefixMean_mem_Icc (c : ℕ → ℚ) (lo hi : ℝ) (h : ∀ i, (c i : ℝ) ∈ Set.Icc lo hi)
    (n : ℕ) : prefixMean c n ∈ Set.Icc lo hi := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  constructor
  · apply (le_div_iff₀ hn).mpr
    simpa [nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum (s := Finset.range (n + 1)) (fun i _ => (h i).1))
  · apply (div_le_iff₀ hn).mpr
    simpa [nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum (s := Finset.range (n + 1)) (fun i _ => (h i).2))

/-- A run on bounded edges cannot attain either infinity or escape the edge interval. -/
theorem upperMean_mem_Icc (c : ℕ → ℚ) (lo hi : ℝ) (h : ∀ i, (c i : ℝ) ∈ Set.Icc lo hi) :
    upperMean c ∈ Set.Icc lo hi := by
  have h' := prefixMean_mem_Icc c lo hi h
  have hhi := Eventually.of_forall (f := atTop) fun n => (h' n).2
  have hlo := Eventually.of_forall (f := atTop) fun n => (h' n).1
  exact ⟨le_limsup_of_frequently_le hlo.frequently ⟨hi, hhi⟩,
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlo) hhi⟩

/-- If all enabled transition weights lie in `[lo, hi]`, so does each infinite run's `runMean`. -/
private theorem runMean_mem_Icc (lo hi : ℚ)
    (bounds : ∀ s a t (h : t ∈ A.step s a), A.weight s a t h ∈ Set.Icc lo hi)
    {w : ℕ → α} (r : A.InfiniteRun w) : A.runMean r ∈ Set.Icc (lo : ℝ) (hi : ℝ) := by
  apply upperMean_mem_Icc
  simpa using (fun i : ℕ => bounds (r.state i) (w i) (r.state (i + 1)) (r.follows i))

/-- Taking an infimum retains a uniform lower bound, even on words with no run. -/
theorem le_limAvgValue (lo hi : ℚ)
    (bounds : ∀ s a t (h : t ∈ A.step s a), A.weight s a t h ∈ Set.Icc lo hi) (w : ℕ → α) :
    ((lo : ℝ) : EReal) ≤ A.limAvgValue w := by
  exact le_iInf fun r => EReal.coe_le_coe_iff.mpr (A.runMean_mem_Icc lo hi bounds r).1

/-- One run suffices for the common upper edge bound to apply to the word. -/
theorem limAvgValue_le (lo hi : ℚ)
    (bounds : ∀ s a t (h : t ∈ A.step s a), A.weight s a t h ∈ Set.Icc lo hi)
    (w : ℕ → α) (r : A.InfiniteRun w) : A.limAvgValue w ≤ ((hi : ℝ) : EReal) := by
  exact (iInf_le _ r).trans (EReal.coe_le_coe_iff.mpr (A.runMean_mem_Icc lo hi bounds r).2)

/-- The finite transition set has common rational weight bounds, even if it is empty. -/
theorem exists_weight_bounds : ∃ lo hi : ℚ,
    ∀ s a t (h : t ∈ A.step s a), A.weight s a t h ∈ Set.Icc lo hi := by
  let weight (e : {e : Q × α × Q // e.2.2 ∈ A.step e.1 e.2.1}) :=
    A.weight e.1.1 e.1.2.1 e.1.2.2 e.2
  obtain ⟨lo, hlo⟩ := (Set.finite_range weight).bddBelow
  obtain ⟨hi, hhi⟩ := (Set.finite_range weight).bddAbove
  exact ⟨lo, hi, fun s a t h =>
    ⟨hlo ⟨⟨(s, a, t), h⟩, rfl⟩, hhi ⟨⟨(s, a, t), h⟩, rfl⟩⟩⟩

/-- Every enabled transition has an integer weight: $\mathrm{weight}(s, a, t) \in \mathbb Z$
whenever $t \in \mathrm{step}(s, a)$. Integer weights are a restriction on enabled edges, not on
rounded run values. -/
def HasIntegerWeights : Prop :=
  ∀ s a t (h : t ∈ A.step s a), ∃ z : ℤ, A.weight s a t h = z

end WeightedNFA

end Cslib.Automata.WordProbability

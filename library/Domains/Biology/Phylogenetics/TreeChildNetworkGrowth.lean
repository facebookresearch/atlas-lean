/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Option

/-!
# Growth of the number of node-labelled tree-child networks

A tree-child network is a rooted binary phylogenetic network, here with a root of out-degree one,
in which every vertex with a child has a child of in-degree one. This module defines the numbers
of tree-child networks with all non-root vertices labelled and with labelled leaves, relates them,
and bounds the first by `(3/e^5)^(N/4) N^(5N/4)` up to a factor `exp(O(√N))`.

## Main definitions

* `IsTreeChild N G`: `G` is a tree-child network on the root and `N` labelled vertices;
* `nodeLabelledCount N`: the number of these networks;
* `leafLabelledCount n k`: the number of tree-child networks with `n` labelled leaves and `k`
  reticulations, up to isomorphism;
* `growthScale N`: the dominant factor `(3/e^5)^(N/4) N^(5N/4)`.

## Main result

* `nodeLabelledCount_growth`: the reduction of `nodeLabelledCount` to `leafLabelledCount`, its
  exponential growth rate, and a lower and an upper bound.
-/

@[expose] public section

namespace WantedExt.Biology.TreeChildNetworkGrowthWanted

open Classical in
/-- The number of parents of a vertex. -/
noncomputable def inDegree {V : Type*} [Fintype V] (G : Digraph V) (v : V) : ℕ :=
  (G.parentsOf v).card

/-- The number of children of a vertex. -/
noncomputable def outDegree {V : Type*} [Fintype V] (G : Digraph V) (v : V) : ℕ :=
  Nat.card {w : V // G.Adj v w}

/-- A tree-child network on the root `none` and the non-root vertices `Fin N`: an acyclic
directed graph in which every vertex is reachable from the root, the root has in-degree 0 and
out-degree 1, every other vertex is a leaf (in-degree 1, out-degree 0), a tree vertex (in-degree
1, out-degree 2) or a reticulation (in-degree 2, out-degree 1), and every vertex with a child has
a child of in-degree 1. Adjacency is a relation, so parallel edges are excluded. -/
def IsTreeChild (N : ℕ) (G : Digraph (Option (Fin N))) : Prop :=
  G.IsAcyclic ∧
    inDegree G none = 0 ∧ outDegree G none = 1 ∧
    (∀ v, Relation.ReflTransGen G.Adj none v) ∧
    (∀ v, v ≠ none →
      (inDegree G v = 1 ∧ (outDegree G v = 0 ∨ outDegree G v = 2)) ∨
        (inDegree G v = 2 ∧ outDegree G v = 1)) ∧
    ∀ v, outDegree G v ≠ 0 → ∃ w, G.Adj v w ∧ inDegree G w = 1

open Classical in
/-- The number of leaves of a finite directed graph, its vertices with no outgoing edge. -/
noncomputable def leafCount {V : Type*} [Fintype V] (G : Digraph V) : ℕ :=
  G.leaves.card

/-- The number of reticulation vertices of a binary phylogenetic network, its vertices of
in-degree 2. -/
noncomputable def reticulationCount {V : Type*} [Fintype V] (G : Digraph V) : ℕ :=
  Nat.card {v : V // inDegree G v = 2}

/-- The number of tree-child networks (in the sense of `IsTreeChild`) whose `N` non-root
vertices are bijectively labelled, counted once per adjacency relation on the root and the `N`
labelled vertices. -/
noncomputable def nodeLabelledCount (N : ℕ) : ℕ :=
  Nat.card {G : Digraph (Option (Fin N)) // IsTreeChild N G}

/-- Presentations of tree-child networks (in the sense of `IsTreeChild`) with `n` labelled
leaves and `k` reticulations: a tree-child network on `2(n + k) - 1` named non-root vertices
together with an injective labelling of its leaves by `1, …, n` that labels exactly the leaves.
Presentations that differ only in the names of the unlabelled vertices are identified by
`LeafLabelledIso`. -/
def LeafLabelledPresentation (n k : ℕ) :=
  {p : Digraph (Option (Fin (2 * (n + k) - 1))) ×
      (Fin n ↪ Option (Fin (2 * (n + k) - 1))) //
    IsTreeChild (2 * (n + k) - 1) p.1 ∧ reticulationCount p.1 = k ∧
      ∀ v, outDegree p.1 v = 0 ↔ ∃ i, p.2 i = v}

/-- Isomorphism of presentations, fixing the root and every leaf label. -/
def LeafLabelledIso (n k : ℕ) (p q : LeafLabelledPresentation n k) : Prop :=
  ∃ e : Option (Fin (2 * (n + k) - 1)) ≃ Option (Fin (2 * (n + k) - 1)),
    e none = none ∧ (∀ i, e (p.val.2 i) = q.val.2 i) ∧
      ∀ u v, p.val.1.Adj u v ↔ q.val.1.Adj (e u) (e v)

/-- `TC(n,k)`: the number of tree-child networks with `n` labelled leaves and `k` reticulations,
up to root- and label-preserving isomorphism, that is, the number of isomorphism classes of their
presentations. The notation `TC(n,k)` is that of Fuchs, Yu and Zhang. -/
noncomputable def leafLabelledCount (n k : ℕ) : ℕ :=
  Nat.card (Quot (LeafLabelledIso n k))

/-- The dominant factor `(3/e^5)^(N/4) N^(5N/4)`, with real exponents. -/
noncomputable def growthScale (N : ℕ) : ℝ :=
  (3 / Real.exp 5) ^ ((N : ℝ) / 4) * (N : ℝ) ^ (5 * (N : ℝ) / 4)

end WantedExt.Biology.TreeChildNetworkGrowthWanted

namespace Domains.Biology.Phylogenetics.TreeChildNetworkGrowth

/-! ### The recursion counting explorations -/

section Recursion

/-- The number of ways to complete an exploration in which `a` reticulations have one known parent,
`b` paths wait to be explored, `c` reticulations have no known parent yet and `d` further
paths start at a vertex with one parent. -/
private def completions (a b c d : ℕ) : ℕ :=
  if a + b + c + d = 0 then 1
  else (if 0 < c then completions (a + 1) b (c - 1) d else 0) +
    (if 0 < a then a * completions (a - 1) (b + 1) c d else 0) +
    (if 0 < d then completions a (b + 1) c (d - 1) else 0) +
    (if 0 < b then completions a (b - 1) c d else 0)
termination_by 3 * c + 2 * a + 2 * d + b

/-- The number of explorations with `s` reticulations, all with both parents known, `t` paths
starting at a vertex with one parent and `e` finished paths. -/
private def closed (s t e : ℕ) : ℕ :=
  if s + t < e then 0
  else if s + t + e = 0 then 1
  else (if 0 < s then (2 * s + t + e - 1) * closed (s - 1) t e else 0) +
    (if 0 < t then closed s (t - 1) e else 0) +
    (if 0 < e then closed s t (e - 1) else 0)
termination_by s + t + e

private theorem closed_of_lt {s t e : ℕ} (h : s + t < e) : closed s t e = 0 := by
  rw [closed, ite_eq_left h]

private theorem closed_zero : closed 0 0 0 = 1 := by
  rw [closed]; simp

private theorem closed_step {s t e : ℕ} (h : e ≤ s + t) (h0 : s + t + e ≠ 0) :
    closed s t e = (if 0 < s then (2 * s + t + e - 1) * closed (s - 1) t e else 0) +
      (if 0 < t then closed s (t - 1) e else 0) + (if 0 < e then closed s t (e - 1) else 0) := by
  rw [closed, ite_eq_right (by omega), ite_eq_right h0]

private theorem completions_zero : completions 0 0 0 0 = 1 := by
  rw [completions]; simp

private theorem completions_step {a b c d : ℕ} (h : a + b + c + d ≠ 0) :
    completions a b c d = (if 0 < c then completions (a + 1) b (c - 1) d else 0) +
      (if 0 < a then a * completions (a - 1) (b + 1) c d else 0) +
      (if 0 < d then completions a (b + 1) c (d - 1) else 0) +
      (if 0 < b then completions a (b - 1) c d else 0) := by
  rw [completions, ite_eq_right h]

/-! #### Duality -/

/-- The number of partial explorations with given numbers of steps of the four kinds. -/
private def partialCount (f s t e : ℕ) : ℕ :=
  if s ≤ f then (f + s + t + e).choose (f - s) * closed s t e else 0

private theorem partialCount_step (f s t e : ℕ) (h : f + s + t + e ≠ 0) (he : e ≤ s + t) :
    partialCount f s t e = (if f = 0 then 0 else partialCount (f - 1) s t e) +
      (if s = 0 then 0 else (f - (s - 1)) * partialCount f (s - 1) t e) +
      (if t = 0 then 0 else partialCount f s (t - 1) e) +
      (if e = 0 then 0 else partialCount f s t (e - 1)) := by
  rcases Nat.lt_or_ge f s with hfs | hfs
  · have h1 : ¬ s ≤ f := by omega
    have h2 : ¬ s ≤ f - 1 := by omega
    rcases Nat.lt_or_ge f (s - 1) with h3 | h3
    · have h3 : ¬ s - 1 ≤ f := by omega
      simp [partialCount, h1, h2, h3]
    · have h3 : f - (s - 1) = 0 := by omega
      simp [partialCount, h1, h2, h3]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hfs
  by_cases h0 : s + t + e = 0
  · obtain ⟨rfl, rfl, rfl⟩ : s = 0 ∧ t = 0 ∧ e = 0 := by omega
    have : r ≠ 0 := by omega
    simp [partialCount, this, closed_zero]
  obtain ⟨m, hm⟩ : ∃ m, s + r + s + t + e = m + 1 := ⟨s + r + s + t + e - 1, by omega⟩
  -- Pascal's rule: the last step opens a reticulation or not
  have hfirst : (if s + r = 0 then 0 else partialCount (s + r - 1) s t e) +
      m.choose r * closed s t e = (m + 1).choose r * closed s t e := by
    rcases r with _ | r
    · rcases s with _ | s
      · simp
      · simp [partialCount]
    · have h1 : s + (r + 1) ≠ 0 := by omega
      have h2 : s ≤ s + (r + 1) - 1 := by omega
      have h3 : s + (r + 1) - 1 + s + t + e = m := by omega
      have h4 : s + (r + 1) - 1 - s = r := by omega
      rw [ite_eq_right h1, partialCount, ite_eq_left h2, h3, h4, Nat.choose_succ_succ]
      ring
  have hsecond : (if s = 0 then 0 else (s + r - (s - 1)) * partialCount (s + r) (s - 1) t e) =
      m.choose r * (if 0 < s then (2 * s + t + e - 1) * closed (s - 1) t e else 0) := by
    rcases s with _ | s
    · simp
    · have h2 : s + 1 - 1 ≤ s + 1 + r := by omega
      have h3 : s + 1 + r + (s + 1 - 1) + t + e = m := by omega
      have h4 : s + 1 + r - (s + 1 - 1) = r + 1 := by omega
      have h5 : m - r = 2 * (s + 1) + t + e - 1 := by omega
      rw [ite_eq_right (by omega), ite_eq_left (by omega), partialCount, ite_eq_left h2, h3, h4,
        ← h5, ← mul_assoc, ← mul_assoc, ← Nat.choose_succ_right_eq, mul_comm (r + 1)]
  have hthird : (if t = 0 then 0 else partialCount (s + r) s (t - 1) e) =
      m.choose r * (if 0 < t then closed s (t - 1) e else 0) := by
    rcases t with _ | t
    · simp
    · have h3 : s + r + s + (t + 1 - 1) + e = m := by omega
      have h4 : s + r - s = r := by omega
      rw [ite_eq_right (by omega), ite_eq_left (by omega), partialCount, ite_eq_left (by omega),
        h3, h4]
  have hfourth : (if e = 0 then 0 else partialCount (s + r) s t (e - 1)) =
      m.choose r * (if 0 < e then closed s t (e - 1) else 0) := by
    rcases e with _ | e
    · simp
    · have h3 : s + r + s + t + (e + 1 - 1) = m := by omega
      have h4 : s + r - s = r := by omega
      rw [ite_eq_right (by omega), ite_eq_left (by omega), partialCount, ite_eq_left (by omega),
        h3, h4]
  have hlast : partialCount (s + r) s t e = (m + 1).choose r * closed s t e := by
    rw [partialCount, ite_eq_left (by omega), hm, show s + r - s = r by omega]
  rw [hlast, ← hfirst, hsecond, hthird, hfourth, closed_step he h0]
  ring

private def total (M n : ℕ) (h : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ f ∈ Finset.range M, ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M, ∑ e ∈ Finset.range M,
    if f + s + t + e = n then h f s t e else 0

private theorem sum_shift {M : ℕ} {φ : ℕ → ℕ} (h0 : φ 0 = 0) (hM : φ M = 0) :
    ∑ i ∈ Finset.range M, φ (i + 1) = ∑ i ∈ Finset.range M, φ i := by
  have h1 := Finset.sum_range_succ' φ M
  have h2 := Finset.sum_range_succ φ M
  omega

private theorem ite_shift {n x y : ℕ} {p : Prop} [Decidable p] (hp : ¬ p) (hxy : y = x + 1)
    (v : ℕ) :
    (if x = n then v else 0) = if y = n + 1 then if p then 0 else v else 0 := by
  subst hxy
  simp [hp]

private theorem total_shift_first {M n : ℕ} (hn : n + 1 < M) (h : ℕ → ℕ → ℕ → ℕ → ℕ) :
    total M n (fun f s t e => h (f + 1) s t e) =
      total M (n + 1) (fun f s t e => if f = 0 then 0 else h f s t e) := by
  refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) (sum_shift ?_ ?_)
  · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun e _ => ite_shift (by omega) (by omega) _
  · simp
  · exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ =>
      Finset.sum_eq_zero fun e _ => ite_eq_right (by omega)

private theorem total_shift_second {M n : ℕ} (hn : n + 1 < M) (h : ℕ → ℕ → ℕ → ℕ → ℕ) :
    total M n (fun f s t e => h f (s + 1) t e) =
      total M (n + 1) (fun f s t e => if s = 0 then 0 else h f s t e) := by
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (sum_shift ?_ ?_)
  · exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ =>
      ite_shift (by omega) (by omega) _
  · simp
  · exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun e _ => ite_eq_right (by omega)

private theorem total_shift_third {M n : ℕ} (hn : n + 1 < M) (h : ℕ → ℕ → ℕ → ℕ → ℕ) :
    total M n (fun f s t e => h f s (t + 1) e) =
      total M (n + 1) (fun f s t e => if t = 0 then 0 else h f s t e) := by
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun s _ => ?_
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (sum_shift ?_ ?_)
  · exact Finset.sum_congr rfl fun e _ => ite_shift (by omega) (by omega) _
  · simp
  · exact Finset.sum_eq_zero fun e _ => ite_eq_right (by omega)

private theorem total_shift_fourth {M n : ℕ} (hn : n + 1 < M) (h : ℕ → ℕ → ℕ → ℕ → ℕ) :
    total M n (fun f s t e => h f s t (e + 1)) =
      total M (n + 1) (fun f s t e => if e = 0 then 0 else h f s t e) := by
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => ?_
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (sum_shift ?_ ?_)
  · exact ite_shift (by omega) (by omega) _
  · simp
  · exact ite_eq_right (by omega)

private theorem total_add (M n : ℕ) (g h : ℕ → ℕ → ℕ → ℕ → ℕ) :
    total M n g + total M n h = total M n (fun f s t e => g f s t e + h f s t e) := by
  simp only [total, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

private theorem total_congr {M n : ℕ} {g h : ℕ → ℕ → ℕ → ℕ → ℕ}
    (H : ∀ f s t e, f + s + t + e = n → g f s t e = h f s t e) : total M n g = total M n h := by
  simp only [total]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h
  · exact H _ _ _ _ h
  · rfl

/-- The completions of the exploration reached after given numbers of steps. -/
private def remaining (k l f s t e : ℕ) : ℕ :=
  if s ≤ f ∧ e ≤ s + t ∧ f ≤ k ∧ t ≤ l then completions (f - s) (s + t - e) (k - f) (l - t) else 0

private theorem remaining_step {k l f s t e : ℕ} (h : f + s + t + e < 3 * k + 2 * l)
    (hs : s ≤ f) (he : e ≤ s + t) :
    remaining k l f s t e = remaining k l (f + 1) s t e + (f - s) * remaining k l f (s + 1) t e +
      remaining k l f s (t + 1) e + remaining k l f s t (e + 1) := by
  by_cases hk : f ≤ k ∧ t ≤ l
  · have h0 : f - s + (s + t - e) + (k - f) + (l - t) ≠ 0 := by omega
    rw [remaining, ite_eq_left ⟨hs, he, hk⟩, completions_step h0]
    congr 1
    · congr 1
      · congr 1
        · rcases Nat.lt_or_ge f k with h1 | h1
          · rw [ite_eq_left (by omega), remaining, ite_eq_left (by omega)]
            congr 1; omega
          · rw [ite_eq_right (by omega), remaining, ite_eq_right (by omega)]
        · rcases Nat.lt_or_ge s f with h1 | h1
          · rw [ite_eq_left (by omega), remaining, ite_eq_left (by omega)]
            congr 2
            omega
          · rw [ite_eq_right (by omega), show f - s = 0 by omega, zero_mul]
      · rcases Nat.lt_or_ge t l with h1 | h1
        · rw [ite_eq_left (by omega), remaining, ite_eq_left (by omega)]
          congr 1
          omega
        · rw [ite_eq_right (by omega), remaining, ite_eq_right (by omega)]
    · rcases Nat.lt_or_ge e (s + t) with h1 | h1
      · rw [ite_eq_left (by omega), remaining, ite_eq_left (by omega)]
        congr 1
      · rw [ite_eq_right (by omega), remaining, ite_eq_right (by omega)]
  · have h1 : remaining k l f s t e = 0 := ite_eq_right (by tauto)
    have h2 : remaining k l (f + 1) s t e = 0 := ite_eq_right (by omega)
    have h3 : remaining k l f (s + 1) t e = 0 := ite_eq_right (by tauto)
    have h4 : remaining k l f s (t + 1) e = 0 := ite_eq_right (by omega)
    have h5 : remaining k l f s t (e + 1) = 0 := ite_eq_right (by tauto)
    simp [h1, h2, h3, h4, h5]

private theorem total_const {k l M n : ℕ} (hn : n < 3 * k + 2 * l) (hM : n + 1 < M) :
    total M n (fun f s t e => partialCount f s t e * remaining k l f s t e) =
      total M (n + 1) (fun f s t e => partialCount f s t e * remaining k l f s t e) := by
  have h1 : total M n (fun f s t e => partialCount f s t e * remaining k l f s t e) =
      total M n (fun f s t e => partialCount (f + 1 - 1) s t e * remaining k l (f + 1) s t e) +
      total M n (fun f s t e => (f - (s + 1 - 1)) * partialCount f (s + 1 - 1) t e *
        remaining k l f (s + 1) t e) +
      total M n (fun f s t e => partialCount f s (t + 1 - 1) e * remaining k l f s (t + 1) e) +
      total M n (fun f s t e => partialCount f s t (e + 1 - 1) * remaining k l f s t (e + 1)) := by
    rw [total_add, total_add, total_add]
    refine total_congr fun f s t e hl => ?_
    simp only [Nat.add_sub_cancel]
    by_cases hs : s ≤ f
    · by_cases he : e ≤ s + t
      · rw [remaining_step (by omega) hs he]
        ring
      · simp [partialCount, closed_of_lt (Nat.lt_of_not_le he)]
    · simp [partialCount, hs]
  rw [h1, total_shift_first hM (fun f s t e => partialCount (f - 1) s t e * remaining k l f s t e),
    total_shift_second hM (fun f s t e => (f - (s - 1)) * partialCount f (s - 1) t e *
      remaining k l f s t e),
    total_shift_third hM (fun f s t e => partialCount f s (t - 1) e * remaining k l f s t e),
    total_shift_fourth hM (fun f s t e => partialCount f s t (e - 1) * remaining k l f s t e),
    total_add, total_add, total_add]
  refine total_congr fun f s t e hl => ?_
  by_cases he : e ≤ s + t
  · rw [partialCount_step f s t e (by omega) he]
    split_ifs <;> ring
  · have : remaining k l f s t e = 0 := ite_eq_right (by tauto)
    simp [this]

/-- Counting complete explorations from the start or from the end gives the same number. -/
private theorem completions_eq_closed (k l : ℕ) : completions 0 0 k l = closed k l (k + l) := by
  set M := 3 * k + 2 * l + 2 with hM
  have key : ∀ n, n ≤ 3 * k + 2 * l →
      total M 0 (fun f s t e => partialCount f s t e * remaining k l f s t e) =
        total M n (fun f s t e => partialCount f s t e * remaining k l f s t e) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun h => (ih (by omega)).trans (total_const (by omega) (by omega))
  have h0 : total M 0 (fun f s t e => partialCount f s t e * remaining k l f s t e) =
      completions 0 0 k l := by
    have hz : ∀ f s t e, (if f + s + t + e = 0 then
        partialCount f s t e * remaining k l f s t e else 0) =
        if f = 0 then if s = 0 then if t = 0 then if e = 0 then
          completions 0 0 k l else 0 else 0 else 0 else 0 := by
      intro f s t e
      split_ifs with h1 h2 h3 h4 h5 <;> try omega
      subst h2 h3 h4 h5
      simp [partialCount, remaining, closed_zero]
    simp only [total, hz]
    simp [hM]
  have h1 : total M (3 * k + 2 * l)
      (fun f s t e => partialCount f s t e * remaining k l f s t e) = closed k l (k + l) := by
    have hz : ∀ f s t e, (if f + s + t + e = 3 * k + 2 * l then
        partialCount f s t e * remaining k l f s t e else 0) =
        if f = k then if s = k then if t = l then if e = k + l then
          closed k l (k + l) else 0 else 0 else 0 else 0 := by
      intro f s t e
      by_cases h : s ≤ f ∧ e ≤ s + t ∧ f ≤ k ∧ t ≤ l
      · split_ifs with h1 h2 h3 h4 h5 <;> try omega
        subst h2 h3 h4 h5
        simp [partialCount, remaining, completions_zero]
      · have h' : remaining k l f s t e = 0 := ite_eq_right h
        rw [h', mul_zero]
        split_ifs <;> first | rfl | omega
    have h2 : k < M := by omega
    have h3 : l < M := by omega
    have h4 : k + l < M := by omega
    simp only [total, hz]
    simp [h2, h3, h4]
  rw [← h0, key _ le_rfl, h1]

end Recursion

/-! ### Bounds for the number of explorations -/

section RecursionBounds

open scoped Nat

/-! #### The upper bound -/

private theorem mul_choose_le (m t : ℕ) :
    (m + 2 * t + 1) * (m + t).choose t ≤ (m + 3) * (m + t + 2).choose t := by
  have h1 : (m + t).choose t * (m + t + 1) = (m + t + 1).choose t * (m + 1) := by
    rw [Nat.choose_mul_succ_eq]
    congr 1
    omega
  have h2 : (m + t + 1).choose t * (m + t + 2) = (m + t + 2).choose t * (m + 2) := by
    rw [Nat.choose_mul_succ_eq]
    congr 1
    omega
  refine Nat.le_of_mul_le_mul_right (c := (m + 1) * (m + 2)) ?_ (by positivity)
  calc (m + 2 * t + 1) * (m + t).choose t * ((m + 1) * (m + 2))
      ≤ (m + 3) * ((m + t).choose t * (m + t + 1) * (m + t + 2)) := by
        have : (m + 2 * t + 1) * ((m + 1) * (m + 2)) ≤ (m + 3) * ((m + t + 1) * (m + t + 2)) := by
          nlinarith [Nat.zero_le (m * t), Nat.zero_le (m * t ^ 2), Nat.zero_le (m ^ 2)]
        calc _ = (m + 2 * t + 1) * ((m + 1) * (m + 2)) * (m + t).choose t := by ring
          _ ≤ (m + 3) * ((m + t + 1) * (m + t + 2)) * (m + t).choose t :=
            Nat.mul_le_mul_right _ this
          _ = _ := by ring
    _ = (m + 3) * (m + t + 2).choose t * ((m + 1) * (m + 2)) := by
        rw [h1, show (m + t + 1).choose t * (m + 1) * (m + t + 2) =
          (m + t + 1).choose t * (m + t + 2) * (m + 1) by ring, h2]
        ring

/-- The upper bound for the number of ways to pair the reticulations with their first parents. -/
private def upper (s t : ℕ) : ℕ := 3 ^ s * s ! * (3 * s + t).choose t

private theorem upper_step (s t : ℕ) (h : s + t ≠ 0) :
    (if 0 < s then (3 * s + 2 * t - 2) * upper (s - 1) t else 0) +
      (if 0 < t then upper s (t - 1) else 0) ≤ upper s t := by
  rcases s with _ | s
  · rcases t with _ | t
    · omega
    · simp [upper]
  · have h1 := mul_choose_le (3 * s) t
    have h2 : (3 * (s + 1) + 2 * t - 2) * upper s t ≤
        3 ^ (s + 1) * (s + 1)! * (3 * s + t + 2).choose t := by
      rw [show 3 * (s + 1) + 2 * t - 2 = 3 * s + 2 * t + 1 by omega, upper, pow_succ,
        Nat.factorial_succ]
      calc (3 * s + 2 * t + 1) * (3 ^ s * s ! * (3 * s + t).choose t)
          = 3 ^ s * s ! * ((3 * s + 2 * t + 1) * (3 * s + t).choose t) := by ring
        _ ≤ 3 ^ s * s ! * ((3 * s + 3) * (3 * s + t + 2).choose t) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    rcases t with _ | t
    · simpa [upper] using h2
    · simp only [Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel]
      have h3 : (3 * (s + 1) + (t + 1)).choose (t + 1) =
          (3 * (s + 1) + t).choose t + (3 * s + (t + 1) + 2).choose (t + 1) := by
        rw [show 3 * (s + 1) + (t + 1) = (3 * (s + 1) + t) + 1 by ring, Nat.choose_succ_succ]
        congr 2
        ring
      calc _ ≤ 3 ^ (s + 1) * (s + 1)! * (3 * s + (t + 1) + 2).choose (t + 1) + upper (s + 1) t :=
            Nat.add_le_add_right h2 _
        _ = upper (s + 1) (t + 1) := by
            rw [upper, upper, h3]
            ring

private theorem closed_le_aux (n : ℕ) : ∀ s t e : ℕ, s + t + e = n → e ≤ s + t →
    closed s t e ≤ upper s t * (s + t + e).choose e := by
  induction n with
  | zero =>
    intro s t e h _
    obtain ⟨rfl, rfl, rfl⟩ : s = 0 ∧ t = 0 ∧ e = 0 := by omega
    simp [closed_zero, upper]
  | succ n ih =>
    intro s t e h he
    rw [closed_step he (by omega)]
    have h12 : (if 0 < s then (2 * s + t + e - 1) * closed (s - 1) t e else 0) +
        (if 0 < t then closed s (t - 1) e else 0) ≤ upper s t * (s + t + e - 1).choose e := by
      rcases Nat.lt_or_ge e (s + t) with h1 | h1
      · calc _ ≤ ((if 0 < s then (3 * s + 2 * t - 2) * upper (s - 1) t else 0) +
              (if 0 < t then upper s (t - 1) else 0)) * (s + t + e - 1).choose e := by
              rw [add_mul]
              refine Nat.add_le_add ?_ ?_
              · split_ifs with hs
                · have := ih (s - 1) t e (by omega) (by omega)
                  rw [show s - 1 + t + e = s + t + e - 1 by omega] at this
                  rw [mul_assoc]
                  exact Nat.mul_le_mul (by omega) this
                · simp
              · split_ifs with hs
                · have := ih s (t - 1) e (by omega) (by omega)
                  rwa [show s + (t - 1) + e = s + t + e - 1 by omega] at this
                · simp
          _ ≤ _ := Nat.mul_le_mul_right _ (upper_step s t (by omega))
      · have h2 : closed (s - 1) t e = 0 ∨ s = 0 := by
          rcases Nat.eq_zero_or_pos s with h3 | h3
          · exact Or.inr h3
          · exact Or.inl (closed_of_lt (by omega))
        have h4 : closed s (t - 1) e = 0 ∨ t = 0 := by
          rcases Nat.eq_zero_or_pos t with h3 | h3
          · exact Or.inr h3
          · exact Or.inl (closed_of_lt (by omega))
        have h5 : (if 0 < s then (2 * s + t + e - 1) * closed (s - 1) t e else 0) = 0 := by
          rcases h2 with h2 | h2 <;> simp [h2]
        have h6 : (if 0 < t then closed s (t - 1) e else 0) = 0 := by
          rcases h4 with h4 | h4 <;> simp [h4]
        rw [h5, h6]
        exact Nat.zero_le _
    rcases e with _ | e
    · simpa using h12
    · have h3 := ih s t e (by omega) (by omega)
      rw [ite_eq_left (Nat.succ_pos e), show s + t + (e + 1) = s + t + e + 1 by ring,
        Nat.choose_succ_succ, mul_add, add_comm]
      refine Nat.add_le_add h3 ?_
      simpa using h12

/-- **The upper bound for the number of explorations.** -/
private theorem closed_le (k l : ℕ) :
    closed k l (k + l) ≤ 4 ^ (k + l) * (3 ^ k * k ! * (3 * k + l).choose l) := by
  refine (closed_le_aux _ k l (k + l) rfl le_rfl).trans ?_
  rw [mul_comm, upper]
  refine Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans ?_)
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by omega)

/-! #### The lower bound -/

/-- The number of walks of length `n` from `0` to `j` with steps `1` and `-1` that stay in
`[0, L]`. -/
private def strip (L : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j => if j ≤ L then (if j = 0 then 0 else strip L n (j - 1)) + strip L n (j + 1) else 0

private theorem strip_eq_zero_of_lt (L : ℕ) : ∀ n j : ℕ, n < j → strip L n j = 0
  | 0, j, h => by simp [strip, Nat.pos_iff_ne_zero.1 h]
  | n + 1, j, h => by
    rw [strip, strip_eq_zero_of_lt L n (j + 1) (by omega),
      strip_eq_zero_of_lt L n (j - 1) (by omega)]
    simp

private theorem strip_eq_zero_of_gt (L : ℕ) : ∀ n j : ℕ, L < j → strip L n j = 0
  | 0, j, h => by rw [strip, ite_eq_right (by omega)]
  | n + 1, j, h => by rw [strip, ite_eq_right (by omega)]

/-- The weight of the step that gives the `i`-th reticulation its second parent, from below. -/
private def weight (L i : ℕ) : ℕ := max 1 (3 * (i - L))

private def lower (L s t : ℕ) : ℕ := (s + t).choose s * ∏ i ∈ Finset.range s, weight L (i + 1)

private theorem lower_step (L s t : ℕ) (h : s + t ≠ 0) :
    lower L s t = (if 0 < s then weight L s * lower L (s - 1) t else 0) +
      (if 0 < t then lower L s (t - 1) else 0) := by
  rcases s with _ | s
  · rcases t with _ | t
    · omega
    · simp [lower]
  · rcases t with _ | t
    · simp only [lower, Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel, Finset.prod_range_succ]
      simp [mul_comm]
    · simp only [lower, Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel, Finset.prod_range_succ]
      rw [show s + 1 + (t + 1) = (s + (t + 1)) + 1 by ring, Nat.choose_succ_succ,
        show s + 1 + t = s + (t + 1) by ring]
      ring

private theorem le_closed_aux {L : ℕ} (hL : 1 ≤ L) (n : ℕ) : ∀ s t e : ℕ, s + t + e = n →
    e ≤ s + t → s + t - e ≤ L → strip L n (s + t - e) * lower L s t ≤ closed s t e := by
  induction n with
  | zero =>
    intro s t e h _ _
    obtain ⟨rfl, rfl, rfl⟩ : s = 0 ∧ t = 0 ∧ e = 0 := by omega
    simp [closed_zero, lower, strip]
  | succ n ih =>
    intro s t e h he hj
    rw [closed_step he (by omega), strip, ite_eq_left hj, add_mul]
    refine Nat.add_le_add ?_ ?_
    · by_cases h0 : s + t - e = 0
      · simp [h0]
      · rw [ite_eq_right h0, lower_step L s t (by omega), mul_add]
        refine Nat.add_le_add ?_ ?_
        · split_ifs with hs
          · have h1 := ih (s - 1) t e (by omega) (by omega) (by omega)
            rw [show s - 1 + t - e = s + t - e - 1 by omega] at h1
            rw [mul_left_comm]
            exact Nat.mul_le_mul (max_le (by omega) (by omega)) h1
          · simp
        · split_ifs with ht
          · have h2 := ih s (t - 1) e (by omega) (by omega) (by omega)
            rwa [show s + (t - 1) - e = s + t - e - 1 by omega] at h2
          · simp
    · split_ifs with h0
      · rcases Nat.lt_or_ge L (s + t - e + 1) with h1 | h1
        · simp [strip_eq_zero_of_gt L n _ h1]
        · have h2 := ih s t (e - 1) (by omega) (by omega) (by omega)
          rwa [show s + t - (e - 1) = s + t - e + 1 by omega] at h2
      · simp [strip_eq_zero_of_lt L n (s + t - e + 1) (by omega)]

private theorem one_le_strip {L : ℕ} (hL : 1 ≤ L) : ∀ n j : ℕ, j ≤ L → j ≤ n → Even (n + j) →
    1 ≤ strip L n j
  | 0, j, _, h, _ => by simp [strip, Nat.le_zero.1 h]
  | n + 1, j, h1, h2, h3 => by
    rw [strip, ite_eq_left h1]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have := one_le_strip hL n 1 hL (by rcases h3 with ⟨r, hr⟩; omega) (by simpa using h3)
      simpa using this
    · have := one_le_strip hL n (j - 1) (by omega) (by omega)
        (by rcases h3 with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩)
      rw [ite_eq_right (by omega)]
      omega

private theorem le_strip {L : ℕ} (hL : 1 ≤ L) (n : ℕ) : ∀ j : ℕ, j ≤ L → Even (L + n + j) →
    (2 * Real.cos (Real.pi / (L + 2))) ^ n * Real.sin (Real.pi / (L + 2) * (j + 1)) ≤
      strip L (L + n) j := by
  have hL2 : (0 : ℝ) < L + 2 := by positivity
  have hcos : 0 ≤ Real.cos (Real.pi / (L + 2)) := by
    refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
    · have := Real.pi_pos
      have : 0 ≤ Real.pi / (L + 2) := by positivity
      linarith
    · exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith [L.cast_nonneg (α := ℝ)])
  induction n with
  | zero =>
    intro j h1 h2
    have : (1 : ℝ) ≤ strip L L j := by exact_mod_cast one_le_strip hL L j h1 h1 h2
    simpa using (Real.sin_le_one _).trans this
  | succ n ih =>
    intro j h1 h2
    set θ := Real.pi / (L + 2) with hθ
    rw [← add_assoc, strip, ite_eq_left h1]
    have hlow : (2 * Real.cos θ) ^ n * Real.sin (θ * j) ≤
        ((if j = 0 then 0 else strip L (L + n) (j - 1) : ℕ) : ℝ) := by
      split_ifs with h0
      · simp [h0]
      · have := ih (j - 1) (by omega) (by rcases h2 with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩)
        rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at this
    have hhigh : (2 * Real.cos θ) ^ n * Real.sin (θ * (j + 2)) ≤ (strip L (L + n) (j + 1) : ℝ) := by
      rcases Nat.lt_or_ge j L with h0 | h0
      · have := ih (j + 1) (by omega) (by rcases h2 with ⟨r, hr⟩; exact ⟨r, by omega⟩)
        rwa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] at this
      · have : θ * (j + 2) = Real.pi := by
          rw [show j = L by omega, hθ]
          field_simp
        rw [this, Real.sin_pi, mul_zero]
        exact Nat.cast_nonneg _
    have hsum : Real.sin (θ * j) + Real.sin (θ * (j + 2)) =
        2 * Real.cos θ * Real.sin (θ * (j + 1)) := by
      rw [show θ * j = θ * (j + 1) - θ by ring, show θ * (j + 2) = θ * (j + 1) + θ by ring,
        Real.sin_sub, Real.sin_add]
      ring
    calc (2 * Real.cos θ) ^ (n + 1) * Real.sin (θ * (j + 1))
        = (2 * Real.cos θ) ^ n * Real.sin (θ * j) +
          (2 * Real.cos θ) ^ n * Real.sin (θ * (j + 2)) := by
          rw [← mul_add, hsum]
          ring
      _ ≤ _ := by
          push_cast
          exact add_le_add (by exact_mod_cast hlow) hhigh

private theorem le_prod_weight {L k : ℕ} (h : L ≤ k) :
    3 ^ (k - L) * (k - L)! ≤ ∏ i ∈ Finset.range k, weight L (i + 1) := by
  induction k, h using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, pow_zero, Nat.factorial_zero, mul_one]
    exact Finset.one_le_prod fun i _ => le_max_left _ _
  | succ k hk ih =>
    rw [Finset.prod_range_succ, show k + 1 - L = k - L + 1 by omega, Nat.factorial_succ, pow_succ]
    calc _ = 3 ^ (k - L) * (k - L)! * (3 * (k + 1 - L)) := by
          rw [show k + 1 - L = k - L + 1 by omega]; ring
      _ ≤ _ := Nat.mul_le_mul ih (le_max_right _ _)

/-- **The lower bound for the number of explorations.** -/
private theorem le_closed {k l L : ℕ} (hL : 1 ≤ L) (hk : L ≤ k) :
    (2 * Real.cos (Real.pi / (L + 2))) ^ (2 * (k + l) - L) * Real.sin (Real.pi / (L + 2)) *
      ((k + l).choose k * (3 ^ (k - L) * (k - L)!)) ≤ closed k l (k + l) := by
  have h1 := le_strip hL (2 * (k + l) - L) 0 (Nat.zero_le _) ⟨k + l, by omega⟩
  have h2 := le_closed_aux hL _ k l (k + l) rfl le_rfl (by omega)
  rw [show L + (2 * (k + l) - L) = k + l + (k + l) by omega] at h1
  rw [Nat.sub_self] at h2
  rw [Nat.cast_zero, zero_add, mul_one] at h1
  calc _ ≤ (strip L (k + l + (k + l)) 0 : ℝ) * lower L k l := by
        refine mul_le_mul h1 ?_ (by positivity) (Nat.cast_nonneg _)
        rw [lower]
        exact_mod_cast Nat.mul_le_mul_left _ (le_prod_weight hk)
    _ ≤ _ := by exact_mod_cast h2

end RecursionBounds

/-! ### Exploring a network -/

section Exploration

open scoped Nat

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The children of `u`, when `P v` is the set of parents of `v`. -/
private def children (P : V → Finset V) (u : V) : Finset V := {v | u ∈ P v}

private theorem mem_children {P : V → Finset V} {u v : V} : v ∈ children P u ↔ u ∈ P v := by
  simp [children]

/-- The parent sets `P` and the main children `m` describe a tree-child network with root `r`. The
main child of a leaf is the leaf itself. -/
private structure IsNet (r : V) (P : V → Finset V) (m : V → V) : Prop where
  acyclic : ∃ rk : V → ℕ, ∀ v, ∀ u ∈ P v, rk u < rk v
  root : P r = ∅
  card : ∀ v, v ≠ r → (P v).card = 1 ∨ (P v).card = 2
  single : ∀ v, v = r ∨ (P v).card = 2 → children P v = {m v}
  tree : ∀ v, v ≠ r → (P v).card = 1 →
    (m v = v ∧ children P v = ∅) ∨ ∃ w, w ≠ m v ∧ children P v = {m v, w}
  main : ∀ v, m v ≠ v → (P (m v)).card = 1

/-- The number of reticulations. -/
private def reticulations (P : V → Finset V) : ℕ :=
  (Finset.univ.filter fun v => (P v).card = 2).card

/-- A stage of the exploration of a network: the parent sets and main children found so far, the
set `W` of explored vertices, the vertex `cur` to explore next, the set `o` of vertices known as
the only explored parent of a reticulation, and the list `q` of the parent sets of the vertices
from which the exploration resumes later. -/
private structure Stage (V : Type*) where
  P : V → Finset V
  m : V → V
  W : Finset V
  cur : V
  o : Finset V
  q : List (Finset V)

/-- A vertex whose second child is not found yet. -/
private def Stage.Pending (τ : Stage V) (v : V) : Prop := v ∈ τ.o ∨ ∃ S ∈ τ.q, v ∈ S

/-- The vertices found so far. -/
private def Stage.found (τ : Stage V) : Finset V := insert τ.cur τ.W

/-- The vertex to explore next is the root or a reticulation. -/
private def Stage.Unary (r : V) (τ : Stage V) : Prop := τ.cur = r ∨ (τ.P τ.cur).card = 2

/-- The conditions satisfied by the stages of an exploration from `r`. -/
private structure Stage.Valid (r : V) (τ : Stage V) : Prop where
  cur_notMem : τ.cur ∉ τ.W
  root_mem : r ∈ τ.found
  acyclic : ∃ rk : V → ℕ, ∀ v, ∀ u ∈ τ.P v, rk u < rk v
  root : τ.P r = ∅
  empty : ∀ v ∉ τ.found, τ.P v = ∅
  subset : ∀ v, τ.P v ⊆ τ.W
  card : ∀ v ∈ τ.found, v ≠ r → (τ.P v).card = 1 ∨ (τ.P v).card = 2
  single : ∀ v ∈ τ.W, v = r ∨ (τ.P v).card = 2 → children τ.P v = {τ.m v}
  tree : ∀ v ∈ τ.W, v ≠ r → (τ.P v).card = 1 → ¬ τ.Pending v →
    (τ.m v = v ∧ children τ.P v = ∅) ∨ ∃ w, w ≠ τ.m v ∧ children τ.P v = {τ.m v, w}
  main : ∀ v ∈ τ.W, τ.m v ≠ v → (τ.P (τ.m v)).card = 1
  pending : ∀ v, τ.Pending v → v ∈ τ.W ∧ v ≠ r ∧ (τ.P v).card = 1 ∧ children τ.P v = {τ.m v}
  card_q : ∀ S ∈ τ.q, S.card = 1 ∨ S.card = 2
  disj_o : ∀ S ∈ τ.q, Disjoint S τ.o
  disj_q : τ.q.Pairwise Disjoint

/-- The network given by `P` and `m` is explored through the stage `τ`. -/
private structure Stage.Agrees (τ : Stage V) (P : V → Finset V) (m : V → V) : Prop where
  P_eq : ∀ v ∈ τ.found, P v = τ.P v
  m_eq : ∀ v ∈ τ.W, m v = τ.m v
  mem_q : ∀ S, S ∈ τ.q ↔ ∃ z ∉ τ.found, P z = S ∧ S ⊆ τ.W
  mem_o : ∀ p, p ∈ τ.o ↔ p ∈ τ.W ∧ ∃ z ∉ τ.found, ∃ p' ∉ τ.W, P z = {p, p'}

/-! #### The number of completions of a stage -/

/-- The number of ways to complete an exploration with `u` vertices still to find, `a` reticulations
with one known parent and `f` known reticulations, to a network with `k` reticulations. The
Boolean says whether the next vertex is the root or a reticulation, and the list says which of the
waiting vertices are reticulations. -/
private def ways (k : ℕ) : ℕ → Bool → ℕ → List Bool → ℕ → ℕ
  | 0, t, a, q, f => if t = false ∧ a = 0 ∧ q = [] ∧ f = k then 1 else 0
  | v + 1, true, a, q, f => ways k v false a q f
  | v + 1, false, a, q, f => ways k v false (a + 1) q (f + 1) +
      a * ways k v false (a - 1) (q ++ [true]) f + ways k v false a (q ++ [false]) f +
      match q with
      | [] => 0
      | b :: q' => ways k v b a q' f

private theorem ways_succ (k v a : ℕ) (q : List Bool) (f : ℕ) :
    ways k (v + 1) false a q f = ways k v false (a + 1) q (f + 1) +
      a * ways k v false (a - 1) (q ++ [true]) f + ways k v false a (q ++ [false]) f +
      match q with
      | [] => 0
      | b :: q' => ways k v b a q' f := rfl

private theorem ways_eq_zero_of_lt {k : ℕ} (u : ℕ) :
    ∀ t a q f, k < f → ways k u t a q f = 0 := by
  induction u with
  | zero => intro t a q f hf; simp [ways, hf.ne']
  | succ v ih =>
    intro t a q f hf
    rcases t with _ | _
    · rw [ways_succ, ih _ _ _ _ (by omega), ih _ _ _ _ hf, ih _ _ _ _ hf]
      rcases q with _ | ⟨b, q⟩
      · rfl
      · simpa using ih b a q f hf
    · exact ih _ _ _ _ hf

private theorem ways_eq_zero {k : ℕ} (u : ℕ) : ∀ t a q f, f ≤ k →
    u < 4 * (k - f) + 3 * a + q.length + q.count true + t.toNat → ways k u t a q f = 0 := by
  induction u with
  | zero =>
    intro t a q f hf hu
    rw [ways, ite_eq_right]
    rintro ⟨rfl, rfl, rfl, rfl⟩
    simp at hu
  | succ v ih =>
    intro t a q f hf hu
    rcases t with _ | _
    · rw [Bool.toNat_false, add_zero] at hu
      have h1 : ways k v false (a + 1) q (f + 1) = 0 := by
        rcases Nat.lt_or_ge k (f + 1) with h | h
        · exact ways_eq_zero_of_lt v _ _ _ _ h
        · exact ih _ _ _ _ h (by simp; omega)
      have h2 : a * ways k v false (a - 1) (q ++ [true]) f = 0 := by
        rcases a with _ | a
        · simp
        · rw [ih _ _ _ _ hf (by simp; omega), mul_zero]
      have h3 : ways k v false a (q ++ [false]) f = 0 := ih _ _ _ _ hf (by simp; omega)
      rw [ways_succ, h1, h2, h3]
      rcases q with _ | ⟨b, q⟩
      · rfl
      · simp only [List.length_cons, List.count_cons] at hu
        simpa using ih b a q f hf (by rcases b with _ | _ <;> simp at hu ⊢ <;> omega)
    · rw [Bool.toNat_true] at hu
      exact ih _ _ _ _ hf (by simp; omega)

private theorem ways_eq_completions {k : ℕ} (u : ℕ) : ∀ a q f c d, f + c = k →
    u = 4 * c + 3 * a + 2 * d + q.length + q.count true →
    ways k u false a q f = completions a q.length c d := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro a q f c d hf hu
    rcases u with _ | v
    · obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ c = 0 ∧ d = 0 := by omega
      obtain rfl : q = [] := List.length_eq_zero_iff.1 (by omega)
      simp [ways, completions_zero, show f = k by omega]
    · have hq : q.count true ≤ q.length := List.count_le_length
      rw [ways_succ, completions_step (by omega)]
      congr 1
      · congr 1
        · congr 1
          · split_ifs with h
            · exact ih v (by omega) _ _ _ _ _ (by omega) (by omega)
            · exact ways_eq_zero_of_lt v _ _ _ _ (by omega)
          · split_ifs with h
            · rw [ih v (by omega) (a - 1) (q ++ [true]) f c d hf (by simp; omega)]
              simp
            · rw [show a = 0 by omega, zero_mul]
        · split_ifs with h
          · rw [ih v (by omega) a (q ++ [false]) f c (d - 1) hf (by simp; omega)]
            simp
          · exact ways_eq_zero v _ _ _ _ (by omega) (by simp; omega)
      · rcases q with _ | ⟨_ | _, q⟩
        · rfl
        · simp only [List.length_cons, List.count_cons] at hu
          simpa using ih v (by omega) a q f c d hf (by simp at hu; omega)
        · simp only [List.length_cons, List.count_cons] at hu
          rcases v with _ | v
          · simp at hu
            omega
          · simpa [ways] using ih v (by omega) a q f c d hf (by simp at hu; omega)

/-! #### The steps of an exploration -/

private theorem children_update {P : V → Finset V} {x : V} (hx : P x = ∅) (S : Finset V) (v : V) :
    children (Function.update P x S) v =
      if v ∈ S then insert x (children P v) else children P v := by
  ext w
  by_cases hw : w = x
  · subst hw
    split_ifs with h <;> simp [mem_children, h, hx]
  · split_ifs with h <;> simp [mem_children, hw]

omit [Fintype V] in
private theorem acyclic_update [Finite V] {P : V → Finset V} {x : V}
    (h : ∃ rk : V → ℕ, ∀ v, ∀ u ∈ P v, rk u < rk v) (hx : ∀ v, x ∉ P v) {S : Finset V}
    (hS : x ∉ S) : ∃ rk : V → ℕ, ∀ v, ∀ u ∈ Function.update P x S v, rk u < rk v := by
  have := Fintype.ofFinite V
  obtain ⟨rk, hrk⟩ := h
  refine ⟨Function.update rk x (Finset.univ.sup rk + 1), fun v u hu => ?_⟩
  by_cases hv : v = x
  · subst hv
    rw [Function.update_self] at hu ⊢
    rw [Function.update_of_ne (by rintro rfl; exact hS hu)]
    exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ u))
  · rw [Function.update_of_ne hv] at hu ⊢
    rw [Function.update_of_ne (by rintro rfl; exact hx v hu)]
    exact hrk v u hu

/-- The exploration goes on from `cur` to its main child `x`. -/
private def Stage.move (τ : Stage V) (x : V) (o : Finset V) (q : List (Finset V)) : Stage V where
  P := Function.update τ.P x {τ.cur}
  m := Function.update τ.m τ.cur x
  W := insert τ.cur τ.W
  cur := x
  o := o
  q := q

/-- The vertex `cur` is a leaf and the exploration resumes from `z`, with parent set `S`. -/
private def Stage.resume (τ : Stage V) (z : V) (S : Finset V) (q : List (Finset V)) :
    Stage V where
  P := Function.update τ.P z S
  m := Function.update τ.m τ.cur τ.cur
  W := insert τ.cur τ.W
  cur := z
  o := τ.o
  q := q

/-! #### Networks explored through a stage -/

section Agrees

variable {r : V} {P : V → Finset V} {m : V → V}

private theorem IsNet.notMem_self (h : IsNet r P m) (v : V) : v ∉ P v := by
  obtain ⟨rk, hrk⟩ := h.acyclic
  exact fun hv => lt_irrefl _ (hrk v v hv)

/-- The main child of a vertex that is not a leaf has this vertex as its only parent. -/
private theorem IsNet.eq_singleton (h : IsNet r P m) {v : V} (hv : m v ≠ v) : P (m v) = {v} := by
  have hmem : v ∈ P (m v) := by
    rw [← mem_children]
    by_cases h1 : v = r ∨ (P v).card = 2
    · simp [h.single v h1]
    · push Not at h1
      rcases h.tree v h1.1 ((h.card v h1.1).resolve_right h1.2) with h2 | ⟨w, -, h2⟩
      · exact absurd h2.1 hv
      · simp [h2]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (h.main v hv)
  rw [ha, Finset.mem_singleton] at hmem
  rw [ha, hmem]

private theorem IsNet.ne_of_unary (h : IsNet r P m) {v : V} (hv : v = r ∨ (P v).card = 2) :
    m v ≠ v := by
  intro hm
  have h1 : v ∈ children P v := by simp [h.single v hv, hm]
  exact h.notMem_self v (mem_children.1 h1)

private theorem Stage.Agrees.main_notMem {τ : Stage V} (hτ : τ.Valid r) (h : τ.Agrees P m)
    (hN : IsNet r P m) (hm : m τ.cur ≠ τ.cur) : m τ.cur ∉ τ.found := by
  intro hx
  have h1 := hN.eq_singleton hm
  rw [h.P_eq _ hx] at h1
  exact hτ.cur_notMem (hτ.subset _ (h1 ▸ Finset.mem_singleton_self _))

private theorem Stage.pending_subset {τ : Stage V} (hτ : τ.Valid r) {S : Finset V}
    (hS : S ∈ τ.q) : S ⊆ τ.W :=
  fun _ hv => (hτ.pending _ (Or.inr ⟨S, hS, hv⟩)).1

omit [Fintype V] in
private theorem Stage.found_move {τ : Stage V} (x : V) (o : Finset V) (q : List (Finset V)) :
    (τ.move x o q).found = insert x τ.found := rfl

omit [Fintype V] in
private theorem Stage.found_resume {τ : Stage V} (z : V) (S : Finset V) (q : List (Finset V)) :
    (τ.resume z S q).found = insert z τ.found := rfl

/-- A network explored through the stage after a move is given by the same data on the vertices
found before, and conversely. -/
private theorem Stage.agrees_move_iff {τ : Stage V} (hτ : τ.Valid r) {x : V} (hx : x ∉ τ.found)
    {o : Finset V} {q : List (Finset V)} :
    (τ.move x o q).Agrees P m ↔ (∀ v ∈ τ.found, P v = τ.P v) ∧ (∀ v ∈ τ.W, m v = τ.m v) ∧
      P x = {τ.cur} ∧ m τ.cur = x ∧
      (∀ S, S ∈ q ↔ ∃ z ∉ insert x τ.found, P z = S ∧ S ⊆ insert τ.cur τ.W) ∧
      ∀ p, p ∈ o ↔ p ∈ insert τ.cur τ.W ∧
        ∃ z ∉ insert x τ.found, ∃ p' ∉ insert τ.cur τ.W, P z = {p, p'} := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv => ?_, ?_, ?_, h.mem_q, h.mem_o⟩
    · have := h.P_eq v (Finset.mem_insert_of_mem hv)
      simp only [Stage.move] at this
      rwa [Function.update_of_ne (by rintro rfl; exact hx hv)] at this
    · have := h.m_eq v (Finset.mem_insert_of_mem hv)
      simp only [Stage.move] at this
      rwa [Function.update_of_ne (by rintro rfl; exact hτ.cur_notMem hv)] at this
    · simpa [Stage.move] using h.P_eq x (Finset.mem_insert_self _ _)
    · simpa [Stage.move] using h.m_eq τ.cur (Finset.mem_insert_self _ _)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_, h5, h6⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · simpa [Stage.move] using h3
      · simp only [Stage.move]
        rw [Function.update_of_ne (by rintro rfl; exact hx hv)]
        exact h1 v hv
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · simpa [Stage.move] using h4
      · simp only [Stage.move]
        rw [Function.update_of_ne (by rintro rfl; exact hτ.cur_notMem hv)]
        exact h2 v hv

private theorem Stage.agrees_resume_iff {τ : Stage V} (hτ : τ.Valid r) {z : V} (hz : z ∉ τ.found)
    {S : Finset V} {q : List (Finset V)} :
    (τ.resume z S q).Agrees P m ↔ (∀ v ∈ τ.found, P v = τ.P v) ∧ (∀ v ∈ τ.W, m v = τ.m v) ∧
      P z = S ∧ m τ.cur = τ.cur ∧
      (∀ S, S ∈ q ↔ ∃ w ∉ insert z τ.found, P w = S ∧ S ⊆ insert τ.cur τ.W) ∧
      ∀ p, p ∈ τ.o ↔ p ∈ insert τ.cur τ.W ∧
        ∃ w ∉ insert z τ.found, ∃ p' ∉ insert τ.cur τ.W, P w = {p, p'} := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv => ?_, ?_, ?_, h.mem_q, h.mem_o⟩
    · have := h.P_eq v (Finset.mem_insert_of_mem hv)
      simp only [Stage.resume] at this
      rwa [Function.update_of_ne (by rintro rfl; exact hz hv)] at this
    · have := h.m_eq v (Finset.mem_insert_of_mem hv)
      simp only [Stage.resume] at this
      rwa [Function.update_of_ne (by rintro rfl; exact hτ.cur_notMem hv)] at this
    · simpa [Stage.resume] using h.P_eq z (Finset.mem_insert_self _ _)
    · simpa [Stage.resume] using h.m_eq τ.cur (Finset.mem_insert_self _ _)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_, h5, h6⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · simpa [Stage.resume] using h3
      · simp only [Stage.resume]
        rw [Function.update_of_ne (by rintro rfl; exact hz hv)]
        exact h1 v hv
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · simpa [Stage.resume] using h4
      · simp only [Stage.resume]
        rw [Function.update_of_ne (by rintro rfl; exact hτ.cur_notMem hv)]
        exact h2 v hv

private theorem IsNet.exists_other (hN : IsNet r P m) {v : V} (h1 : v ≠ r)
    (h2 : (P v).card = 1) (h3 : m v ≠ v) : ∃ w, w ≠ m v ∧ children P v = {m v, w} := by
  rcases hN.tree v h1 h2 with h | h
  · exact absurd h.1 h3
  · exact h

omit [Fintype V] in
private theorem subset_of_insert {c : V} {S W : Finset V} (h : S ⊆ insert c W) (hc : c ∉ S) :
    S ⊆ W := (Finset.subset_insert_iff_of_notMem hc).1 h

/-- From the root or a reticulation, the exploration moves to the only child. -/
private theorem Stage.agrees_unary {τ : Stage V} (hτ : τ.Valid r) (hN : IsNet r P m)
    (hu : τ.Unary r) : τ.Agrees P m ↔ ∃ x ∉ τ.found, (τ.move x τ.o τ.q).Agrees P m := by
  have hself : τ.cur ∈ τ.found := Finset.mem_insert_self _ _
  have key : ∀ x, (∀ v ∈ τ.found, P v = τ.P v) → m τ.cur = x → ∀ z, z ≠ x → τ.cur ∉ P z := by
    intro x h1 hx z hz hmem
    have hu' : τ.cur = r ∨ (P τ.cur).card = 2 := by rwa [h1 _ hself]
    have := mem_children.2 hmem
    rw [hN.single _ hu', hx, Finset.mem_singleton] at this
    exact hz this
  constructor
  · intro h
    have hm : m τ.cur ≠ τ.cur := hN.ne_of_unary (by rw [h.P_eq _ hself]; exact hu)
    have hx := h.main_notMem hτ hN hm
    have hP := hN.eq_singleton hm
    refine ⟨m τ.cur, hx, (Stage.agrees_move_iff hτ hx).2
      ⟨h.P_eq, h.m_eq, hP, rfl, fun S => ⟨fun hS => ?_, ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩⟩
    · obtain ⟨z, hz, rfl, hSW⟩ := (h.mem_q S).1 hS
      refine ⟨z, fun hz' => ?_, rfl, hSW.trans (Finset.subset_insert _ _)⟩
      rcases Finset.mem_insert.1 hz' with rfl | hz'
      · exact hτ.cur_notMem (hSW (hP ▸ Finset.mem_singleton_self _))
      · exact hz hz'
    · rintro ⟨z, hz, rfl, hSW⟩
      rw [Finset.mem_insert, not_or] at hz
      exact (h.mem_q _).2 ⟨z, hz.2, rfl, subset_of_insert hSW (key _ h.P_eq rfl z hz.1)⟩
    · obtain ⟨hpW, z, hz, p', hp', hPz⟩ := (h.mem_o p).1 hp
      have hzx : z ≠ m τ.cur := by
        rintro rfl
        have : p ∈ P (m τ.cur) := by simp [hPz]
        rw [hP, Finset.mem_singleton] at this
        exact hτ.cur_notMem (this ▸ hpW)
      refine ⟨Finset.mem_insert_of_mem hpW, z, by simp [hzx, hz], p', ?_, hPz⟩
      rw [Finset.mem_insert, not_or]
      refine ⟨?_, hp'⟩
      rintro rfl
      exact key _ h.P_eq rfl z hzx (by simp [hPz])
    · rintro ⟨hpW, z, hz, p', hp', hPz⟩
      rw [Finset.mem_insert, not_or] at hz hp'
      refine (h.mem_o p).2 ⟨(Finset.mem_insert.1 hpW).resolve_left ?_, z, hz.2, p', hp'.2, hPz⟩
      rintro rfl
      exact key _ h.P_eq rfl z hz.1 (by simp [hPz])
  · rintro ⟨x, hx, h⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (Stage.agrees_move_iff hτ hx).1 h
    refine ⟨h1, h2, fun S => ⟨fun hS => ?_, ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩
    · obtain ⟨z, hz, rfl, hSW⟩ := (h5 S).1 hS
      exact ⟨z, fun hz' => hz (Finset.mem_insert_of_mem hz'), rfl, Stage.pending_subset hτ hS⟩
    · rintro ⟨z, hz, rfl, hSW⟩
      refine (h5 _).2 ⟨z, ?_, rfl, hSW.trans (Finset.subset_insert _ _)⟩
      rw [Finset.mem_insert, not_or]
      refine ⟨?_, hz⟩
      rintro rfl
      exact hτ.cur_notMem (hSW (h3 ▸ Finset.mem_singleton_self _))
    · obtain ⟨hpW, z, hz, p', hp', hPz⟩ := (h6 p).1 hp
      exact ⟨(hτ.pending p (Or.inl hp)).1, z, fun hz' => hz (Finset.mem_insert_of_mem hz'), p',
        fun hp'' => hp' (Finset.mem_insert_of_mem hp''), hPz⟩
    · rintro ⟨hpW, z, hz, p', hp', hPz⟩
      have hzx : z ≠ x := by
        rintro rfl
        have : p ∈ P z := by simp [hPz]
        rw [h3, Finset.mem_singleton] at this
        exact hτ.cur_notMem (this ▸ hpW)
      refine (h6 p).2 ⟨Finset.mem_insert_of_mem hpW, z, by simp [hzx, hz], p', ?_, hPz⟩
      rw [Finset.mem_insert, not_or]
      refine ⟨?_, hp'⟩
      rintro rfl
      exact key x h1 h4 z hzx (by simp [hPz])

private theorem Stage.Valid.binary {τ : Stage V} (hτ : τ.Valid r) (hu : ¬ τ.Unary r) :
    τ.cur ≠ r ∧ (τ.P τ.cur).card = 1 := by
  rw [Stage.Unary, not_or] at hu
  exact ⟨hu.1, (hτ.card _ (Finset.mem_insert_self _ _) hu.1).resolve_right hu.2⟩

/-- After a move from a vertex with two children, its other child is not found yet. -/
private theorem Stage.exists_other {τ : Stage V} (hτ : τ.Valid r) (hN : IsNet r P m)
    (hu : ¬ τ.Unary r) (h1 : ∀ v ∈ τ.found, P v = τ.P v) (hm : m τ.cur ≠ τ.cur) :
    ∃ w, w ∉ insert (m τ.cur) τ.found ∧ τ.cur ∈ P w ∧ ∀ z, z ≠ m τ.cur → τ.cur ∈ P z → z = w := by
  have hself : τ.cur ∈ τ.found := Finset.mem_insert_self _ _
  obtain ⟨hr, hc⟩ := hτ.binary hu
  obtain ⟨w, hw, hch⟩ := hN.exists_other hr (by rw [h1 _ hself]; exact hc) hm
  have hcw : τ.cur ∈ P w := mem_children.1 (by simp [hch])
  refine ⟨w, ?_, hcw, fun z hz hzc => ?_⟩
  · rw [Finset.mem_insert, not_or]
    refine ⟨hw, fun hwf => ?_⟩
    rw [h1 _ hwf] at hcw
    exact hτ.cur_notMem (hτ.subset _ hcw)
  · have := mem_children.2 hzc
    rw [hch, Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hz

/-- A move that finds the second child of `cur` as a vertex with one parent. -/
private theorem Stage.agrees_of_branch {τ : Stage V} (hτ : τ.Valid r) (hN : IsNet r P m)
    (hu : ¬ τ.Unary r) {x : V} (hx : x ∉ τ.found)
    (h : (τ.move x τ.o (τ.q ++ [{τ.cur}])).Agrees P m) : τ.Agrees P m := by
  have hself : τ.cur ∈ τ.found := Finset.mem_insert_self _ _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (Stage.agrees_move_iff hτ hx).1 h
  have hm : m τ.cur ≠ τ.cur := by rw [h4]; rintro rfl; exact hx hself
  obtain ⟨w, hw, hcw, key⟩ := Stage.exists_other hτ hN hu h1 hm
  rw [h4] at hw key
  have hPw : P w = {τ.cur} := by
    obtain ⟨z, hz, hPz, -⟩ := (h5 {τ.cur}).1 (by simp)
    have : z = w := key z (fun h => hz (h ▸ Finset.mem_insert_self _ _)) (by simp [hPz])
    rw [← this, hPz]
  refine ⟨h1, h2, fun S => ⟨fun hS => ?_, ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨z, hz, rfl, hSW⟩ := (h5 S).1 (by simp [hS])
    exact ⟨z, fun hz' => hz (Finset.mem_insert_of_mem hz'), rfl, Stage.pending_subset hτ hS⟩
  · rintro ⟨z, hz, rfl, hSW⟩
    have hzx : z ≠ x := by
      rintro rfl
      exact hτ.cur_notMem (hSW (h3 ▸ Finset.mem_singleton_self _))
    have := (h5 (P z)).2 ⟨z, by simp [hzx, hz], rfl, hSW.trans (Finset.subset_insert _ _)⟩
    rw [List.mem_append, List.mem_singleton] at this
    refine this.resolve_right fun hPz => ?_
    exact hτ.cur_notMem (hSW (hPz ▸ Finset.mem_singleton_self _))
  · obtain ⟨hpW, z, hz, p', hp', hPz⟩ := (h6 p).1 hp
    exact ⟨(hτ.pending p (Or.inl hp)).1, z, fun hz' => hz (Finset.mem_insert_of_mem hz'), p',
      fun hp'' => hp' (Finset.mem_insert_of_mem hp''), hPz⟩
  · rintro ⟨hpW, z, hz, p', hp', hPz⟩
    have hpc : p ≠ τ.cur := by rintro rfl; exact hτ.cur_notMem hpW
    have hzx : z ≠ x := by
      rintro rfl
      have : p ∈ P z := by simp [hPz]
      rw [h3, Finset.mem_singleton] at this
      exact hpc this
    refine (h6 p).2 ⟨Finset.mem_insert_of_mem hpW, z, by simp [hzx, hz], p', ?_, hPz⟩
    rw [Finset.mem_insert, not_or]
    refine ⟨?_, hp'⟩
    rintro rfl
    have hzw := key z hzx (by simp [hPz])
    have : p ∈ P z := by simp [hPz]
    rw [hzw, hPw, Finset.mem_singleton] at this
    exact hpc this

/-- A move that finds the second parent of a reticulation. -/
private theorem Stage.agrees_of_close {τ : Stage V} (hτ : τ.Valid r) (hN : IsNet r P m)
    (hu : ¬ τ.Unary r) {x p₀ : V} (hx : x ∉ τ.found) (hp₀ : p₀ ∈ τ.o)
    (h : (τ.move x (τ.o.erase p₀) (τ.q ++ [{p₀, τ.cur}])).Agrees P m) : τ.Agrees P m := by
  have hself : τ.cur ∈ τ.found := Finset.mem_insert_self _ _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (Stage.agrees_move_iff hτ hx).1 h
  have hm : m τ.cur ≠ τ.cur := by rw [h4]; rintro rfl; exact hx hself
  obtain ⟨w, hw, hcw, key⟩ := Stage.exists_other hτ hN hu h1 hm
  rw [h4] at hw key
  have hPw : P w = {p₀, τ.cur} := by
    obtain ⟨z, hz, hPz, -⟩ := (h5 {p₀, τ.cur}).1 (by simp)
    have : z = w := key z (fun h => hz (h ▸ Finset.mem_insert_self _ _)) (by simp [hPz])
    rw [← this, hPz]
  have hp₀W := (hτ.pending p₀ (Or.inl hp₀)).1
  refine ⟨h1, h2, fun S => ⟨fun hS => ?_, ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨z, hz, rfl, hSW⟩ := (h5 S).1 (by simp [hS])
    exact ⟨z, fun hz' => hz (Finset.mem_insert_of_mem hz'), rfl, Stage.pending_subset hτ hS⟩
  · rintro ⟨z, hz, rfl, hSW⟩
    have hzx : z ≠ x := by
      rintro rfl
      exact hτ.cur_notMem (hSW (h3 ▸ Finset.mem_singleton_self _))
    have := (h5 (P z)).2 ⟨z, by simp [hzx, hz], rfl, hSW.trans (Finset.subset_insert _ _)⟩
    rw [List.mem_append, List.mem_singleton] at this
    refine this.resolve_right fun hPz => ?_
    exact hτ.cur_notMem (hSW (by simp [hPz]))
  · refine ⟨(hτ.pending p (Or.inl hp)).1, ?_⟩
    by_cases hpp : p = p₀
    · subst hpp
      exact ⟨w, fun hw' => hw (Finset.mem_insert_of_mem hw'), τ.cur, hτ.cur_notMem, hPw⟩
    · obtain ⟨hpW, z, hz, p', hp', hPz⟩ := (h6 p).1 (Finset.mem_erase.2 ⟨hpp, hp⟩)
      exact ⟨z, fun hz' => hz (Finset.mem_insert_of_mem hz'), p',
        fun hp'' => hp' (Finset.mem_insert_of_mem hp''), hPz⟩
  · rintro ⟨hpW, z, hz, p', hp', hPz⟩
    have hpc : p ≠ τ.cur := by rintro rfl; exact hτ.cur_notMem hpW
    have hpz : p ∈ P z := by simp [hPz]
    have hzx : z ≠ x := by
      rintro rfl
      rw [h3, Finset.mem_singleton] at hpz
      exact hpc hpz
    by_cases hpc' : p' = τ.cur
    · subst hpc'
      have hzw := key z hzx (by simp [hPz])
      rw [hzw, hPw, Finset.mem_insert, Finset.mem_singleton] at hpz
      rwa [hpz.resolve_right hpc]
    · exact Finset.mem_of_mem_erase ((h6 p).2 ⟨Finset.mem_insert_of_mem hpW, z, by simp [hzx, hz],
        p', by simp [hpc', hp'], hPz⟩)

/-- A move that finds the first parent of a reticulation. -/
private theorem Stage.agrees_of_open {τ : Stage V} (hτ : τ.Valid r) (hN : IsNet r P m)
    (hu : ¬ τ.Unary r) {x : V} (hx : x ∉ τ.found)
    (h : (τ.move x (insert τ.cur τ.o) τ.q).Agrees P m) : τ.Agrees P m := by
  have hself : τ.cur ∈ τ.found := Finset.mem_insert_self _ _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (Stage.agrees_move_iff hτ hx).1 h
  have hm : m τ.cur ≠ τ.cur := by rw [h4]; rintro rfl; exact hx hself
  obtain ⟨w, hw, hcw, key⟩ := Stage.exists_other hτ hN hu h1 hm
  rw [h4] at hw key
  obtain ⟨p₁, hp₁, hPw⟩ : ∃ p₁ ∉ insert τ.cur τ.W, P w = {τ.cur, p₁} := by
    obtain ⟨-, z, hz, p₁, hp₁, hPz⟩ := (h6 τ.cur).1 (Finset.mem_insert_self _ _)
    have : z = w := key z (fun h => hz (h ▸ Finset.mem_insert_self _ _)) (by simp [hPz])
    exact ⟨p₁, hp₁, this ▸ hPz⟩
  refine ⟨h1, h2, fun S => ⟨fun hS => ?_, ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨z, hz, rfl, hSW⟩ := (h5 S).1 hS
    exact ⟨z, fun hz' => hz (Finset.mem_insert_of_mem hz'), rfl, Stage.pending_subset hτ hS⟩
  · rintro ⟨z, hz, rfl, hSW⟩
    have hzx : z ≠ x := by
      rintro rfl
      exact hτ.cur_notMem (hSW (h3 ▸ Finset.mem_singleton_self _))
    exact (h5 (P z)).2 ⟨z, by simp [hzx, hz], rfl, hSW.trans (Finset.subset_insert _ _)⟩
  · obtain ⟨hpW, z, hz, p', hp', hPz⟩ := (h6 p).1 (Finset.mem_insert_of_mem hp)
    exact ⟨(hτ.pending p (Or.inl hp)).1, z, fun hz' => hz (Finset.mem_insert_of_mem hz'), p',
      fun hp'' => hp' (Finset.mem_insert_of_mem hp''), hPz⟩
  · rintro ⟨hpW, z, hz, p', hp', hPz⟩
    have hpc : p ≠ τ.cur := by rintro rfl; exact hτ.cur_notMem hpW
    have hpz : p ∈ P z := by simp [hPz]
    have hzx : z ≠ x := by
      rintro rfl
      rw [h3, Finset.mem_singleton] at hpz
      exact hpc hpz
    have hpc' : p' ≠ τ.cur := by
      rintro rfl
      have hzw := key z hzx (by simp [hPz])
      rw [hzw, hPw, Finset.mem_insert, Finset.mem_singleton] at hpz
      exact hp₁ (Finset.mem_insert_of_mem (hpz.resolve_left hpc ▸ hpW))
    exact (Finset.mem_insert.1 ((h6 p).2 ⟨Finset.mem_insert_of_mem hpW, z, by simp [hzx, hz],
      p', by simp [hpc', hp'], hPz⟩)).resolve_left hpc

/-- A vertex that is its own main child is a leaf. -/
private theorem IsNet.children_eq_empty (hN : IsNet r P m) {v : V} (hm : m v = v) :
    children P v = ∅ := by
  have h1 : ¬ (v = r ∨ (P v).card = 2) := fun h => hN.ne_of_unary h hm
  push Not at h1
  rcases hN.tree v h1.1 ((hN.card v h1.1).resolve_right h1.2) with h | ⟨w, -, h⟩
  · exact h.2
  · have : v ∈ children P v := by simp [h, hm]
    exact absurd (mem_children.1 this) (hN.notMem_self v)

private theorem Stage.agrees_of_resume {τ : Stage V} (hτ : τ.Valid r) (hN : IsNet r P m)
    {z₀ : V} (hz₀ : z₀ ∉ τ.found) {S₀ : Finset V} {q : List (Finset V)}
    (hq : τ.q = S₀ :: q) (h : (τ.resume z₀ S₀ q).Agrees P m) : τ.Agrees P m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (Stage.agrees_resume_iff hτ hz₀).1 h
  have key : ∀ z, τ.cur ∉ P z := fun z hz => by
    have := mem_children.2 hz
    simp [hN.children_eq_empty h4] at this
  have hS₀ : S₀ ⊆ τ.W := Stage.pending_subset hτ (by simp [hq])
  refine ⟨h1, h2, fun S => ⟨fun hS => ?_, ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · rw [hq, List.mem_cons] at hS
    rcases hS with rfl | hS
    · exact ⟨z₀, hz₀, h3, hS₀⟩
    · obtain ⟨z, hz, rfl, hSW⟩ := (h5 S).1 hS
      exact ⟨z, fun hz' => hz (Finset.mem_insert_of_mem hz'), rfl, subset_of_insert hSW (key z)⟩
  · rintro ⟨z, hz, rfl, hSW⟩
    rw [hq, List.mem_cons]
    by_cases hzz : z = z₀
    · subst hzz
      exact Or.inl h3
    · exact Or.inr ((h5 (P z)).2 ⟨z, by simp [hzz, hz], rfl,
        hSW.trans (Finset.subset_insert _ _)⟩)
  · obtain ⟨hpW, z, hz, p', hp', hPz⟩ := (h6 p).1 hp
    exact ⟨(hτ.pending p (Or.inl hp)).1, z, fun hz' => hz (Finset.mem_insert_of_mem hz'), p',
      fun hp'' => hp' (Finset.mem_insert_of_mem hp''), hPz⟩
  · rintro ⟨hpW, z, hz, p', hp', hPz⟩
    have hzz : z ≠ z₀ := by
      rintro rfl
      exact hp' (hS₀ (h3 ▸ by simp [hPz]))
    have hpc' : p' ≠ τ.cur := by
      rintro rfl
      exact key z (by simp [hPz])
    exact (h6 p).2 ⟨Finset.mem_insert_of_mem hpW, z, by simp [hzz, hz], p', by simp [hpc', hp'],
      hPz⟩

/-- A vertex whose second child is not found yet has only one child still to find. -/
private theorem Stage.Agrees.unique {τ : Stage V} (hτ : τ.Valid r) (hN : IsNet r P m)
    (h : τ.Agrees P m) {u z z' : V} (hu : τ.Pending u) (hz : z ∉ τ.found) (hz' : z' ∉ τ.found)
    (huz : u ∈ P z) (huz' : u ∈ P z') : z = z' := by
  obtain ⟨huW, hur, hc, hch⟩ := hτ.pending u hu
  have huf : u ∈ τ.found := Finset.mem_insert_of_mem huW
  have hum : u ∈ τ.P (τ.m u) := mem_children.1 (by simp [hch])
  have hmf : τ.m u ∈ τ.found := by
    by_contra hmf
    simp [hτ.empty _ hmf] at hum
  have hm : m u ≠ u := by
    rw [h.m_eq u huW]
    intro hmu
    rw [hmu, ← h.P_eq u huf] at hum
    exact hN.notMem_self u hum
  obtain ⟨w, -, hw⟩ := hN.exists_other hur (by rw [h.P_eq u huf]; exact hc) hm
  have key : ∀ y, y ∉ τ.found → u ∈ P y → y = w := by
    intro y hy huy
    have := mem_children.2 huy
    rw [hw, Finset.mem_insert, Finset.mem_singleton] at this
    refine this.resolve_left ?_
    rintro rfl
    exact hy (h.m_eq u huW ▸ hmf)
  rw [key z hz huz, key z' hz' huz']

/-- A leaf is followed by the first vertex in the queue. -/
private theorem Stage.Agrees.exists_resume {τ : Stage V} (hτ : τ.Valid r) (hN : IsNet r P m)
    (hfound : τ.found ≠ Finset.univ) (h : τ.Agrees P m) (hm : m τ.cur = τ.cur) :
    ∃ z ∉ τ.found, ∃ S q, τ.q = S :: q ∧ (τ.resume z S q).Agrees P m := by
  have hleaf : ∀ z, τ.cur ∉ P z := fun z hz => by
    have := mem_children.2 hz
    simp [hN.children_eq_empty hm] at this
  obtain ⟨S, q, hq⟩ : ∃ S q, τ.q = S :: q := by
    obtain ⟨rk, hrk⟩ := hN.acyclic
    obtain ⟨y, hy⟩ : (τ.foundᶜ).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
      exact hfound
    obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image τ.foundᶜ rk ⟨y, hy⟩
    rw [Finset.mem_compl] at hz
    have : P z ∈ τ.q := (h.mem_q _).2 ⟨z, hz, rfl, fun u hu => by
      have huf : u ∈ τ.found := by
        by_contra huf
        exact absurd (hmin u (Finset.mem_compl.2 huf)) (Nat.not_le.2 (hrk z u hu))
      refine (Finset.mem_insert.1 huf).resolve_left ?_
      rintro rfl
      exact hleaf z hu⟩
    rcases hq : τ.q with _ | ⟨S, q⟩
    · simp [hq] at this
    · exact ⟨S, q, rfl⟩
  have hSq : S ∈ τ.q := by simp [hq]
  obtain ⟨z, hz, hPz, hSW⟩ := (h.mem_q S).1 hSq
  obtain ⟨u, hu⟩ : S.Nonempty := by
    rw [← Finset.card_pos]
    rcases hτ.card_q S hSq with h | h <;> omega
  have hpend : τ.Pending u := Or.inr ⟨S, hSq, hu⟩
  have huniq : ∀ z', z' ∉ τ.found → P z' = S → z' = z := fun z' hz' hPz' =>
    h.unique hτ hN hpend hz' hz (hPz' ▸ hu) (hPz ▸ hu)
  refine ⟨z, hz, S, q, hq, (Stage.agrees_resume_iff hτ hz).2
    ⟨h.P_eq, h.m_eq, hPz, hm, fun S' => ⟨fun hS' => ?_, ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩⟩
  · obtain ⟨z', hz', rfl, hSW'⟩ := (h.mem_q S').1 (by simp [hq, hS'])
    refine ⟨z', ?_, rfl, hSW'.trans (Finset.subset_insert _ _)⟩
    rw [Finset.mem_insert, not_or]
    refine ⟨?_, hz'⟩
    rintro rfl
    have hd := hτ.disj_q
    rw [hq, List.pairwise_cons] at hd
    exact Finset.disjoint_left.1 (hd.1 _ hS') hu (hPz ▸ hu)
  · rintro ⟨z', hz', rfl, hSW'⟩
    rw [Finset.mem_insert, not_or] at hz'
    have := (h.mem_q (P z')).2 ⟨z', hz'.2, rfl, subset_of_insert hSW' (hleaf z')⟩
    rw [hq, List.mem_cons] at this
    exact this.resolve_left fun h' => hz'.1 (huniq z' hz'.2 h')
  · obtain ⟨hpW, z', hz', p', hp', hPz'⟩ := (h.mem_o p).1 hp
    refine ⟨Finset.mem_insert_of_mem hpW, z', ?_, p', ?_, hPz'⟩
    · rw [Finset.mem_insert, not_or]
      refine ⟨?_, hz'⟩
      rintro rfl
      exact hp' (hSW (hPz ▸ by simp [hPz']))
    · rw [Finset.mem_insert, not_or]
      refine ⟨?_, hp'⟩
      rintro rfl
      exact hleaf z' (by simp [hPz'])
  · rintro ⟨hpW, z', hz', p', hp', hPz'⟩
    rw [Finset.mem_insert, not_or] at hz' hp'
    refine (h.mem_o p).2 ⟨(Finset.mem_insert.1 hpW).resolve_left ?_, z', hz'.2, p', hp'.2, hPz'⟩
    rintro rfl
    exact hleaf z' (by simp [hPz'])

private theorem Stage.Agrees.exists_step {τ : Stage V} (hτ : τ.Valid r) (hN : IsNet r P m)
    (hu : ¬ τ.Unary r) (hfound : τ.found ≠ Finset.univ) (h : τ.Agrees P m) :
    (∃ x ∉ τ.found, (τ.move x τ.o (τ.q ++ [{τ.cur}])).Agrees P m) ∨
      (∃ x ∉ τ.found, ∃ p ∈ τ.o, (τ.move x (τ.o.erase p) (τ.q ++ [{p, τ.cur}])).Agrees P m) ∨
      (∃ x ∉ τ.found, (τ.move x (insert τ.cur τ.o) τ.q).Agrees P m) ∨
      ∃ z ∉ τ.found, ∃ S q, τ.q = S :: q ∧ (τ.resume z S q).Agrees P m := by
  by_cases hm : m τ.cur = τ.cur
  · exact Or.inr (Or.inr (Or.inr (h.exists_resume hτ hN hfound hm)))
  have hx := h.main_notMem hτ hN hm
  have hPx := hN.eq_singleton hm
  obtain ⟨w, hw, hcw, key⟩ := Stage.exists_other hτ hN hu h.P_eq hm
  have hwf : w ∉ τ.found := fun h' => hw (Finset.mem_insert_of_mem h')
  have hwr : w ≠ r := by rintro rfl; exact hwf hτ.root_mem
  -- a vertex with an explored parent is not the main child of `cur`
  have hne : ∀ z p, p ∈ τ.W → p ∈ P z → z ≠ m τ.cur := by
    rintro z p hp hpz rfl
    rw [hPx, Finset.mem_singleton] at hpz
    exact hτ.cur_notMem (hpz ▸ hp)
  have hneS : ∀ S ∈ τ.q, ∀ z, P z = S → z ≠ m τ.cur := by
    rintro S hS z rfl rfl
    refine hτ.cur_notMem (Stage.pending_subset hτ hS ?_)
    simp [hPx]
  rcases hN.card w hwr with hc | hc
  · -- the other child has one parent
    left
    have hPw : P w = {τ.cur} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
      rw [ha, Finset.mem_singleton] at hcw
      rw [ha, hcw]
    refine ⟨m τ.cur, hx, (Stage.agrees_move_iff hτ hx).2
      ⟨h.P_eq, h.m_eq, hPx, rfl, fun S => ⟨fun hS => ?_, ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩⟩
    · rw [List.mem_append, List.mem_singleton] at hS
      rcases hS with hS | rfl
      · obtain ⟨z, hz, hPz, hSW⟩ := (h.mem_q S).1 hS
        exact ⟨z, by simp [hneS S hS z hPz, hz], hPz, hSW.trans (Finset.subset_insert _ _)⟩
      · exact ⟨w, hw, hPw, by simp⟩
    · rintro ⟨z, hz, rfl, hSW⟩
      rw [Finset.mem_insert, not_or] at hz
      rw [List.mem_append, List.mem_singleton]
      by_cases hcz : τ.cur ∈ P z
      · exact Or.inr (by rw [key z hz.1 hcz, hPw])
      · exact Or.inl ((h.mem_q _).2 ⟨z, hz.2, rfl, subset_of_insert hSW hcz⟩)
    · obtain ⟨hpW, z, hz, p', hp', hPz⟩ := (h.mem_o p).1 hp
      have hzx := hne z p hpW (by simp [hPz])
      refine ⟨Finset.mem_insert_of_mem hpW, z, by simp [hzx, hz], p', ?_, hPz⟩
      rw [Finset.mem_insert, not_or]
      refine ⟨?_, hp'⟩
      rintro rfl
      have hpz : p ∈ P z := by simp [hPz]
      rw [key z hzx (by simp [hPz]), hPw, Finset.mem_singleton] at hpz
      exact hτ.cur_notMem (hpz ▸ hpW)
    · rintro ⟨hpW, z, hz, p', hp', hPz⟩
      rw [Finset.mem_insert, not_or] at hz hp'
      refine (h.mem_o p).2 ⟨(Finset.mem_insert.1 hpW).resolve_left ?_, z, hz.2, p', hp'.2, hPz⟩
      rintro rfl
      have hpz : p' ∈ P z := by simp [hPz]
      rw [key z hz.1 (by simp [hPz]), hPw, Finset.mem_singleton] at hpz
      exact hp'.1 hpz
  · -- the other child is a reticulation, with other parent `p₀`
    right
    obtain ⟨p₀, hp₀, hPw⟩ : ∃ p₀, p₀ ≠ τ.cur ∧ P w = {p₀, τ.cur} := by
      obtain ⟨a, b, hab, hPw⟩ := Finset.card_eq_two.1 hc
      rw [hPw, Finset.mem_insert, Finset.mem_singleton] at hcw
      rcases hcw with rfl | rfl
      · exact ⟨b, hab.symm, by rw [hPw, Finset.pair_comm]⟩
      · exact ⟨a, hab, hPw⟩
    by_cases hp₀W : p₀ ∈ τ.W
    · -- the other parent is explored
      left
      have hp₀o : p₀ ∈ τ.o := (h.mem_o p₀).2 ⟨hp₀W, w, hwf, τ.cur, hτ.cur_notMem, hPw⟩
      refine ⟨m τ.cur, hx, p₀, hp₀o, (Stage.agrees_move_iff hτ hx).2
        ⟨h.P_eq, h.m_eq, hPx, rfl, fun S => ⟨fun hS => ?_, ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩⟩
      · rw [List.mem_append, List.mem_singleton] at hS
        rcases hS with hS | rfl
        · obtain ⟨z, hz, hPz, hSW⟩ := (h.mem_q S).1 hS
          exact ⟨z, by simp [hneS S hS z hPz, hz], hPz, hSW.trans (Finset.subset_insert _ _)⟩
        · refine ⟨w, hw, hPw, ?_⟩
          intro v hv
          rw [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_insert_of_mem hp₀W
          · exact Finset.mem_insert_self _ _
      · rintro ⟨z, hz, rfl, hSW⟩
        rw [Finset.mem_insert, not_or] at hz
        rw [List.mem_append, List.mem_singleton]
        by_cases hcz : τ.cur ∈ P z
        · exact Or.inr (by rw [key z hz.1 hcz, hPw])
        · exact Or.inl ((h.mem_q _).2 ⟨z, hz.2, rfl, subset_of_insert hSW hcz⟩)
      · rw [Finset.mem_erase] at hp
        obtain ⟨hpW, z, hz, p', hp', hPz⟩ := (h.mem_o p).1 hp.2
        have hpz : p ∈ P z := by simp [hPz]
        have hzx := hne z p hpW hpz
        refine ⟨Finset.mem_insert_of_mem hpW, z, by simp [hzx, hz], p', ?_, hPz⟩
        rw [Finset.mem_insert, not_or]
        refine ⟨?_, hp'⟩
        rintro rfl
        rw [key z hzx (by simp [hPz]), hPw, Finset.mem_insert, Finset.mem_singleton] at hpz
        rcases hpz with rfl | rfl
        · exact hp.1 rfl
        · exact hτ.cur_notMem hpW
      · rintro ⟨hpW, z, hz, p', hp', hPz⟩
        rw [Finset.mem_insert, not_or] at hz hp'
        have hpc : p ≠ τ.cur := by
          rintro rfl
          have hpz : p' ∈ P z := by simp [hPz]
          rw [key z hz.1 (by simp [hPz]), hPw, Finset.mem_insert, Finset.mem_singleton] at hpz
          rcases hpz with rfl | rfl
          · exact hp'.2 hp₀W
          · exact hp'.1 rfl
        have hpW := (Finset.mem_insert.1 hpW).resolve_left hpc
        refine Finset.mem_erase.2 ⟨?_, (h.mem_o p).2 ⟨hpW, z, hz.2, p', hp'.2, hPz⟩⟩
        rintro rfl
        have hzw : z = w := h.unique hτ hN (Or.inl hp₀o) hz.2 hwf (by simp [hPz]) (by simp [hPw])
        have : τ.cur ∈ P z := by simp [hzw, hPw]
        rw [hPz, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact hpc h'.symm
        · exact hp'.1 h'.symm
    · -- the other parent is not explored
      right
      left
      refine ⟨m τ.cur, hx, (Stage.agrees_move_iff hτ hx).2
        ⟨h.P_eq, h.m_eq, hPx, rfl, fun S => ⟨fun hS => ?_, ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩⟩
      · obtain ⟨z, hz, hPz, hSW⟩ := (h.mem_q S).1 hS
        exact ⟨z, by simp [hneS S hS z hPz, hz], hPz, hSW.trans (Finset.subset_insert _ _)⟩
      · rintro ⟨z, hz, rfl, hSW⟩
        rw [Finset.mem_insert, not_or] at hz
        refine (h.mem_q _).2 ⟨z, hz.2, rfl, subset_of_insert hSW fun hcz => ?_⟩
        have : p₀ ∈ insert τ.cur τ.W := hSW (by simp [key z hz.1 hcz, hPw])
        exact hp₀W ((Finset.mem_insert.1 this).resolve_left hp₀)
      · rcases Finset.mem_insert.1 hp with rfl | hp
        · exact ⟨Finset.mem_insert_self _ _, w, hw, p₀, by simp [hp₀, hp₀W],
            by rw [hPw, Finset.pair_comm]⟩
        · obtain ⟨hpW, z, hz, p', hp', hPz⟩ := (h.mem_o p).1 hp
          have hpz : p ∈ P z := by simp [hPz]
          have hzx := hne z p hpW hpz
          refine ⟨Finset.mem_insert_of_mem hpW, z, by simp [hzx, hz], p', ?_, hPz⟩
          rw [Finset.mem_insert, not_or]
          refine ⟨?_, hp'⟩
          rintro rfl
          rw [key z hzx (by simp [hPz]), hPw, Finset.mem_insert, Finset.mem_singleton] at hpz
          rcases hpz with rfl | rfl
          · exact hp₀W hpW
          · exact hτ.cur_notMem hpW
      · rintro ⟨hpW, z, hz, p', hp', hPz⟩
        rw [Finset.mem_insert, not_or] at hz hp'
        rcases Finset.mem_insert.1 hpW with rfl | hpW
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ((h.mem_o p).2 ⟨hpW, z, hz.2, p', hp'.2, hPz⟩)

end Agrees

/-! #### Validity of the stages -/

section Valid

variable {r : V}

private theorem Stage.Valid.children_cur {τ : Stage V} (hτ : τ.Valid r) :
    children τ.P τ.cur = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact fun v hv => hτ.cur_notMem (hτ.subset v (mem_children.1 hv))

private theorem Stage.Valid.move {τ : Stage V} (hτ : τ.Valid r) {x : V} (hx : x ∉ τ.found)
    {o : Finset V} {q : List (Finset V)}
    (hp : ∀ v, (τ.move x o q).Pending v ↔ τ.Pending v ∨ (v = τ.cur ∧ ¬ τ.Unary r))
    (hc : ∀ S ∈ q, S.card = 1 ∨ S.card = 2) (ho : ∀ S ∈ q, Disjoint S o)
    (hq : q.Pairwise Disjoint) : (τ.move x o q).Valid r := by
  have hself : τ.cur ∈ τ.found := Finset.mem_insert_self _ _
  have hPx : τ.P x = ∅ := hτ.empty x hx
  have hxr : r ≠ x := by rintro rfl; exact hx hτ.root_mem
  have hxc : τ.cur ≠ x := by rintro rfl; exact hx hself
  have hWx : ∀ v ∈ τ.W, v ≠ x := by
    rintro v hv rfl
    exact hx (Finset.mem_insert_of_mem hv)
  have hWc : ∀ v ∈ τ.W, v ≠ τ.cur := by
    rintro v hv rfl
    exact hτ.cur_notMem hv
  have hch : ∀ v, children (τ.move x o q).P v =
      if v = τ.cur then {x} else children τ.P v := by
    intro v
    rw [Stage.move, children_update hPx]
    simp only [Finset.mem_singleton]
    split_ifs with h
    · rw [h, hτ.children_cur]
      rfl
    · rfl
  have hPne : ∀ v, v ≠ x → (τ.move x o q).P v = τ.P v := fun v hv =>
    Function.update_of_ne hv _ _
  have hPeq : (τ.move x o q).P x = {τ.cur} := Function.update_self _ _ _
  have hmne : ∀ v, v ≠ τ.cur → (τ.move x o q).m v = τ.m v := fun v hv =>
    Function.update_of_ne hv _ _
  have hmeq : (τ.move x o q).m τ.cur = x := Function.update_self _ _ _
  refine
    { cur_notMem := hx
      root_mem := Finset.mem_insert_of_mem hτ.root_mem
      acyclic := acyclic_update hτ.acyclic
        (fun v hv => hx (Finset.mem_insert_of_mem (hτ.subset v hv))) (by simpa using hxc.symm)
      root := by rw [hPne r hxr, hτ.root]
      empty := fun v hv => ?_
      subset := fun v => ?_
      card := fun v hv hvr => ?_
      single := fun v hv hv' => ?_
      tree := fun v hv hvr hv1 hvp => ?_
      main := fun v hv hvm => ?_
      pending := fun v hv => ?_
      card_q := hc
      disj_o := ho
      disj_q := hq }
  · rw [Stage.found_move, Finset.mem_insert, not_or] at hv
    rw [hPne v hv.1, hτ.empty v hv.2]
  · by_cases hvx : v = x
    · rw [hvx, hPeq]
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
    · rw [hPne v hvx]
      exact (hτ.subset v).trans (Finset.subset_insert _ _)
  · by_cases hvx : v = x
    · rw [hvx, hPeq]
      simp
    · rw [Stage.found_move] at hv
      rw [hPne v hvx]
      exact hτ.card v ((Finset.mem_insert.1 hv).resolve_left hvx) hvr
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [hch, ite_eq_left rfl, hmeq]
    · rw [hPne v (hWx v hv)] at hv'
      rw [hch, ite_eq_right (hWc v hv), hmne v (hWc v hv)]
      exact hτ.single v hv hv'
  · rw [hp, not_or] at hvp
    rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [hPne _ hxc] at hv1
      refine absurd ⟨rfl, fun hu => ?_⟩ hvp.2
      rcases hu with hu | hu
      · exact hvr hu
      · omega
    · rw [hPne v (hWx v hv)] at hv1
      rw [hch, ite_eq_right (hWc v hv), hmne v (hWc v hv)]
      exact hτ.tree v hv hvr hv1 hvp.1
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [hmeq, hPeq, Finset.card_singleton]
    · rw [hmne v (hWc v hv)] at hvm ⊢
      have := hτ.main v hv hvm
      rwa [hPne _ (by intro h; rw [h, hPx] at this; simp at this)]
  · rcases (hp v).1 hv with hv | ⟨rfl, hu⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hτ.pending v hv
      refine ⟨Finset.mem_insert_of_mem h1, h2, ?_, ?_⟩
      · rwa [hPne v (hWx v h1)]
      · rwa [hch, ite_eq_right (hWc v h1), hmne v (hWc v h1)]
    · obtain ⟨h1, h2⟩ := hτ.binary hu
      refine ⟨Finset.mem_insert_self _ _, h1, ?_, ?_⟩
      · rwa [hPne _ hxc]
      · rw [hch, ite_eq_left rfl, hmeq]

private theorem Stage.Valid.resume {τ : Stage V} (hτ : τ.Valid r) (hu : ¬ τ.Unary r) {z : V}
    (hz : z ∉ τ.found) {S : Finset V} {q : List (Finset V)} (hq : τ.q = S :: q) :
    (τ.resume z S q).Valid r := by
  have hself : τ.cur ∈ τ.found := Finset.mem_insert_self _ _
  have hPz : τ.P z = ∅ := hτ.empty z hz
  have hzr : r ≠ z := by rintro rfl; exact hz hτ.root_mem
  have hzc : τ.cur ≠ z := by rintro rfl; exact hz hself
  have hSq : S ∈ τ.q := by simp [hq]
  have hSW : S ⊆ τ.W := Stage.pending_subset hτ hSq
  have hWz : ∀ v ∈ τ.W, v ≠ z := by
    rintro v hv rfl
    exact hz (Finset.mem_insert_of_mem hv)
  have hWc : ∀ v ∈ τ.W, v ≠ τ.cur := by
    rintro v hv rfl
    exact hτ.cur_notMem hv
  have hcS : τ.cur ∉ S := fun h => hτ.cur_notMem (hSW h)
  have hdq := hτ.disj_q
  have hdo := hτ.disj_o
  have hcq := hτ.card_q
  rw [hq, List.pairwise_cons] at hdq
  simp only [hq, List.mem_cons, forall_eq_or_imp] at hdo hcq
  have hch : ∀ v, children (τ.resume z S q).P v =
      if v ∈ S then insert z (children τ.P v) else children τ.P v := children_update hPz S
  have hPne : ∀ v, v ≠ z → (τ.resume z S q).P v = τ.P v := fun v hv =>
    Function.update_of_ne hv _ _
  have hPeq : (τ.resume z S q).P z = S := Function.update_self _ _ _
  have hmne : ∀ v, v ≠ τ.cur → (τ.resume z S q).m v = τ.m v := fun v hv =>
    Function.update_of_ne hv _ _
  have hmeq : (τ.resume z S q).m τ.cur = τ.cur := Function.update_self _ _ _
  have hp : ∀ v, (τ.resume z S q).Pending v ↔ τ.Pending v ∧ v ∉ S := by
    intro v
    simp only [Stage.Pending, hq, Stage.resume, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | ⟨T, hT, hv⟩)
      · exact ⟨Or.inl h, fun h' => Finset.disjoint_left.1 hdo.1 h' h⟩
      · exact ⟨Or.inr (Or.inr ⟨T, hT, hv⟩), fun h' => Finset.disjoint_left.1 (hdq.1 T hT) h' hv⟩
    · rintro ⟨h | h | h, h'⟩
      · exact Or.inl h
      · exact absurd h h'
      · exact Or.inr h
  have hpS : ∀ v ∈ S, τ.Pending v := fun v hv => Or.inr ⟨S, hSq, hv⟩
  refine
    { cur_notMem := hz
      root_mem := Finset.mem_insert_of_mem hτ.root_mem
      acyclic := acyclic_update hτ.acyclic
        (fun v hv => hz (Finset.mem_insert_of_mem (hτ.subset v hv)))
        (fun h => hWz z (hSW h) rfl)
      root := by rw [hPne r hzr, hτ.root]
      empty := fun v hv => ?_
      subset := fun v => ?_
      card := fun v hv hvr => ?_
      single := fun v hv hv' => ?_
      tree := fun v hv hvr hv1 hvp => ?_
      main := fun v hv hvm => ?_
      pending := fun v hv => ?_
      card_q := hcq.2
      disj_o := hdo.2
      disj_q := hdq.2 }
  · rw [Stage.found_resume, Finset.mem_insert, not_or] at hv
    rw [hPne v hv.1, hτ.empty v hv.2]
  · by_cases hvz : v = z
    · rw [hvz, hPeq]
      exact hSW.trans (Finset.subset_insert _ _)
    · rw [hPne v hvz]
      exact (hτ.subset v).trans (Finset.subset_insert _ _)
  · by_cases hvz : v = z
    · rw [hvz, hPeq]
      exact hcq.1
    · rw [Stage.found_resume] at hv
      rw [hPne v hvz]
      exact hτ.card v ((Finset.mem_insert.1 hv).resolve_left hvz) hvr
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [hPne _ hzc] at hv'
      exact absurd hv' hu
    · rw [hPne v (hWz v hv)] at hv'
      have hvS : v ∉ S := fun h => by
        obtain ⟨-, h1, h2, -⟩ := hτ.pending v (hpS v h)
        rcases hv' with h3 | h3
        · exact h1 h3
        · omega
      rw [hch, ite_eq_right hvS, hmne v (hWc v hv)]
      exact hτ.single v hv hv'
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · left
      rw [hch, ite_eq_right hcS, hmeq, hτ.children_cur]
      exact ⟨rfl, rfl⟩
    · rw [hPne v (hWz v hv)] at hv1
      rw [hch, hmne v (hWc v hv)]
      by_cases hvS : v ∈ S
      · right
        obtain ⟨-, -, -, h4⟩ := hτ.pending v (hpS v hvS)
        refine ⟨z, ?_, by rw [ite_eq_left hvS, h4, Finset.pair_comm]⟩
        rintro rfl
        have : v ∈ τ.P (τ.m v) := mem_children.1 (by simp [h4])
        simp [hPz] at this
      · rw [ite_eq_right hvS]
        exact hτ.tree v hv hvr hv1 fun h => hvp ((hp v).2 ⟨h, hvS⟩)
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · exact absurd hmeq hvm
    · rw [hmne v (hWc v hv)] at hvm ⊢
      have := hτ.main v hv hvm
      rwa [hPne _ (by intro h; rw [h, hPz] at this; simp at this)]
  · obtain ⟨hv, hvS⟩ := (hp v).1 hv
    obtain ⟨h1, h2, h3, h4⟩ := hτ.pending v hv
    refine ⟨Finset.mem_insert_of_mem h1, h2, ?_, ?_⟩
    · rwa [hPne v (hWz v h1)]
    · rwa [hch, ite_eq_right hvS, hmne v (hWc v h1)]

end Valid

/-! #### Counting -/

/-- The number of known reticulations. -/
private def Stage.known (τ : Stage V) : ℕ :=
  τ.o.card + (τ.q.map fun S => decide (S.card = 2)).count true + reticulations τ.P

open Classical in
/-- The networks with `k` reticulations explored through a stage. -/
private noncomputable def Stage.nets (r : V) (k : ℕ) (τ : Stage V) :
    Finset ((V → Finset V) × (V → V)) :=
  {p | IsNet r p.1 p.2 ∧ reticulations p.1 = k ∧ τ.Agrees p.1 p.2}

private theorem Stage.mem_nets {r : V} {k : ℕ} {τ : Stage V}
    {p : (V → Finset V) × (V → V)} :
    p ∈ τ.nets r k ↔ IsNet r p.1 p.2 ∧ reticulations p.1 = k ∧ τ.Agrees p.1 p.2 := by
  simp [Stage.nets]

private theorem reticulations_update {P : V → Finset V} {x : V} (hx : P x = ∅) (S : Finset V) :
    reticulations (Function.update P x S) =
      reticulations P + if S.card = 2 then 1 else 0 := by
  have h2 : (Finset.univ.filter fun v => (Function.update P x S v).card = 2) =
      if S.card = 2 then insert x (Finset.univ.filter fun v => (P v).card = 2)
      else Finset.univ.filter fun v => (P v).card = 2 := by
    ext v
    by_cases hv : v = x
    · subst hv
      split_ifs with h <;> simp [h, hx]
    · split_ifs with h <;> simp [hv]
  rw [reticulations, reticulations, h2]
  split_ifs with h
  · exact Finset.card_insert_of_notMem (by simp [hx])
  · rfl

private theorem Stage.known_move {τ : Stage V} {r : V} (hτ : τ.Valid r) {x : V}
    (hx : x ∉ τ.found) (o : Finset V) (q : List (Finset V)) :
    (τ.move x o q).known =
      o.card + (q.map fun S => decide (S.card = 2)).count true + reticulations τ.P := by
  rw [Stage.known, Stage.move, reticulations_update (hτ.empty x hx)]
  simp

private theorem Stage.known_resume {τ : Stage V} {r : V} (hτ : τ.Valid r) {z : V}
    (hz : z ∉ τ.found) {S : Finset V} {q : List (Finset V)} (hq : τ.q = S :: q) :
    (τ.resume z S q).known = τ.known := by
  rw [Stage.known, Stage.known, Stage.resume, reticulations_update (hτ.empty z hz), hq,
    List.map_cons, List.count_cons]
  by_cases hS : S.card = 2
  · simp [hS]
    ring
  · simp [hS]

private theorem Stage.not_unary_move {τ : Stage V} {r : V} (hτ : τ.Valid r) {x : V}
    (hx : x ∉ τ.found) (o : Finset V) (q : List (Finset V)) : ¬ (τ.move x o q).Unary r := by
  rintro (h | h)
  · exact hx (by rw [show x = r from h]; exact hτ.root_mem)
  · simp [Stage.move] at h

private theorem Stage.unary_resume {τ : Stage V} {r : V} (hτ : τ.Valid r) {z : V}
    (hz : z ∉ τ.found) (S : Finset V) (q : List (Finset V)) :
    (τ.resume z S q).Unary r ↔ S.card = 2 := by
  constructor
  · rintro (h | h)
    · exact absurd hτ.root_mem (by rw [← show z = r from h]; exact hz)
    · simpa [Stage.resume] using h
  · intro h
    right
    simpa [Stage.resume] using h

private theorem Stage.card_compl {τ : Stage V} {u : ℕ} (hu : (τ.foundᶜ).card = u + 1) {x : V}
    (hx : x ∉ τ.found) : ((insert x τ.found)ᶜ).card = u := by
  rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hx), hu]
  rfl

private theorem Stage.Valid.move_unary {τ : Stage V} {r : V} (hτ : τ.Valid r) (hu : τ.Unary r)
    {x : V} (hx : x ∉ τ.found) : (τ.move x τ.o τ.q).Valid r :=
  hτ.move hx (fun v => by simp [Stage.Pending, Stage.move, hu]) hτ.card_q hτ.disj_o hτ.disj_q

private theorem Stage.Valid.cur_notMem_o {τ : Stage V} {r : V} (hτ : τ.Valid r) : τ.cur ∉ τ.o :=
  fun h => hτ.cur_notMem (hτ.pending _ (Or.inl h)).1

private theorem Stage.Valid.cur_notMem_q {τ : Stage V} {r : V} (hτ : τ.Valid r) {S : Finset V}
    (hS : S ∈ τ.q) : τ.cur ∉ S := fun h => hτ.cur_notMem (Stage.pending_subset hτ hS h)

private theorem Stage.Valid.move_branch {τ : Stage V} {r : V} (hτ : τ.Valid r)
    (hu : ¬ τ.Unary r) {x : V} (hx : x ∉ τ.found) :
    (τ.move x τ.o (τ.q ++ [{τ.cur}])).Valid r := by
  refine hτ.move hx (fun v => ?_) (fun S hS => ?_) (fun S hS => ?_) ?_
  · simp only [Stage.Pending, Stage.move, List.mem_append, List.mem_singleton, or_and_right,
      exists_or, exists_eq_left, Finset.mem_singleton, hu, not_false_eq_true, and_true, or_assoc]
  · rw [List.mem_append, List.mem_singleton] at hS
    rcases hS with hS | rfl
    · exact hτ.card_q S hS
    · simp
  · rw [List.mem_append, List.mem_singleton] at hS
    rcases hS with hS | rfl
    · exact hτ.disj_o S hS
    · exact Finset.disjoint_singleton_left.2 hτ.cur_notMem_o
  · rw [List.pairwise_append]
    refine ⟨hτ.disj_q, List.pairwise_singleton _ _, fun S hS T hT => ?_⟩
    rw [List.mem_singleton] at hT
    rw [hT]
    exact Finset.disjoint_singleton_right.2 (hτ.cur_notMem_q hS)

private theorem Stage.Valid.move_close {τ : Stage V} {r : V} (hτ : τ.Valid r)
    (hu : ¬ τ.Unary r) {x p : V} (hx : x ∉ τ.found) (hp : p ∈ τ.o) :
    (τ.move x (τ.o.erase p) (τ.q ++ [{p, τ.cur}])).Valid r := by
  have hpc : p ≠ τ.cur := by rintro rfl; exact hτ.cur_notMem_o hp
  refine hτ.move hx (fun v => ?_) (fun S hS => ?_) (fun S hS => ?_) ?_
  · simp only [Stage.Pending, Stage.move, List.mem_append, List.mem_singleton, or_and_right,
      exists_or, exists_eq_left, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase, hu,
      not_false_eq_true, and_true]
    by_cases hv : v = p
    · subst hv
      simp [hp]
    · simp [hv, or_assoc]
  · rw [List.mem_append, List.mem_singleton] at hS
    rcases hS with hS | rfl
    · exact hτ.card_q S hS
    · exact Or.inr (Finset.card_pair hpc)
  · rw [List.mem_append, List.mem_singleton] at hS
    rcases hS with hS | rfl
    · exact (hτ.disj_o S hS).mono_right (Finset.erase_subset _ _)
    · rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
      exact ⟨Finset.notMem_erase _ _, fun h => hτ.cur_notMem_o (Finset.mem_of_mem_erase h)⟩
  · rw [List.pairwise_append]
    refine ⟨hτ.disj_q, List.pairwise_singleton _ _, fun S hS T hT => ?_⟩
    rw [List.mem_singleton] at hT
    rw [hT, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    exact ⟨fun h => Finset.disjoint_left.1 (hτ.disj_o S hS) h hp, hτ.cur_notMem_q hS⟩

private theorem Stage.Valid.move_open {τ : Stage V} {r : V} (hτ : τ.Valid r)
    (hu : ¬ τ.Unary r) {x : V} (hx : x ∉ τ.found) :
    (τ.move x (insert τ.cur τ.o) τ.q).Valid r := by
  refine hτ.move hx (fun v => ?_) hτ.card_q (fun S hS => ?_) hτ.disj_q
  · simp only [Stage.Pending, Stage.move, Finset.mem_insert, hu, not_false_eq_true, and_true]
    rw [or_comm (a := v = τ.cur), or_right_comm]
  · rw [Finset.disjoint_insert_right]
    exact ⟨hτ.cur_notMem_q hS, hτ.disj_o S hS⟩

open Classical in
/-- A stage at which every vertex is found is the exploration of one network, or of none. -/
private theorem Stage.card_nets_zero {r : V} {k : ℕ} {τ : Stage V} (hτ : τ.Valid r)
    (hfound : τ.found = Finset.univ) :
    (τ.nets r k).card = if ¬ τ.Unary r ∧ τ.o = ∅ ∧ τ.q = [] ∧ τ.known = k then 1 else 0 := by
  have hmem : ∀ v, v ∈ τ.found := fun v => hfound ▸ Finset.mem_univ v
  have hW : ∀ v, v ≠ τ.cur → v ∈ τ.W := fun v hv => (Finset.mem_insert.1 (hmem v)).resolve_left hv
  have key : ∀ p ∈ τ.nets r k, (¬ τ.Unary r ∧ τ.o = ∅ ∧ τ.q = [] ∧ τ.known = k) ∧
      p = (τ.P, Function.update τ.m τ.cur τ.cur) := by
    rintro ⟨P, m⟩ hp
    obtain ⟨hN, hk, h⟩ := Stage.mem_nets.1 hp
    have hP : P = τ.P := funext fun v => h.P_eq v (hmem v)
    have hm : m τ.cur = τ.cur := by
      by_contra hm
      exact h.main_notMem hτ hN hm (hmem _)
    have ho : τ.o = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨-, z, hz, -⟩ := (h.mem_o p).1 hp
      exact hz (hmem z)
    have hq : τ.q = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro S hS
      obtain ⟨z, hz, -⟩ := (h.mem_q S).1 hS
      exact hz (hmem z)
    refine ⟨⟨fun hu => hN.ne_of_unary (v := τ.cur) (by rw [hP]; exact hu) hm, ho, hq, ?_⟩, ?_⟩
    · simpa [Stage.known, ho, hq, ← hP] using hk
    · refine Prod.ext hP (funext fun v => ?_)
      by_cases hv : v = τ.cur
      · simp [hv, hm]
      · simpa [hv] using h.m_eq v (hW v hv)
  split_ifs with hc
  · obtain ⟨hu, ho, hq, hk⟩ := hc
    rw [Finset.card_eq_one]
    refine ⟨(τ.P, Function.update τ.m τ.cur τ.cur), Finset.eq_singleton_iff_unique_mem.2
      ⟨Stage.mem_nets.2 ⟨?_, ?_, ?_⟩, fun p hp => (key p hp).2⟩⟩
    · have hpend : ∀ v, ¬ τ.Pending v := by simp [Stage.Pending, ho, hq]
      have hmne : ∀ v, v ≠ τ.cur → Function.update τ.m τ.cur τ.cur v = τ.m v := fun v hv =>
        Function.update_of_ne hv _ _
      refine ⟨hτ.acyclic, hτ.root, fun v hv => hτ.card v (hmem v) hv, fun v hv => ?_,
        fun v hvr hv => ?_, fun v hv => ?_⟩ <;> dsimp only at hv ⊢
      · by_cases hvc : v = τ.cur
        · subst hvc
          exact absurd hv hu
        · rw [hmne v hvc]
          exact hτ.single v (hW v hvc) hv
      · by_cases hvc : v = τ.cur
        · subst hvc
          exact Or.inl ⟨Function.update_self _ _ _, hτ.children_cur⟩
        · rw [hmne v hvc]
          exact hτ.tree v (hW v hvc) hvr hv (hpend v)
      · by_cases hvc : v = τ.cur
        · subst hvc
          exact absurd (Function.update_self _ _ _) hv
        · rw [hmne v hvc] at hv ⊢
          exact hτ.main v (hW v hvc) hv
    · simpa [Stage.known, ho, hq] using hk
    · refine ⟨fun _ _ => rfl, fun v hv => Function.update_of_ne ?_ _ _, fun S => ?_, fun p => ?_⟩
      · rintro rfl
        exact hτ.cur_notMem hv
      · simp [hq, hmem]
      · simp [ho, hmem]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun p hp => hc (key p hp).1

private theorem Stage.eq_of_mem_nets_move {τ : Stage V} {r : V} {k : ℕ} (hτ : τ.Valid r) {x : V}
    (hx : x ∉ τ.found) {o : Finset V} {q : List (Finset V)} {p : (V → Finset V) × (V → V)}
    (hp : p ∈ (τ.move x o q).nets r k) : p.2 τ.cur = x :=
  ((Stage.agrees_move_iff hτ hx).1 (Stage.mem_nets.1 hp).2.2).2.2.2.1

private theorem Stage.card_nets_unary {τ : Stage V} {r : V} {k u c : ℕ} (hτ : τ.Valid r)
    (hu : τ.Unary r) (hc : (τ.foundᶜ).card = u + 1)
    (h : ∀ x ∉ τ.found, ((τ.move x τ.o τ.q).nets r k).card = c) :
    (τ.nets r k).card = (u + 1) * c := by
  classical
  have h1 : τ.nets r k = τ.foundᶜ.biUnion fun x => (τ.move x τ.o τ.q).nets r k := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_compl, Stage.mem_nets]
    constructor
    · rintro ⟨hN, hk, hp⟩
      obtain ⟨x, hx, hp⟩ := (Stage.agrees_unary hτ hN hu).1 hp
      exact ⟨x, hx, hN, hk, hp⟩
    · rintro ⟨x, hx, hN, hk, hp⟩
      exact ⟨hN, hk, (Stage.agrees_unary hτ hN hu).2 ⟨x, hx, hp⟩⟩
  rw [h1, Finset.card_biUnion, Finset.sum_const_nat fun x hx => h x (Finset.mem_compl.1 hx), hc]
  intro x hx y hy hxy
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp hp'
  exact hxy ((Stage.eq_of_mem_nets_move hτ (Finset.mem_compl.1 hx) hp).symm.trans
    (Stage.eq_of_mem_nets_move hτ (Finset.mem_compl.1 hy) hp'))

/-- The parent set of the second child of `cur` is determined by the network. -/
private theorem Stage.second_unique {τ : Stage V} {r : V} {k : ℕ} (hτ : τ.Valid r)
    (hu : ¬ τ.Unary r) {x : V} (hx : x ∉ τ.found) {o : Finset V} {q : List (Finset V)}
    {p : (V → Finset V) × (V → V)} (hp : p ∈ (τ.move x o q).nets r k) {w w' : V}
    (hw : w ≠ x) (hw' : w' ≠ x) (h : τ.cur ∈ p.1 w) (h' : τ.cur ∈ p.1 w') : p.1 w = p.1 w' := by
  obtain ⟨hN, -, ha⟩ := Stage.mem_nets.1 hp
  obtain ⟨h1, -, -, h4, -⟩ := (Stage.agrees_move_iff hτ hx).1 ha
  have hm : p.2 τ.cur ≠ τ.cur := by
    rw [h4]
    rintro rfl
    exact hx (Finset.mem_insert_self _ _)
  obtain ⟨w₀, -, -, key⟩ := Stage.exists_other hτ hN hu h1 hm
  rw [h4] at key
  rw [key w hw h, key w' hw' h']

private theorem Stage.second_of_mem_q {τ : Stage V} {r : V} {k : ℕ} (hτ : τ.Valid r)
    {x : V} (hx : x ∉ τ.found) {o : Finset V} {q : List (Finset V)}
    {p : (V → Finset V) × (V → V)} (hp : p ∈ (τ.move x o q).nets r k) {S : Finset V}
    (hS : S ∈ q) : ∃ w, w ≠ x ∧ p.1 w = S := by
  obtain ⟨-, -, -, -, h5, -⟩ := (Stage.agrees_move_iff hτ hx).1 (Stage.mem_nets.1 hp).2.2
  obtain ⟨w, hw, hPw, -⟩ := (h5 S).1 hS
  exact ⟨w, fun h => hw (h ▸ Finset.mem_insert_self _ _), hPw⟩

private theorem Stage.second_of_open {τ : Stage V} {r : V} {k : ℕ} (hτ : τ.Valid r)
    {x : V} (hx : x ∉ τ.found) {q : List (Finset V)}
    {p : (V → Finset V) × (V → V)} (hp : p ∈ (τ.move x (insert τ.cur τ.o) q).nets r k) :
    ∃ w, w ≠ x ∧ ∃ p' ∉ insert τ.cur τ.W, p.1 w = {τ.cur, p'} := by
  obtain ⟨-, -, -, -, -, h6⟩ := (Stage.agrees_move_iff hτ hx).1 (Stage.mem_nets.1 hp).2.2
  obtain ⟨-, w, hw, p', hp', hPw⟩ := (h6 τ.cur).1 (Finset.mem_insert_self _ _)
  exact ⟨w, fun h => hw (h ▸ Finset.mem_insert_self _ _), p', hp', hPw⟩

/-- The networks explored through a stage are divided according to the next step. -/
private theorem Stage.card_nets_binary {τ : Stage V} {r : V} {k u c₁ c₂ c₃ c₄ : ℕ}
    (hτ : τ.Valid r) (hu : ¬ τ.Unary r) (hc : (τ.foundᶜ).card = u + 1)
    (h₁ : ∀ x ∉ τ.found, ((τ.move x (insert τ.cur τ.o) τ.q).nets r k).card = c₁)
    (h₂ : ∀ x ∉ τ.found, ∀ p ∈ τ.o,
      ((τ.move x (τ.o.erase p) (τ.q ++ [{p, τ.cur}])).nets r k).card = c₂)
    (h₃ : ∀ x ∉ τ.found, ((τ.move x τ.o (τ.q ++ [{τ.cur}])).nets r k).card = c₃)
    (h₄ : τ.q = [] → c₄ = 0)
    (h₄' : ∀ x ∉ τ.found, ∀ S q, τ.q = S :: q → ((τ.resume x S q).nets r k).card = c₄) :
    (τ.nets r k).card = (u + 1) * (c₁ + τ.o.card * c₂ + c₃ + c₄) := by
  classical
  set A := τ.foundᶜ.biUnion fun x => (τ.move x (insert τ.cur τ.o) τ.q).nets r k with hA
  set B := (τ.foundᶜ ×ˢ τ.o).biUnion fun y =>
    (τ.move y.1 (τ.o.erase y.2) (τ.q ++ [{y.2, τ.cur}])).nets r k with hB
  set C := τ.foundᶜ.biUnion fun x => (τ.move x τ.o (τ.q ++ [{τ.cur}])).nets r k with hC
  have hself : τ.cur ∈ τ.found := Finset.mem_insert_self _ _
  have hfound : τ.found ≠ Finset.univ := by
    intro h
    simp [h] at hc
  have hWo : ∀ p ∈ τ.o, p ∈ insert τ.cur τ.W := fun p hp =>
    Finset.mem_insert_of_mem (hτ.pending p (Or.inl hp)).1
  have hAc : A.card = (u + 1) * c₁ := by
    rw [hA, Finset.card_biUnion,
      Finset.sum_const_nat fun x hx => h₁ x (Finset.mem_compl.1 hx), hc]
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    exact hxy ((Stage.eq_of_mem_nets_move hτ (Finset.mem_compl.1 hx) hp).symm.trans
      (Stage.eq_of_mem_nets_move hτ (Finset.mem_compl.1 hy) hp'))
  have hCc : C.card = (u + 1) * c₃ := by
    rw [hC, Finset.card_biUnion,
      Finset.sum_const_nat fun x hx => h₃ x (Finset.mem_compl.1 hx), hc]
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    exact hxy ((Stage.eq_of_mem_nets_move hτ (Finset.mem_compl.1 hx) hp).symm.trans
      (Stage.eq_of_mem_nets_move hτ (Finset.mem_compl.1 hy) hp'))
  have hBc : B.card = (u + 1) * (τ.o.card * c₂) := by
    rw [hB, Finset.card_biUnion, Finset.sum_const_nat, Finset.card_product, hc, mul_assoc]
    · intro y hy
      rw [Finset.mem_product, Finset.mem_compl] at hy
      exact h₂ y.1 hy.1 y.2 hy.2
    · rintro ⟨x, p₁⟩ hx ⟨y, p₂⟩ hy hxy
      rw [Finset.coe_product, Set.mem_prod] at hx hy
      have hx1 : x ∉ τ.found := Finset.mem_compl.1 hx.1
      have hy1 : y ∉ τ.found := Finset.mem_compl.1 hy.1
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      have h1 := Stage.eq_of_mem_nets_move hτ hx1 hp
      have h2 := Stage.eq_of_mem_nets_move hτ hy1 hp'
      obtain rfl : x = y := h1.symm.trans h2
      obtain ⟨w, hw, hPw⟩ := Stage.second_of_mem_q hτ hx1 hp (S := {p₁, τ.cur}) (by simp)
      obtain ⟨w', hw', hPw'⟩ := Stage.second_of_mem_q hτ hx1 hp' (S := {p₂, τ.cur}) (by simp)
      have h3 := Stage.second_unique hτ hu hx1 hp hw hw' (by simp [hPw]) (by simp [hPw'])
      rw [hPw, hPw'] at h3
      have h4 : p₁ ∈ ({p₂, τ.cur} : Finset V) := by simp [← h3]
      rw [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with rfl | rfl
      · exact hxy rfl
      · exact hτ.cur_notMem_o hx.2
  -- the moves and the resumptions give different main children
  have hmove : ∀ p ∈ A ∪ (B ∪ C), p.2 τ.cur ≠ τ.cur := by
    intro p hp
    have : ∃ x ∉ τ.found, p.2 τ.cur = x := by
      rw [Finset.mem_union, Finset.mem_union, hA, hB, hC, Finset.mem_biUnion, Finset.mem_biUnion,
        Finset.mem_biUnion] at hp
      rcases hp with ⟨x, hx, hp⟩ | ⟨y, hy, hp⟩ | ⟨x, hx, hp⟩
      · exact ⟨x, Finset.mem_compl.1 hx, Stage.eq_of_mem_nets_move hτ (Finset.mem_compl.1 hx) hp⟩
      · have hy := Finset.mem_compl.1 (Finset.mem_product.1 hy).1
        exact ⟨y.1, hy, Stage.eq_of_mem_nets_move hτ hy hp⟩
      · exact ⟨x, Finset.mem_compl.1 hx, Stage.eq_of_mem_nets_move hτ (Finset.mem_compl.1 hx) hp⟩
    obtain ⟨x, hx, h⟩ := this
    rw [h]
    rintro rfl
    exact hx hself
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [hB, Finset.mem_biUnion] at hp
    rw [hC, Finset.mem_biUnion] at hp'
    obtain ⟨⟨x, p₁⟩, hx, hp⟩ := hp
    obtain ⟨y, hy, hp'⟩ := hp'
    rw [Finset.mem_product] at hx
    have hx1 : x ∉ τ.found := Finset.mem_compl.1 hx.1
    obtain rfl : x = y := (Stage.eq_of_mem_nets_move hτ hx1 hp).symm.trans
      (Stage.eq_of_mem_nets_move hτ (Finset.mem_compl.1 hy) hp')
    obtain ⟨w, hw, hPw⟩ := Stage.second_of_mem_q hτ hx1 hp (S := {p₁, τ.cur}) (by simp)
    obtain ⟨w', hw', hPw'⟩ := Stage.second_of_mem_q hτ hx1 hp' (S := {τ.cur}) (by simp)
    have h3 := Stage.second_unique hτ hu hx1 hp hw hw' (by simp [hPw]) (by simp [hPw'])
    rw [hPw, hPw'] at h3
    have h4 : p₁ ∈ ({p₁, τ.cur} : Finset V) := Finset.mem_insert_self _ _
    rw [h3, Finset.mem_singleton] at h4
    exact hτ.cur_notMem_o (h4 ▸ hx.2)
  have hABC : Disjoint A (B ∪ C) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [hA, Finset.mem_biUnion] at hp
    obtain ⟨x, hx, hp⟩ := hp
    have hx1 : x ∉ τ.found := Finset.mem_compl.1 hx
    obtain ⟨w, hw, p', hp'W, hPw⟩ := Stage.second_of_open hτ hx1 hp
    have hsecond : ∃ w', w' ≠ x ∧ τ.cur ∈ p.1 w' ∧ p.1 w' ⊆ insert τ.cur τ.W := by
      rw [Finset.mem_union, hB, hC, Finset.mem_biUnion, Finset.mem_biUnion] at hp'
      rcases hp' with ⟨⟨y, p₁⟩, hy, hp'⟩ | ⟨y, hy, hp'⟩
      · rw [Finset.mem_product] at hy
        have hy1 : y ∉ τ.found := Finset.mem_compl.1 hy.1
        obtain rfl : x = y := (Stage.eq_of_mem_nets_move hτ hx1 hp).symm.trans
          (Stage.eq_of_mem_nets_move hτ hy1 hp')
        obtain ⟨w', hw', hPw'⟩ := Stage.second_of_mem_q hτ hx1 hp' (S := {p₁, τ.cur}) (by simp)
        refine ⟨w', hw', by simp [hPw'], ?_⟩
        rw [hPw', Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hWo p₁ hy.2, Finset.mem_insert_self _ _⟩
      · have hy1 : y ∉ τ.found := Finset.mem_compl.1 hy
        obtain rfl : x = y := (Stage.eq_of_mem_nets_move hτ hx1 hp).symm.trans
          (Stage.eq_of_mem_nets_move hτ hy1 hp')
        obtain ⟨w', hw', hPw'⟩ := Stage.second_of_mem_q hτ hx1 hp' (S := {τ.cur}) (by simp)
        exact ⟨w', hw', by simp [hPw'], by simp [hPw']⟩
    obtain ⟨w', hw', hcw', hsub⟩ := hsecond
    have h3 := Stage.second_unique hτ hu hx1 hp hw hw' (by simp [hPw]) hcw'
    exact hp'W (hsub (h3 ▸ by simp [hPw]))
  have hABCc : (A ∪ (B ∪ C)).card = (u + 1) * (c₁ + τ.o.card * c₂ + c₃) := by
    rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hBC, hAc, hBc, hCc]
    ring
  have hmem : ∀ p ∈ τ.nets r k, p ∈ A ∪ (B ∪ C) ∨
      ∃ z ∉ τ.found, ∃ S q, τ.q = S :: q ∧ p ∈ (τ.resume z S q).nets r k := by
    intro p hp
    obtain ⟨hN, hk, h⟩ := Stage.mem_nets.1 hp
    rw [Finset.mem_union, Finset.mem_union, hA, hB, hC, Finset.mem_biUnion, Finset.mem_biUnion,
      Finset.mem_biUnion]
    rcases h.exists_step hτ hN hu hfound with ⟨x, hx, h⟩ | ⟨x, hx, p₁, hp₁, h⟩ | ⟨x, hx, h⟩ |
      ⟨z, hz, S, q, hq, h⟩
    · exact Or.inl (Or.inr (Or.inr ⟨x, Finset.mem_compl.2 hx, Stage.mem_nets.2 ⟨hN, hk, h⟩⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨(x, p₁), Finset.mem_product.2 ⟨Finset.mem_compl.2 hx, hp₁⟩,
        Stage.mem_nets.2 ⟨hN, hk, h⟩⟩))
    · exact Or.inl (Or.inl ⟨x, Finset.mem_compl.2 hx, Stage.mem_nets.2 ⟨hN, hk, h⟩⟩)
    · exact Or.inr ⟨z, hz, S, q, hq, Stage.mem_nets.2 ⟨hN, hk, h⟩⟩
  have hmem' : ∀ p ∈ A ∪ (B ∪ C), p ∈ τ.nets r k := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_union, hA, hB, hC, Finset.mem_biUnion, Finset.mem_biUnion,
      Finset.mem_biUnion] at hp
    rcases hp with ⟨x, hx, hp⟩ | ⟨y, hy, hp⟩ | ⟨x, hx, hp⟩
    · obtain ⟨hN, hk, h⟩ := Stage.mem_nets.1 hp
      exact Stage.mem_nets.2 ⟨hN, hk, Stage.agrees_of_open hτ hN hu (Finset.mem_compl.1 hx) h⟩
    · obtain ⟨hN, hk, h⟩ := Stage.mem_nets.1 hp
      rw [Finset.mem_product, Finset.mem_compl] at hy
      exact Stage.mem_nets.2 ⟨hN, hk, Stage.agrees_of_close hτ hN hu hy.1 hy.2 h⟩
    · obtain ⟨hN, hk, h⟩ := Stage.mem_nets.1 hp
      exact Stage.mem_nets.2 ⟨hN, hk, Stage.agrees_of_branch hτ hN hu (Finset.mem_compl.1 hx) h⟩
  rcases hq : τ.q with _ | ⟨S, q⟩
  · have : τ.nets r k = A ∪ (B ∪ C) := by
      ext p
      refine ⟨fun hp => (hmem p hp).resolve_right ?_, hmem' p⟩
      rintro ⟨z, -, S, q, hq', -⟩
      simp [hq] at hq'
    rw [this, hABCc, h₄ hq, add_zero]
  · set D := τ.foundᶜ.biUnion fun z => (τ.resume z S q).nets r k with hD
    have hDz : ∀ z ∉ τ.found, ∀ p ∈ (τ.resume z S q).nets r k, p.2 τ.cur = τ.cur ∧ p.1 z = S := by
      intro z hz p hp
      obtain ⟨-, -, h3, h4, -⟩ := (Stage.agrees_resume_iff hτ hz).1 (Stage.mem_nets.1 hp).2.2
      exact ⟨h4, h3⟩
    have hDsub : ∀ z ∉ τ.found, ∀ p ∈ (τ.resume z S q).nets r k, p ∈ τ.nets r k := by
      intro z hz p hp
      obtain ⟨hN, hk, h⟩ := Stage.mem_nets.1 hp
      exact Stage.mem_nets.2 ⟨hN, hk, Stage.agrees_of_resume hτ hN hz hq h⟩
    have hDc : D.card = (u + 1) * c₄ := by
      rw [hD, Finset.card_biUnion,
        Finset.sum_const_nat fun x hx => h₄' x (Finset.mem_compl.1 hx) S q hq, hc]
      intro x hx y hy hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      have hx1 : x ∉ τ.found := Finset.mem_compl.1 hx
      have hy1 : y ∉ τ.found := Finset.mem_compl.1 hy
      have hSq : S ∈ τ.q := by simp [hq]
      obtain ⟨v, hv⟩ : S.Nonempty := by
        rw [← Finset.card_pos]
        rcases hτ.card_q S hSq with h | h <;> omega
      obtain ⟨hN, -, h⟩ := Stage.mem_nets.1 (hDsub x hx1 p hp)
      exact hxy (h.unique hτ hN (Or.inr ⟨S, hSq, hv⟩) hx1 hy1
        ((hDz x hx1 p hp).2 ▸ hv) ((hDz y hy1 p hp').2 ▸ hv))
    have : τ.nets r k = (A ∪ (B ∪ C)) ∪ D := by
      ext p
      rw [Finset.mem_union, hD, Finset.mem_biUnion]
      constructor
      · intro hp
        refine (hmem p hp).imp_right ?_
        rintro ⟨z, hz, S', q', hq', hp⟩
        rw [hq, List.cons.injEq] at hq'
        obtain ⟨rfl, rfl⟩ := hq'
        exact ⟨z, Finset.mem_compl.2 hz, hp⟩
      · rintro (hp | ⟨z, hz, hp⟩)
        · exact hmem' p hp
        · exact hDsub z (Finset.mem_compl.1 hz) p hp
    rw [this, Finset.card_union_of_disjoint, hABCc, hDc]
    · ring
    · rw [Finset.disjoint_left]
      intro p hp hp'
      rw [hD, Finset.mem_biUnion] at hp'
      obtain ⟨z, hz, hp'⟩ := hp'
      exact hmove p hp (hDz z (Finset.mem_compl.1 hz) p hp').1

open Classical in
private theorem Stage.card_nets {r : V} {k : ℕ} (u : ℕ) : ∀ τ : Stage V, τ.Valid r →
    (τ.foundᶜ).card = u →
    (τ.nets r k).card = u ! * ways k u (decide (τ.Unary r)) τ.o.card
      (τ.q.map fun S => decide (S.card = 2)) τ.known := by
  induction u with
  | zero =>
    intro τ hτ hc
    rw [Stage.card_nets_zero hτ (by simpa using hc), ways, Nat.factorial_zero, one_mul]
    simp only [decide_eq_false_iff_not, Finset.card_eq_zero, List.map_eq_nil_iff]
  | succ u ih =>
    intro τ hτ hc
    by_cases hu : τ.Unary r
    · rw [Stage.card_nets_unary (c := u ! * ways k u false τ.o.card
        (τ.q.map fun S => decide (S.card = 2)) τ.known) hτ hu hc, Nat.factorial_succ, mul_assoc]
      · simp [hu, ways]
      · intro x hx
        rw [ih _ (hτ.move_unary hu hx) (Stage.card_compl hc hx), Stage.known_move hτ hx,
          decide_eq_false (Stage.not_unary_move hτ hx _ _)]
        rfl
    · rw [decide_eq_false hu, ways_succ, Nat.factorial_succ, mul_assoc, Stage.card_nets_binary
        (c₁ := u ! * ways k u false (τ.o.card + 1) (τ.q.map fun S => decide (S.card = 2))
          (τ.known + 1))
        (c₂ := u ! * ways k u false (τ.o.card - 1)
          ((τ.q.map fun S => decide (S.card = 2)) ++ [true]) τ.known)
        (c₃ := u ! * ways k u false τ.o.card
          ((τ.q.map fun S => decide (S.card = 2)) ++ [false]) τ.known)
        (c₄ := u ! * match τ.q.map fun S => decide (S.card = 2) with
          | [] => 0
          | b :: q' => ways k u b τ.o.card q' τ.known) hτ hu hc]
      · ring
      · intro x hx
        rw [ih _ (hτ.move_open hu hx) (Stage.card_compl hc hx), Stage.known_move hτ hx,
          decide_eq_false (Stage.not_unary_move hτ hx _ _)]
        simp only [Stage.move, Finset.card_insert_of_notMem hτ.cur_notMem_o]
        congr 2
        rw [Stage.known]
        ring
      · intro x hx p hp
        have hpc : p ≠ τ.cur := by rintro rfl; exact hτ.cur_notMem_o hp
        rw [ih _ (hτ.move_close hu hx hp) (Stage.card_compl hc hx), Stage.known_move hτ hx,
          decide_eq_false (Stage.not_unary_move hτ hx _ _)]
        have hpos : 0 < τ.o.card := Finset.card_pos.2 ⟨p, hp⟩
        simp only [Stage.move, Finset.card_erase_of_mem hp, List.map_append, List.map_cons,
          List.map_nil, Finset.card_pair hpc, decide_true]
        congr 2
        rw [Stage.known, List.count_append]
        simp
        omega
      · intro x hx
        rw [ih _ (hτ.move_branch hu hx) (Stage.card_compl hc hx), Stage.known_move hτ hx,
          decide_eq_false (Stage.not_unary_move hτ hx _ _)]
        simp only [Stage.move, List.map_append, List.map_cons, List.map_nil,
          Finset.card_singleton]
        congr 2
        rw [Stage.known, List.count_append]
        simp
      · intro hq
        simp [hq]
      · intro x hx S q hq
        rw [ih _ (hτ.resume hu hx hq) (Stage.card_compl hc hx), Stage.known_resume hτ hx hq, hq]
        simp only [Stage.unary_resume hτ hx S q]
        rfl

open Classical in
/-- **The number of tree-child networks with a choice of main children.** On `4 k + 2 l + 2`
labelled vertices, one of them the root, the tree-child networks with `k` reticulations, counted
with a choice of a child of in-degree one for each vertex that is not a leaf, are
`(4 k + 2 l + 1)! * closed k l (k + l)`. -/
private theorem card_nets (r : V) (k l : ℕ) (hV : Fintype.card V = 4 * k + 2 * l + 2) :
    (Finset.univ.filter fun p : (V → Finset V) × (V → V) =>
      IsNet r p.1 p.2 ∧ reticulations p.1 = k).card =
      (4 * k + 2 * l + 1)! * closed k l (k + l) := by
  set τ : Stage V := ⟨fun _ => ∅, id, ∅, r, ∅, []⟩ with hτd
  have hfound : τ.found = {r} := rfl
  have hu : τ.Unary r := Or.inl rfl
  have hret : reticulations τ.P = 0 := by simp [hτd, reticulations]
  have hτ : τ.Valid r := by
    refine ⟨?_, ?_, ⟨fun _ => 0, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hτd, Stage.Pending, Stage.found]
  have hnets : (Finset.univ.filter fun p : (V → Finset V) × (V → V) =>
      IsNet r p.1 p.2 ∧ reticulations p.1 = k) = τ.nets r k := by
    ext ⟨P, m⟩
    rw [Stage.mem_nets, Finset.mem_filter]
    constructor
    · rintro ⟨-, hN, hk⟩
      refine ⟨hN, hk, fun v hv => ?_, fun v hv => ?_, fun S => ⟨fun hS => ?_, ?_⟩,
        fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
      · rw [hfound, Finset.mem_singleton] at hv
        rw [hv]
        exact hN.root
      · simp [hτd] at hv
      · simp [hτd] at hS
      · rintro ⟨z, hz, rfl, hS⟩
        rw [hfound, Finset.mem_singleton] at hz
        have : P z = ∅ := Finset.subset_empty.1 hS
        rcases hN.card z hz with h | h <;> simp [this] at h
      · simp [hτd] at hp
      · simp [hτd] at hp
    · rintro ⟨hN, hk, -⟩
      exact ⟨Finset.mem_univ _, hN, hk⟩
  have hc : (τ.foundᶜ).card = 4 * k + 2 * l + 1 := by
    rw [hfound, Finset.card_compl, hV, Finset.card_singleton]
    omega
  rw [hnets, Stage.card_nets _ τ hτ hc, Stage.known, hret, decide_eq_true hu]
  congr 1
  rw [← completions_eq_closed]
  exact ways_eq_completions (4 * k + 2 * l) 0 [] 0 k l (by omega) (by simp)

end Exploration

/-! ### Labelled networks -/

section Transfer

open WantedExt.Biology.TreeChildNetworkGrowthWanted
open scoped Nat

section Net

variable {V : Type*} [Fintype V] [DecidableEq V] {r : V} {P : V → Finset V} {m : V → V}

/-- The possible main children of a vertex. -/
private def choices (P : V → Finset V) (v : V) : Finset V :=
  if children P v = ∅ then {v} else {w ∈ children P v | (P w).card = 1}

private theorem isNet_iff (h : IsNet r P m) (m' : V → V) :
    IsNet r P m' ↔ ∀ v, m' v ∈ choices P v := by
  constructor
  · intro h' v
    rw [choices]
    split_ifs with hc
    · rw [Finset.mem_singleton]
      by_contra hv
      have : m' v ∈ children P v := by
        by_cases h1 : v = r ∨ (P v).card = 2
        · simp [h'.single v h1]
        · push Not at h1
          rcases h'.tree v h1.1 ((h'.card v h1.1).resolve_right h1.2) with h2 | ⟨w, -, h2⟩
          · exact absurd h2.1 hv
          · simp [h2]
      simp [hc] at this
    · have hmem : m' v ∈ children P v ∧ m' v ≠ v := by
        by_cases h1 : v = r ∨ (P v).card = 2
        · have h3 : m' v ∈ children P v := by simp [h'.single v h1]
          refine ⟨h3, fun h4 => ?_⟩
          rw [h4, mem_children] at h3
          obtain ⟨rk, hrk⟩ := h.acyclic
          exact lt_irrefl _ (hrk v v h3)
        · push Not at h1
          rcases h'.tree v h1.1 ((h'.card v h1.1).resolve_right h1.2) with h2 | ⟨w, -, h2⟩
          · exact absurd h2.2 hc
          · have h3 : m' v ∈ children P v := by simp [h2]
            refine ⟨h3, fun h4 => ?_⟩
            rw [h4, mem_children] at h3
            obtain ⟨rk, hrk⟩ := h.acyclic
            exact lt_irrefl _ (hrk v v h3)
      exact Finset.mem_filter.2 ⟨hmem.1, h'.main v hmem.2⟩
  · intro h'
    have hempty : ∀ v, children P v = ∅ → m' v = v := by
      intro v hv
      have := h' v
      rwa [choices, ite_eq_left hv, Finset.mem_singleton] at this
    have hne : ∀ v, children P v ≠ ∅ → m' v ∈ children P v ∧ (P (m' v)).card = 1 := by
      intro v hv
      have := h' v
      rwa [choices, ite_eq_right hv, Finset.mem_filter] at this
    refine ⟨h.acyclic, h.root, h.card, fun v hv => ?_, fun v hvr hv => ?_, fun v hv => ?_⟩
    · have h1 := h.single v hv
      have h2 := (hne v (by simp [h1])).1
      rw [h1, Finset.mem_singleton] at h2
      rw [h1, h2]
    · rcases h.tree v hvr hv with ⟨-, h1⟩ | ⟨w, hw, h1⟩
      · exact Or.inl ⟨hempty v h1, h1⟩
      · right
        have h2 := (hne v (by simp [h1])).1
        rw [h1, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h2 | h2
        · exact ⟨w, by rwa [h2], by rw [h1, h2]⟩
        · exact ⟨m v, by rw [h2]; exact hw.symm, by rw [h1, h2, Finset.pair_comm]⟩
    · exact (hne v fun h => hv (hempty v h)).2

private theorem sum_card_children : ∑ v, (children P v).card = ∑ v, (P v).card := by
  simp only [children, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext u
  simp

/-- The number of leaves. -/
private def leafNumber (P : V → Finset V) : ℕ := (Finset.univ.filter fun v => children P v = ∅).card

private theorem IsNet.card_eq (h : IsNet r P m) (v : V) : (P v).card =
    (if (P v).card = 2 then 1 else 0) + if v = r then 0 else 1 := by
  by_cases hv : v = r
  · simp [hv, h.root]
  · rcases h.card v hv with h1 | h1 <;> simp [h1, hv]

private theorem IsNet.sum_card (h : IsNet r P m) :
    ∑ v, (P v).card + 1 = reticulations P + Fintype.card V := by
  have h1 : ∑ v, (P v).card = reticulations P + ∑ v, if v = r then 0 else 1 := by
    rw [reticulations, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => h.card_eq v
  have h2 : ∑ v : V, (if v = r then 0 else 1) + 1 = Fintype.card V := by
    have : ∑ v : V, ((if v = r then 0 else 1) + if v = r then 1 else 0) = Fintype.card V := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
    rw [Finset.sum_add_distrib] at this
    simpa using this
  omega

private theorem IsNet.card_children (h : IsNet r P m) (v : V) :
    (children P v).card + (if (P v).card = 2 then 1 else 0) + (if v = r then 1 else 0) +
      2 * (if children P v = ∅ then 1 else 0) = 2 := by
  by_cases h1 : v = r ∨ (P v).card = 2
  · have h2 := h.single v h1
    rw [h2]
    rcases h1 with rfl | h1
    · simp [h.root]
    · have : v ≠ r := by rintro rfl; simp [h.root] at h1
      simp [h1, this]
  · push Not at h1
    rcases h.tree v h1.1 ((h.card v h1.1).resolve_right h1.2) with ⟨-, h2⟩ | ⟨w, hw, h2⟩
    · simp [h2, h1.1, h1.2]
    · simp [h2, h1.1, h1.2, Finset.card_pair hw.symm]

/-- The handshake identity: the leaves and the reticulations are half of the vertices. -/
private theorem IsNet.two_mul_add (h : IsNet r P m) :
    2 * (leafNumber P + reticulations P) = Fintype.card V := by
  have h1 := h.sum_card
  have h2 : ∑ v, (children P v).card + reticulations P + 1 + 2 * leafNumber P =
      2 * Fintype.card V := by
    have : ∑ v : V, ((children P v).card + (if (P v).card = 2 then 1 else 0) +
        (if v = r then 1 else 0) + 2 * (if children P v = ∅ then 1 else 0)) =
        ∑ _v : V, 2 := Finset.sum_congr rfl fun v _ => h.card_children v
    have h3 : ∑ v : V, (if v = r then 1 else 0) = 1 := by simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h3,
      ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card V)] at this
    exact this
  rw [sum_card_children] at h2
  omega

private theorem IsNet.sum_card_choices (h : IsNet r P m) :
    ∑ v, (choices P v).card + reticulations P + 1 = leafNumber P + Fintype.card V := by
  have h1 : ∀ v, (choices P v).card = (if children P v = ∅ then 1 else 0) +
      ∑ w, if v ∈ P w ∧ (P w).card = 1 then 1 else 0 := by
    intro v
    rw [← Finset.card_filter, choices]
    have h2 : (Finset.univ.filter fun w => v ∈ P w ∧ (P w).card = 1) =
        {w ∈ children P v | (P w).card = 1} := by
      ext w
      simp [mem_children]
    rw [h2]
    split_ifs with hc
    · simp [hc]
    · rw [zero_add]
  have h3 : ∀ w, (∑ v, if v ∈ P w ∧ (P w).card = 1 then 1 else 0) +
      (if (P w).card = 2 then 1 else 0) + (if w = r then 1 else 0) = 1 := by
    intro w
    have h4 : (∑ v, if v ∈ P w ∧ (P w).card = 1 then 1 else 0) =
        if (P w).card = 1 then 1 else 0 := by
      split_ifs with hw
      · rw [← hw]
        simp [hw]
      · simp [hw]
    rw [h4]
    by_cases hw : w = r
    · simp [hw, h.root]
    · rcases h.card w hw with h5 | h5 <;> simp [hw, h5]
  have h5 : ∑ w : V, ((∑ v, if v ∈ P w ∧ (P w).card = 1 then 1 else 0) +
      (if (P w).card = 2 then 1 else 0) + (if w = r then 1 else 0)) = ∑ _w : V, 1 :=
    Finset.sum_congr rfl fun w _ => h3 w
  have h6 : ∑ v : V, (if v = r then 1 else 0) = 1 := by simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h6, ← Finset.card_filter, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Finset.sum_comm] at h5
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_add_distrib, ← Finset.card_filter, ← h5,
    leafNumber, reticulations]
  ring

private theorem IsNet.card_choices (h : IsNet r P m) (v : V) :
    (choices P v).card = 1 ∨ (choices P v).card = 2 := by
  have h1 : 0 < (choices P v).card := Finset.card_pos.2 ⟨m v, (isNet_iff h m).1 h v⟩
  have h2 : (choices P v).card ≤ 2 := by
    rw [choices]
    split_ifs with hc
    · simp
    · have h3 := h.card_children v
      have h4 := Finset.card_filter_le (children P v) fun w => (P w).card = 1
      omega
  omega

/-- The number of choices of main children in a network. -/
private theorem IsNet.prod_card_choices (h : IsNet r P m) :
    2 ^ (2 * reticulations P + 1) * ∏ v, (choices P v).card = 2 ^ (Fintype.card V / 2) := by
  have h1 : ∏ v, (choices P v).card = 2 ^ ∑ v, ((choices P v).card - 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rcases h.card_choices v with h2 | h2 <;> simp [h2]
  have h2 : ∑ v, ((choices P v).card - 1) + Fintype.card V = ∑ v, (choices P v).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases h.card_choices v with h3 | h3 <;> omega
  have h3 := h.sum_card_choices
  have h4 := h.two_mul_add
  rw [h1, ← pow_add]
  congr 1
  omega

/-- A tree-child network has more leaves than reticulations. -/
private theorem IsNet.reticulations_lt (h : IsNet r P m) : reticulations P < leafNumber P := by
  have h1 := h.sum_card_choices
  have h2 : Fintype.card V ≤ ∑ v, (choices P v).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v _ => ?_
    rcases h.card_choices v with h3 | h3 <;> omega
  omega

open Classical in
/-- The number of tree-child networks with `k` reticulations. -/
private theorem card_networks (r : V) (k l : ℕ) (hV : Fintype.card V = 4 * k + 2 * l + 2) :
    2 ^ l * (Finset.univ.filter fun P : V → Finset V =>
      (∃ m, IsNet r P m) ∧ reticulations P = k).card =
      (4 * k + 2 * l + 1)! * closed k l (k + l) := by
  rw [← card_nets r k l hV]
  have h1 : (Finset.univ.filter fun p : (V → Finset V) × (V → V) =>
      IsNet r p.1 p.2 ∧ reticulations p.1 = k).card = ∑ P ∈ Finset.univ.filter fun P =>
        (∃ m, IsNet r P m) ∧ reticulations P = k,
      (Finset.univ.filter fun m => IsNet r P m).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := Finset.univ.filter fun P : V → Finset V => (∃ m, IsNet r P m) ∧ reticulations P = k)]
    · refine Finset.sum_congr rfl fun P hP => ?_
      rw [Finset.mem_filter] at hP
      refine Finset.card_bij' (fun p _ => p.2) (fun m _ => (P, m)) ?_ ?_ ?_ ?_
      · rintro ⟨P', m⟩ hp
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        obtain ⟨⟨-, h, -⟩, rfl⟩ := hp
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      · intro m hm
        rw [Finset.mem_filter] at hm
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hm.2, hP.2.2⟩, rfl⟩
      · rintro ⟨P', m⟩ hp
        rw [Finset.mem_filter] at hp
        exact Prod.ext hp.2.symm rfl
      · intro m _
        rfl
    · rintro ⟨P, m⟩ hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨m, hp.2.1⟩, hp.2.2⟩)
  rw [h1, Finset.sum_const_nat (m := 2 ^ l), mul_comm]
  intro P hP
  rw [Finset.mem_filter] at hP
  obtain ⟨-, ⟨m, hm⟩, hk⟩ := hP
  have h2 : (Finset.univ.filter fun m => IsNet r P m) = Fintype.piFinset fun v => choices P v := by
    ext m'
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h => (isNet_iff hm m').1 h.2, fun h => ⟨Finset.mem_univ _, (isNet_iff hm m').2 h⟩⟩
  rw [h2, Fintype.card_piFinset]
  have h3 := hm.prod_card_choices
  rw [hk, hV, show (4 * k + 2 * l + 2) / 2 = 2 * k + 1 + l by omega, pow_add _ (2 * k + 1)] at h3
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h3

end Net

/-! #### Digraphs and parent sets -/

section Digraph

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The parent sets of a digraph. -/
private noncomputable def parents (G : Digraph V) (v : V) : Finset V := {u | G.Adj u v}

omit [DecidableEq V] in
private theorem mem_parents {G : Digraph V} {u v : V} : u ∈ parents G v ↔ G.Adj u v := by
  simp [parents]

/-- A digraph on `V` is the same as a family of parent sets. -/
private noncomputable def parentsEquiv : Digraph V ≃ (V → Finset V) where
  toFun := parents
  invFun P := ⟨fun u v => u ∈ P v⟩
  left_inv G := by
    ext u v
    exact mem_parents
  right_inv P := by
    ext v u
    exact mem_parents

omit [DecidableEq V] in
private theorem inDegree_eq (G : Digraph V) (v : V) : inDegree G v = (parents G v).card := by
  rw [inDegree]
  congr 1

private theorem outDegree_eq (G : Digraph V) (v : V) :
    outDegree G v = (children (parents G) v).card := by
  classical
  rw [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext u
  simp [mem_children, mem_parents]

private theorem leafCount_eq (G : Digraph V) : leafCount G = leafNumber (parents G) := by
  classical
  rw [leafCount, leafNumber]
  congr 1
  ext v
  rw [Digraph.mem_leaves, Finset.mem_filter, Finset.eq_empty_iff_forall_notMem]
  simp [mem_children, mem_parents]

omit [DecidableEq V] in
private theorem reticulationCount_eq (G : Digraph V) :
    reticulationCount G = reticulations (parents G) := by
  rw [reticulationCount, reticulations, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [inDegree_eq]

/-- Tree-child networks, in terms of parent sets and main children. -/
private theorem isTreeChild_iff {N : ℕ} {G : Digraph (Option (Fin N))} :
    IsTreeChild N G ↔ ∃ m, IsNet none (parents G) m := by
  classical
  constructor
  · rintro ⟨h1, h2, h3, -, h5, h6⟩
    simp only [inDegree_eq, outDegree_eq] at h2 h3 h5 h6
    have h7 : ∀ v, ∃ w, (children (parents G) v = ∅ → w = v) ∧
        (children (parents G) v ≠ ∅ → w ∈ children (parents G) v ∧ (parents G w).card = 1) := by
      intro v
      by_cases hv : children (parents G) v = ∅
      · exact ⟨v, fun _ => rfl, fun h => absurd hv h⟩
      · obtain ⟨w, hw, hw'⟩ := h6 v (by simpa using hv)
        exact ⟨w, fun h => absurd h hv, fun _ => ⟨mem_children.2 (mem_parents.2 hw), hw'⟩⟩
    choose m hm hm' using h7
    refine ⟨m, ?_, by simpa using h2, fun v hv => ?_, fun v hv => ?_, fun v hvr hv => ?_,
      fun v hv => ?_⟩
    · obtain ⟨σ, hσ⟩ := h1.exists_isTopologicalOrder
      exact ⟨fun v => σ v, fun v u hu => hσ (mem_parents.1 hu)⟩
    · rcases h5 v hv with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · have hc : (children (parents G) v).card = 1 := by
        by_cases hvr : v = none
        · rw [hvr, h3]
        · have h8 := hv.resolve_left hvr
          rcases h5 v hvr with h | h
          · omega
          · exact h.2
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hc
      have := (hm' v (by simp [hw])).1
      rw [hw, Finset.mem_singleton] at this
      rw [hw, this]
    · rcases h5 v hvr with h | h
      · rcases h.2 with h8 | h8
        · rw [Finset.card_eq_zero] at h8
          exact Or.inl ⟨hm v h8, h8⟩
        · right
          obtain ⟨a, b, hab, hv2⟩ := Finset.card_eq_two.1 h8
          have := (hm' v (by simp [hv2])).1
          rw [hv2, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h9 | h9
          · exact ⟨b, by rw [h9]; exact hab.symm, by rw [hv2, h9]⟩
          · exact ⟨a, by rw [h9]; exact hab, by rw [hv2, h9, Finset.pair_comm]⟩
      · omega
    · exact (hm' v fun h => hv (hm v h)).2
  · rintro ⟨m, h⟩
    have hself : ∀ v, v ∉ parents G v := by
      obtain ⟨rk, hrk⟩ := h.acyclic
      exact fun v hv => lt_irrefl _ (hrk v v hv)
    simp only [IsTreeChild, inDegree_eq, outDegree_eq]
    refine ⟨fun v hv => ?_, by simp [h.root], by simp [h.single none (Or.inl rfl)], fun v => ?_,
      fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨rk, hrk⟩ := h.acyclic
      have : ∀ u v, Relation.TransGen G.Adj u v → rk u < rk v := by
        intro u v huv
        induction huv with
        | single h => exact hrk _ _ (mem_parents.2 h)
        | tail _ h ih => exact ih.trans (hrk _ _ (mem_parents.2 h))
      exact lt_irrefl _ (this v v hv)
    · obtain ⟨rk, hrk⟩ := h.acyclic
      induction hn : rk v using Nat.strong_induction_on generalizing v with
      | _ n ih =>
        by_cases hv : v = none
        · rw [hv]
        · obtain ⟨u, hu⟩ : (parents G v).Nonempty := by
            rw [← Finset.card_pos]
            rcases h.card v hv with h8 | h8 <;> omega
          exact (ih (rk u) (hn ▸ hrk v u hu) u rfl).tail (mem_parents.1 hu)
    · rcases h.card v hv with h8 | h8
      · refine Or.inl ⟨h8, ?_⟩
        rcases h.tree v hv h8 with ⟨-, h9⟩ | ⟨w, hw, h9⟩
        · simp [h9]
        · exact Or.inr (by rw [h9, Finset.card_pair hw.symm])
      · exact Or.inr ⟨h8, by simp [h.single v (Or.inr h8)]⟩
    · have h8 : m v ∈ choices (parents G) v := (isNet_iff h m).1 h v
      rw [choices, ite_eq_right (by simpa using hv), Finset.mem_filter, mem_children,
        mem_parents] at h8
      exact ⟨m v, h8⟩

end Digraph

/-- **The handshake identity for tree-child networks.** -/
private theorem two_mul_leafCount_add_reticulationCount {N : ℕ} {G : Digraph (Option (Fin N))}
    (h : IsTreeChild N G) : 2 * (leafCount G + reticulationCount G) = N + 1 := by
  obtain ⟨m, hm⟩ := isTreeChild_iff.1 h
  rw [leafCount_eq, reticulationCount_eq, hm.two_mul_add, Fintype.card_option, Fintype.card_fin]

private theorem reticulationCount_lt_leafCount {N : ℕ} {G : Digraph (Option (Fin N))}
    (h : IsTreeChild N G) : reticulationCount G < leafCount G := by
  obtain ⟨m, hm⟩ := isTreeChild_iff.1 h
  rw [leafCount_eq, reticulationCount_eq]
  exact hm.reticulations_lt

/-- The number of labelled tree-child networks with `k` reticulations. -/
private noncomputable def countWith (N k : ℕ) : ℕ :=
  Nat.card {G : Digraph (Option (Fin N)) // IsTreeChild N G ∧ reticulationCount G = k}

private theorem two_pow_mul_countWith (k l : ℕ) : 2 ^ l * countWith (4 * k + 2 * l + 1) k =
    (4 * k + 2 * l + 1)! * closed k l (k + l) := by
  classical
  rw [← card_networks (none : Option (Fin (4 * k + 2 * l + 1))) k l (by simp), countWith]
  congr 1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (parentsEquiv.subtypeEquiv fun G => ?_)
  rw [isTreeChild_iff, reticulationCount_eq]
  rfl

private theorem nodeLabelledCount_eq_zero {N : ℕ} (hN : Even N) : nodeLabelledCount N = 0 := by
  have : IsEmpty {G : Digraph (Option (Fin N)) // IsTreeChild N G} := by
    refine ⟨fun G => ?_⟩
    have := two_mul_leafCount_add_reticulationCount G.2
    obtain ⟨a, ha⟩ := hN
    omega
  exact Nat.card_of_isEmpty

/-- The labelled tree-child networks, sorted by their number of reticulations. -/
private theorem nodeLabelledCount_eq_sum (m : ℕ) : nodeLabelledCount (2 * m + 1) =
    ∑ k ∈ Finset.range (m / 2 + 1), countWith (2 * m + 1) k := by
  classical
  rw [nodeLabelledCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := reticulationCount) (t := Finset.range (m / 2 + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [countWith, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  · intro G hG
    have hG : IsTreeChild (2 * m + 1) G := by simpa using hG
    have h1 := two_mul_leafCount_add_reticulationCount hG
    have h2 := reticulationCount_lt_leafCount hG
    rw [Finset.mem_coe, Finset.mem_range]
    omega

end Transfer

/-! ### Leaf-labelled networks -/

section Reduction

open WantedExt.Biology.TreeChildNetworkGrowthWanted
open scoped Nat

section Transport

variable {V : Type*} [Fintype V]

private theorem inDegree_eq_natCard (G : Digraph V) (v : V) :
    inDegree G v = Nat.card {u // G.Adj u v} := by
  classical
  rw [inDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

/-- The image of a digraph under a permutation of its vertices. -/
private def image (e : V ≃ V) (G : Digraph V) : Digraph V :=
  ⟨fun u v => G.Adj (e.symm u) (e.symm v)⟩

omit [Fintype V] in
private theorem image_adj {e : V ≃ V} {G : Digraph V} {u v : V} :
    (image e G).Adj (e u) (e v) ↔ G.Adj u v := by
  simp [image]

private theorem inDegree_image (e : V ≃ V) (G : Digraph V) (v : V) :
    inDegree (image e G) (e v) = inDegree G v := by
  rw [inDegree_eq_natCard, inDegree_eq_natCard]
  exact (Nat.card_congr (e.subtypeEquiv fun _ => image_adj.symm)).symm

private theorem outDegree_image (e : V ≃ V) (G : Digraph V) (v : V) :
    outDegree (image e G) (e v) = outDegree G v :=
  (Nat.card_congr (e.subtypeEquiv fun _ => image_adj.symm)).symm

private theorem reticulationCount_image (e : V ≃ V) (G : Digraph V) :
    reticulationCount (image e G) = reticulationCount G :=
  (Nat.card_congr (e.subtypeEquiv fun v => by rw [inDegree_image])).symm

private theorem isTreeChild_image {N : ℕ} {G : Digraph (Option (Fin N))} (h : IsTreeChild N G)
    {e : Option (Fin N) ≃ Option (Fin N)} (he : e none = none) : IsTreeChild N (image e G) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hall : ∀ {p : Option (Fin N) → Prop}, (∀ v, p (e v)) → ∀ v, p v := fun hp v => by
    simpa using hp (e.symm v)
  refine ⟨hall fun v hv => h1 v ?_, ?_, ?_, hall fun v => ?_, hall fun v hv => ?_,
    hall fun v hv => ?_⟩
  · have : Relation.TransGen G.Adj (e.symm (e v)) (e.symm (e v)) :=
      Relation.TransGen.lift (p := G.Adj) e.symm (fun _ _ h => h) _ _ hv
    simpa using this
  · rw [← he, inDegree_image, h2]
  · rw [← he, outDegree_image, h3]
  · have : Relation.ReflTransGen (image e G).Adj (e none) (e v) :=
      Relation.ReflTransGen.lift (p := (image e G).Adj) e (fun _ _ h => image_adj.2 h) _ _
        (h4 v)
    rwa [he] at this
  · rw [inDegree_image, outDegree_image]
    exact h5 v fun h => hv (by rw [h, he])
  · rw [outDegree_image] at hv
    obtain ⟨w, hw, hw'⟩ := h6 v hv
    exact ⟨e w, image_adj.2 hw, by rwa [inDegree_image]⟩

/-- The only automorphism of a tree-child network that fixes the leaves is the identity. -/
private theorem eq_of_image_eq {N : ℕ} {G : Digraph (Option (Fin N))} (h : IsTreeChild N G)
    {e e' : Option (Fin N) ≃ Option (Fin N)} (hG : image e G = image e' G)
    (hleaf : ∀ v, outDegree G v = 0 → e v = e' v) : e = e' := by
  obtain ⟨σ, hσ⟩ := h.1.exists_isTopologicalOrder
  ext1 v
  induction hn : Fintype.card (Option (Fin N)) - σ v using Nat.strong_induction_on
    generalizing v with
  | _ n ih =>
    by_cases hv : outDegree G v = 0
    · exact hleaf v hv
    · obtain ⟨w, hw, hw'⟩ := h.2.2.2.2.2 v hv
      have h1 : e w = e' w := by
        refine ih _ ?_ w rfl
        have h2 : (σ v : ℕ) < σ w := hσ hw
        have h3 := (σ w).2
        omega
      have h2 : (image e G).Adj (e v) (e w) := image_adj.2 hw
      have h3 : (image e G).Adj (e' v) (e w) := by
        rw [hG, h1]
        exact image_adj.2 hw
      have h4 : inDegree (image e G) (e w) = 1 := by rw [inDegree_image, hw']
      rw [inDegree_eq_natCard, Nat.card_eq_one_iff_unique] at h4
      have := @Subsingleton.elim _ h4.1 ⟨e v, h2⟩ ⟨e' v, h3⟩
      simpa using this

end Transport

section Presentations

variable {n k : ℕ}

private abbrev Vertices (n k : ℕ) := Option (Fin (2 * (n + k) - 1))

/-- The permutations of the vertices that fix the root. -/
private abbrev RootedPerm (n k : ℕ) := {e : Vertices n k ≃ Vertices n k // e none = none}

/-- The image of a presentation under a permutation of its vertices. -/
private def transport (e : RootedPerm n k) (p : LeafLabelledPresentation n k) :
    LeafLabelledPresentation n k :=
  ⟨(image e.1 p.1.1, p.1.2.trans e.1.toEmbedding), isTreeChild_image p.2.1 e.2,
    (reticulationCount_image _ _).trans p.2.2.1, fun v => by
      obtain ⟨v, rfl⟩ := e.1.surjective v
      rw [outDegree_image, p.2.2.2 v]
      simp⟩

private theorem iso_iff {p q : LeafLabelledPresentation n k} :
    LeafLabelledIso n k p q ↔ ∃ e, transport e p = q := by
  constructor
  · rintro ⟨e, he, h1, h2⟩
    refine ⟨⟨e, he⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · ext u v
      change p.1.1.Adj _ _ ↔ _
      rw [h2]
      simp
    · ext1 i
      exact h1 i
  · rintro ⟨e, rfl⟩
    exact ⟨e.1, e.2, fun i => rfl, fun u v => image_adj.symm⟩

private theorem transport_injective (p : LeafLabelledPresentation n k) :
    Function.Injective fun e => transport e p := by
  intro e e' h
  have h1 := congrArg (fun q : LeafLabelledPresentation n k => q.1.1) h
  have h2 := congrArg (fun q : LeafLabelledPresentation n k => q.1.2) h
  refine Subtype.ext (eq_of_image_eq p.2.1 h1 fun v hv => ?_)
  obtain ⟨i, rfl⟩ := (p.2.2.2 v).1 hv
  exact DFunLike.congr_fun h2 i

private theorem iso_equivalence : Equivalence (LeafLabelledIso n k) := by
  refine ⟨fun p => ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩, ?_, ?_⟩
  · rintro p q ⟨e, he, h1, h2⟩
    refine ⟨e.symm, by rw [Equiv.symm_apply_eq, he], fun i => ?_, fun u v => ?_⟩
    · rw [Equiv.symm_apply_eq, h1]
    · rw [h2]
      simp
  · rintro p q s ⟨e, he, h1, h2⟩ ⟨e', he', h1', h2'⟩
    refine ⟨e.trans e', by simp [he, he'], fun i => ?_, fun u v => ?_⟩
    · simp [h1, h1']
    · rw [h2, h2']
      rfl

private theorem card_rootedPerm : Nat.card (RootedPerm n k) = (2 * (n + k) - 1)! := by
  classical
  rw [Nat.card_congr (Equiv.optionSubtype (none : Vertices n k)), Nat.card_eq_fintype_card,
    Fintype.card_equiv (Equiv.optionSubtype (none : Vertices n k) ⟨Equiv.refl _, rfl⟩),
    Fintype.card_fin]

private theorem card_presentation : Nat.card (LeafLabelledPresentation n k) =
    (2 * (n + k) - 1)! * leafLabelledCount n k := by
  have hout : ∀ c : Quot (LeafLabelledIso n k), ∀ q, Quot.mk _ q = c ↔
      LeafLabelledIso n k c.out q := by
    intro c q
    rw [← iso_equivalence.quot_mk_eq_iff, Quot.out_eq, eq_comm]
  let f : RootedPerm n k × Quot (LeafLabelledIso n k) → LeafLabelledPresentation n k :=
    fun x => transport x.1 x.2.out
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨e, c⟩ ⟨e', c'⟩ h
      have h1 : Quot.mk _ (f (e, c)) = c := (hout c _).2 (iso_iff.2 ⟨e, rfl⟩)
      have h2 : Quot.mk _ (f (e', c')) = c' := (hout c' _).2 (iso_iff.2 ⟨e', rfl⟩)
      obtain rfl : c = c' := by rw [← h1, ← h2, h]
      exact Prod.ext (transport_injective _ h) rfl
    · intro q
      obtain ⟨e, he⟩ := iso_iff.1 ((hout (Quot.mk _ q) q).1 rfl)
      exact ⟨(e, Quot.mk _ q), he⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, card_rootedPerm,
    leafLabelledCount]

/-- The labellings of the leaves of a network by `1, …, n`. -/
private noncomputable def labellingEquiv {V : Type*} (p : V → Prop) :
    {ℓ : Fin n ↪ V // ∀ v, p v ↔ ∃ i, ℓ i = v} ≃ (Fin n ≃ {v // p v}) where
  toFun ℓ := Equiv.ofBijective (fun i => ⟨ℓ.1 i, (ℓ.2 _).2 ⟨i, rfl⟩⟩)
    ⟨fun i j h => ℓ.1.injective (congrArg Subtype.val h), fun v => by
      obtain ⟨i, hi⟩ := (ℓ.2 v.1).1 v.2
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun e := ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun v =>
    ⟨fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩, by
      rintro ⟨i, rfl⟩
      exact (e i).2⟩⟩
  left_inv ℓ := by
    ext i
    rfl
  right_inv e := by
    ext i
    rfl

private theorem leafCount_eq_natCard {V : Type*} [Fintype V] (G : Digraph V) :
    leafCount G = Nat.card {v // outDegree G v = 0} := by
  classical
  rw [leafCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext v
  rw [Digraph.mem_leaves, Finset.mem_filter, outDegree, Nat.card_eq_zero,
    or_iff_left (not_infinite_iff_finite.2 inferInstance), isEmpty_subtype]
  simp

private theorem card_presentation_eq_countWith (h : 0 < n + k) :
    Nat.card (LeafLabelledPresentation n k) = countWith (2 * (n + k) - 1) k * n ! := by
  classical
  let e : LeafLabelledPresentation n k ≃
      Σ G : {G : Digraph (Vertices n k) //
        IsTreeChild (2 * (n + k) - 1) G ∧ reticulationCount G = k},
        {ℓ : Fin n ↪ Vertices n k // ∀ v, outDegree G.1 v = 0 ↔ ∃ i, ℓ i = v} :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.1, p.2.2.1⟩, ⟨p.1.2, p.2.2.2⟩⟩
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2.1, x.1.2.2, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma, countWith, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.sum_const_nat fun G _ => ?_
  have hleaf : Nat.card {v // outDegree G.1 v = 0} = n := by
    have h1 := two_mul_leafCount_add_reticulationCount G.2.1
    rw [G.2.2] at h1
    rw [← leafCount_eq_natCard]
    omega
  rw [Nat.card_eq_fintype_card] at hleaf
  rw [Nat.card_congr (labellingEquiv _), Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivFinOfCardEq hleaf).symm, Fintype.card_fin]

end Presentations

/-- **The reduction to leaf-labelled networks.** -/
private theorem nodeLabelledCount_eq_sum_leafLabelledCount {N : ℕ} (hN : Odd N) :
    (nodeLabelledCount N : ℝ) =
      ∑ n ∈ Finset.Icc ((N + 6) / 4) ((N + 1) / 2), (N.factorial : ℝ) / (n.factorial : ℝ) *
        (leafLabelledCount n ((N + 1) / 2 - n) : ℝ) := by
  obtain ⟨m, rfl⟩ := hN
  rw [nodeLabelledCount_eq_sum, Nat.cast_sum]
  refine Finset.sum_nbij' (fun k => m + 1 - k) (fun n => m + 1 - n) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    have h1 : (2 * m + 1 + 1) / 2 - (m + 1 - k) = k := by omega
    have h2 : 2 * (m + 1 - k + k) - 1 = 2 * m + 1 := by omega
    have h3 := (card_presentation (n := m + 1 - k) (k := k)).symm.trans
      (card_presentation_eq_countWith (by omega))
    rw [h2] at h3
    have h4 : ((m + 1 - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [h1, div_mul_eq_mul_div, eq_div_iff h4]
    exact_mod_cast h3.symm

end Reduction

/-! ### The upper bound -/

section Upper

open WantedExt.Biology.TreeChildNetworkGrowthWanted
open scoped Nat

private theorem growthScale_eq {N : ℕ} (hN : 0 < N) : growthScale N =
    ((N : ℝ) / Real.exp 1) ^ N * (3 * (N : ℝ) / Real.exp 1) ^ ((N : ℝ) / 4) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [growthScale, ← Real.rpow_natCast ((N : ℝ) / Real.exp 1) N]
  have h1 : Real.exp 5 = Real.exp 1 ^ (5 : ℝ) := by rw [← Real.exp_mul]; norm_num
  rw [h1, Real.div_rpow (by norm_num) (by positivity), Real.div_rpow hN'.le he.le,
    Real.div_rpow (by positivity) he.le, Real.mul_rpow (by norm_num) hN'.le,
    ← Real.rpow_mul he.le, show 5 * (N : ℝ) / 4 = N + N / 4 by ring, Real.rpow_add hN',
    show (5 : ℝ) * (N / 4) = N + N / 4 by ring, Real.rpow_add he]
  field_simp

private theorem countWith_eq (k l : ℕ) : (countWith (4 * k + 2 * l + 1) k : ℝ) =
    (4 * k + 2 * l + 1)! * closed k l (k + l) / 2 ^ l := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact_mod_cast two_pow_mul_countWith k l

private theorem factorial_le (n : ℕ) :
    (n ! : ℝ) ≤ Real.exp 1 * √(n + 1) * (n / Real.exp 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h1 := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h1
    rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h1
    refine h1.trans ?_
    have h2 : Real.exp 1 / √2 *
        (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) =
        Real.exp 1 * √((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
      rw [Real.sqrt_mul (by norm_num)]
      field_simp
    rw [h2]
    gcongr
    linarith

/-- The arithmetic-geometric mean inequality for an arithmetic progression. -/
private theorem two_pow_mul_choose_le (k l : ℕ) :
    (2 : ℝ) ^ l * (3 * k + l).choose l ≤ (6 * k + l + 1) ^ l / l ! := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : (l ! * (3 * k + l).choose l : ℝ) = ∏ i ∈ Finset.range l, (3 * k + i + 1 : ℝ) := by
    have h2 := Nat.ascFactorial_eq_factorial_mul_choose (3 * k) l
    rw [Nat.ascFactorial_eq_prod_range] at h2
    have h3 : ((l ! * (3 * k + l).choose l : ℕ) : ℝ) =
        ((∏ i ∈ Finset.range l, (3 * k + 1 + i) : ℕ) : ℝ) := by rw [h2]
    push_cast at h3
    rw [h3]
    exact Finset.prod_congr rfl fun i _ => by ring
  have h4 : (2 : ℝ) ^ l * (3 * k + l).choose l * l ! =
      ∏ i ∈ Finset.range l, (6 * k + 2 * i + 2 : ℝ) := by
    calc (2 : ℝ) ^ l * (3 * k + l).choose l * l ! = 2 ^ l * (l ! * (3 * k + l).choose l) := by ring
      _ = ∏ i ∈ Finset.range l, (2 * (3 * k + i + 1) : ℝ) := by
          rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = _ := Finset.prod_congr rfl fun i _ => by ring
  rw [h4]
  have h5 : (∏ i ∈ Finset.range l, (6 * k + 2 * i + 2 : ℝ)) ^ 2 ≤
      ((6 * k + l + 1 : ℝ) ^ l) ^ 2 := by
    have h6 := Finset.prod_range_reflect (fun i : ℕ => (6 * k + 2 * i + 2 : ℝ)) l
    rw [sq]
    nth_rewrite 1 [← h6]
    rw [← Finset.prod_mul_distrib, ← pow_mul, mul_comm l 2, pow_mul]
    calc _ ≤ ∏ _i ∈ Finset.range l, ((6 * k + l + 1 : ℝ) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          nlinarith [sq_nonneg ((l : ℝ) - 1 - 2 * i)]
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  exact (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun i _ => by positivity) (by positivity)
    two_ne_zero).1 h5

/-- The dominant factor of the terms with `k` reticulations. -/
private theorem dominant_le (k l : ℕ) :
    (12 * k / Real.exp 1 : ℝ) ^ k * (6 * k + l + 1) ^ l ≤
      (3 * ((4 * k + 2 * l + 1 : ℕ) : ℝ) / Real.exp 1) ^ (((4 * k + 2 * l + 1 : ℕ) : ℝ) / 4) *
        (√(3 * ((4 * k + 2 * l + 1 : ℕ) : ℝ)) / 2) ^ l := by
  set N : ℝ := ((4 * k + 2 * l + 1 : ℕ) : ℝ) with hN
  have hN' : N = 4 * k + 2 * l + 1 := by rw [hN]; push_cast; ring
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hl0 : (0 : ℝ) ≤ l := l.cast_nonneg
  have hNpos : 0 < N := by rw [hN']; positivity
  have hN1 : 1 ≤ N := by rw [hN']; linarith
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hlog3N : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hR : 0 < (3 * N / Real.exp 1) ^ (N / 4) * (√(3 * N) / 2) ^ l := by positivity
  -- the logarithm of the right-hand side
  have hlogR : Real.log ((3 * N / Real.exp 1) ^ (N / 4) * (√(3 * N) / 2) ^ l) =
      N / 4 * (Real.log (3 * N) - 1) + l * (Real.log (3 * N) / 2 - Real.log 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_pow, Real.log_div (by positivity) he.ne', Real.log_exp,
      Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by positivity)]
  have hX : (0 : ℝ) < 6 * k + l + 1 := by positivity
  -- the bound of the second factor
  have hsecond : l * Real.log (6 * k + l + 1) ≤
      l * (Real.log (3 * N) - Real.log 2) - l * ((4 * l + 1) / (3 * N)) := by
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hl0
    have h1 := Real.log_le_sub_one_of_pos (x := (6 * k + l + 1) * 2 / (3 * N)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hX.ne' two_ne_zero] at h1
    have h2 : (6 * k + l + 1) * 2 / (3 * N) - 1 = -((4 * l + 1) / (3 * N)) := by
      rw [hN']
      field_simp
      ring
    linarith
  -- the bound of the first factor
  have hfirst : 0 < (12 * k / Real.exp 1 : ℝ) ^ k ∧ Real.log ((12 * k / Real.exp 1 : ℝ) ^ k) ≤
      k * (Real.log (3 * N) - 1) - 2 * k * (2 * l + 1) / (8 * k + 2 * l + 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
      refine ⟨by positivity, ?_⟩
      have h1 := Real.le_log_one_add_of_nonneg (x := (2 * l + 1) / (4 * k)) (by positivity)
      have h2 : 1 + (2 * l + 1) / (4 * k) = 3 * N / (12 * k) := by
        rw [hN']
        field_simp
        ring
      have h3 : 2 * ((2 * l + 1) / (4 * k)) / ((2 * l + 1) / (4 * k) + 2) =
          2 * (2 * l + 1) / (8 * k + 2 * l + 1 : ℝ) := by
        field_simp
        ring
      rw [h2, h3, Real.log_div (by positivity) (by positivity)] at h1
      rw [Real.log_pow, Real.log_div (by positivity) he.ne', Real.log_exp]
      have h4 := mul_le_mul_of_nonneg_left h1 hk0
      calc (k : ℝ) * (Real.log (12 * k) - 1) = k * (Real.log (3 * N) - 1) -
            k * (Real.log (3 * N) - Real.log (12 * k)) := by ring
        _ ≤ k * (Real.log (3 * N) - 1) - k * (2 * (2 * l + 1) / (8 * k + 2 * l + 1)) := by
            linarith
        _ = _ := by ring
  have hsum : (l : ℝ) / 2 ≤ 2 * k * (2 * l + 1) / (8 * k + 2 * l + 1) +
      l * ((4 * l + 1) / (3 * N)) := by
    have h1 : 0 ≤ (l : ℝ) * (2 * l + 1) * (2 * l - 1) := by
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp
      · have : (1 : ℝ) ≤ l := Nat.one_le_cast.2 hl
        exact mul_nonneg (by positivity) (by linarith)
    rw [← sub_nonneg]
    have h2 : 2 * k * (2 * l + 1) / (8 * k + 2 * l + 1) + l * ((4 * l + 1) / (3 * N)) -
        (l : ℝ) / 2 =
        (48 * k ^ 2 + k * (40 * l ^ 2 + 28 * l + 12) + l * (2 * l + 1) * (2 * l - 1)) /
          (6 * (8 * k + 2 * l + 1) * (4 * k + 2 * l + 1)) := by
      rw [hN']
      field_simp
      ring
    rw [h2]
    positivity
  rw [← Real.log_le_log_iff (mul_pos hfirst.1 (by positivity)) hR, hlogR,
    Real.log_mul hfirst.1.ne' (by positivity), Real.log_pow (6 * k + l + 1 : ℝ) l]
  have h5 : N / 4 = k + l / 2 + 1 / 4 := by rw [hN']; ring
  rw [h5]
  linarith [hfirst.2]

/-- The terms with `k` reticulations. -/
private theorem countWith_le (k l : ℕ) : (countWith (4 * k + 2 * l + 1) k : ℝ) ≤
    Real.exp 1 ^ 2 * (((4 * k + 2 * l + 1 : ℕ) : ℝ) + 1) * growthScale (4 * k + 2 * l + 1) *
      ((√(3 * ((4 * k + 2 * l + 1 : ℕ) : ℝ)) / 2) ^ l / l !) := by
  set N := 4 * k + 2 * l + 1 with hN
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h1 : (closed k l (k + l) : ℝ) ≤ 4 ^ (k + l) * (3 ^ k * k ! * (3 * k + l).choose l) := by
    exact_mod_cast closed_le k l
  have h2 : (closed k l (k + l) : ℝ) / 2 ^ l ≤
      12 ^ k * k ! * ((6 * k + l + 1) ^ l / l !) := by
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    calc (4 : ℝ) ^ (k + l) * (3 ^ k * k ! * (3 * k + l).choose l)
        = 12 ^ k * k ! * (2 ^ l * (3 * k + l).choose l) * 2 ^ l := by
          rw [pow_add, show (12 : ℝ) = 4 * 3 by norm_num, mul_pow,
            show (4 : ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
          ring
      _ ≤ _ := by
          gcongr
          exact two_pow_mul_choose_le k l
  have h3 : (12 : ℝ) ^ k * k ! ≤ Real.exp 1 * √(k + 1) * (12 * k / Real.exp 1) ^ k := by
    calc (12 : ℝ) ^ k * k ! ≤ 12 ^ k * (Real.exp 1 * √(k + 1) * (k / Real.exp 1) ^ k) := by
          gcongr
          exact factorial_le k
      _ = _ := by
          rw [mul_div_assoc 12, mul_pow]
          ring
  have h4 : √((N : ℝ) + 1) * √((k : ℝ) + 1) ≤ N + 1 := by
    have : √((k : ℝ) + 1) ≤ √((N : ℝ) + 1) := by
      gcongr
      omega
    calc _ ≤ √((N : ℝ) + 1) * √((N : ℝ) + 1) := by gcongr
      _ = _ := Real.mul_self_sqrt (by positivity)
  have h5 := dominant_le k l
  rw [← hN] at h5
  rw [countWith_eq, ← hN, mul_div_assoc, growthScale_eq (by omega)]
  calc (N ! : ℝ) * (closed k l (k + l) / 2 ^ l)
      ≤ (Real.exp 1 * √((N : ℝ) + 1) * (N / Real.exp 1) ^ N) *
          (Real.exp 1 * √(k + 1) * (12 * k / Real.exp 1) ^ k * ((6 * k + l + 1) ^ l / l !)) := by
        gcongr
        · exact factorial_le N
        · exact h2.trans (by gcongr)
    _ = Real.exp 1 ^ 2 * (√((N : ℝ) + 1) * √((k : ℝ) + 1)) * (N / Real.exp 1) ^ N *
          ((12 * k / Real.exp 1) ^ k * (6 * k + l + 1) ^ l) / l ! := by ring
    _ ≤ Real.exp 1 ^ 2 * ((N : ℝ) + 1) * (N / Real.exp 1) ^ N *
          ((3 * (N : ℝ) / Real.exp 1) ^ ((N : ℝ) / 4) * (√(3 * (N : ℝ)) / 2) ^ l) / l ! := by
        gcongr
    _ = _ := by ring

/-- **The upper bound for the number of labelled tree-child networks.** -/
private theorem nodeLabelledCount_le (m : ℕ) : (nodeLabelledCount (2 * m + 1) : ℝ) ≤
    2 * Real.exp 1 ^ 2 * (((2 * m + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (√(3 * ((2 * m + 1 : ℕ) : ℝ)) / 2) * growthScale (2 * m + 1)) := by
  set N := 2 * m + 1 with hN
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hg : 0 ≤ growthScale N := by rw [growthScale]; positivity
  have h1 : ∀ k ∈ Finset.range (m / 2 + 1), (countWith N k : ℝ) ≤
      Real.exp 1 ^ 2 * ((N : ℝ) + 1) * growthScale N *
        ((√(3 * (N : ℝ)) / 2) ^ (m - 2 * k) / (m - 2 * k)!) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h2 := countWith_le k (m - 2 * k)
    rwa [show 4 * k + 2 * (m - 2 * k) + 1 = N by omega] at h2
  have h3 : ∑ k ∈ Finset.range (m / 2 + 1), (√(3 * (N : ℝ)) / 2) ^ (m - 2 * k) / (m - 2 * k)! ≤
      Real.exp (√(3 * (N : ℝ)) / 2) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity) (m + 1))
    rw [← Finset.sum_image (f := fun i => (√(3 * (N : ℝ)) / 2) ^ i / (i ! : ℝ))
      (g := fun k => m - 2 * k)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨k, hk, rfl⟩ := hi
      rw [Finset.mem_range] at hk ⊢
      omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hab
      omega
  rw [nodeLabelledCount_eq_sum, Nat.cast_sum]
  calc _ ≤ ∑ k ∈ Finset.range (m / 2 + 1), Real.exp 1 ^ 2 * ((N : ℝ) + 1) * growthScale N *
        ((√(3 * (N : ℝ)) / 2) ^ (m - 2 * k) / (m - 2 * k)!) := Finset.sum_le_sum h1
    _ = Real.exp 1 ^ 2 * ((N : ℝ) + 1) * growthScale N *
        ∑ k ∈ Finset.range (m / 2 + 1), (√(3 * (N : ℝ)) / 2) ^ (m - 2 * k) / (m - 2 * k)! := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp 1 ^ 2 * (2 * (N : ℝ) ^ 2) * growthScale N * Real.exp (√(3 * (N : ℝ)) / 2) := by
        gcongr
        nlinarith
    _ = _ := by ring

end Upper

/-! ### The lower bound -/

section Lower

open WantedExt.Biology.TreeChildNetworkGrowthWanted
open Filter Asymptotics
open scoped Nat Topology

private theorem pow_div_exp_le_factorial (n : ℕ) : ((n : ℝ) / Real.exp 1) ^ n ≤ n ! := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine le_trans ?_ (Stirling.le_factorial_stirling n)
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [Real.one_le_sqrt]
    nlinarith [Real.pi_gt_three]

private theorem dominant_ge {k : ℕ} (l : ℕ) (hk : 0 < k) :
    (3 * ((4 * k + 2 * l + 1 : ℕ) : ℝ) / Real.exp 1) ^ (((4 * k + 2 * l + 1 : ℕ) : ℝ) / 4) *
        (2 * k / √(3 * ((4 * k + 2 * l + 1 : ℕ) : ℝ))) ^ l ≤
      3 * ((4 * k + 2 * l + 1 : ℕ) : ℝ) * ((12 * k / Real.exp 1 : ℝ) ^ k * (2 * k) ^ l) := by
  set N : ℝ := ((4 * k + 2 * l + 1 : ℕ) : ℝ) with hN
  have hN' : N = 4 * k + 2 * l + 1 := by rw [hN]; push_cast; ring
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hl0 : (0 : ℝ) ≤ l := l.cast_nonneg
  have hNpos : 0 < N := by rw [hN']; positivity
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hlog3N : 0 ≤ Real.log (3 * N) := Real.log_nonneg (by rw [hN']; linarith)
  have h1 := Real.log_le_sub_one_of_pos (x := 3 * N / (12 * k)) (by positivity)
  have h2 : 3 * N / (12 * k) - 1 = (2 * l + 1) / (4 * k) := by
    rw [hN']
    field_simp
    ring
  rw [h2, Real.log_div (by positivity) (by positivity)] at h1
  have h3 : k * (Real.log (3 * N) - Real.log (12 * k)) ≤ (2 * l + 1) / 4 := by
    calc _ ≤ k * ((2 * l + 1) / (4 * k) : ℝ) := mul_le_mul_of_nonneg_left h1 hk0.le
      _ = _ := by field_simp
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_pow, Real.log_div (by positivity) he.ne', Real.log_exp,
    Real.log_div (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul (x := 3 * N) (by positivity) (by positivity),
    Real.log_mul (x := (12 * k / Real.exp 1 : ℝ) ^ k) (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_div (x := 12 * k) (by positivity) he.ne', Real.log_exp]
  have h5 : N / 4 = k + l / 2 + 1 / 4 := by rw [hN']; ring
  rw [h5]
  nlinarith

/-- The strip factor of the lower bound. -/
private theorem exp_le_strip {L : ℕ} (hL : 1 ≤ L) (q : ℕ) :
    Real.exp (-(20 * q / (L : ℝ) ^ 2 + L)) ≤
      Real.cos (Real.pi / (L + 2)) ^ (2 * q) * Real.sin (Real.pi / (L + 2)) := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hL0 : (0 : ℝ) < L := by linarith
  set θ := Real.pi / (L + 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ Real.pi / 3 := by
    rw [hθ]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hcos : 1 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos]) hθ1
  have hθ2 : θ ^ 2 ≤ 10 / (L : ℝ) ^ 2 := by
    rw [hθ, div_pow]
    have h1 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    gcongr
    linarith
  have h1 : Real.exp (-θ ^ 2) ≤ Real.cos θ := by
    rw [← Real.le_log_iff_exp_le (by linarith)]
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith))
    have h2 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h3 : (Real.cos θ)⁻¹ * Real.cos θ = 1 := inv_mul_cancel₀ (by linarith)
    have h4 : 0 < (Real.cos θ)⁻¹ := inv_pos.2 (by linarith)
    have h5 : (Real.cos θ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    nlinarith
  have h2 : Real.exp (-(20 * q / (L : ℝ) ^ 2)) ≤ Real.cos θ ^ (2 * q) := by
    calc Real.exp (-(20 * q / (L : ℝ) ^ 2)) ≤ Real.exp (-θ ^ 2) ^ (2 * q) := by
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          push_cast
          have : (0 : ℝ) ≤ q := q.cast_nonneg
          calc -(20 * q / (L : ℝ) ^ 2) = 2 * q * -(10 / (L : ℝ) ^ 2) := by ring
            _ ≤ 2 * q * -θ ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  have h3 : Real.exp (-(L : ℝ)) ≤ Real.sin θ := by
    refine le_trans ?_ (Real.mul_le_sin hθ0.le (by linarith [Real.pi_pos]))
    have h4 : 2 / Real.pi * θ = 2 / (L + 2) := by
      rw [hθ]
      field_simp
    rw [h4, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith [Real.add_one_le_exp (L : ℝ)]
  rw [neg_add, Real.exp_add]
  exact mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)

/-- The terms with `k` reticulations. -/
private theorem le_countWith {k l L : ℕ} (hL : 1 ≤ L) (hLk : L ≤ k)
    (hl : Real.exp 1 * l * √(3 * ((4 * k + 2 * l + 1 : ℕ) : ℝ)) ≤ 2 * k) :
    growthScale (4 * k + 2 * l + 1) * Real.exp (l - (10 * ((4 * k + 2 * l + 1 : ℕ) : ℝ) / L ^ 2 +
      L + L * Real.log (2 * ((4 * k + 2 * l + 1 : ℕ) : ℝ)) +
        Real.log (3 * ((4 * k + 2 * l + 1 : ℕ) : ℝ)))) ≤ countWith (4 * k + 2 * l + 1) k := by
  have hk : 0 < k := by omega
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hdom := dominant_ge l hk
  have hcount := countWith_eq k l
  have hscale := growthScale_eq (N := 4 * k + 2 * l + 1) (by omega)
  have hNk : 6 * (k : ℝ) ≤ 2 * ((4 * k + 2 * l + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [l.cast_nonneg (α := ℝ)]
  have hNq : 20 * ((k + l : ℕ) : ℝ) ≤ 10 * ((4 * k + 2 * l + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hN0 : (0 : ℝ) < ((4 * k + 2 * l + 1 : ℕ) : ℝ) := by positivity
  generalize 4 * k + 2 * l + 1 = N at *
  set c := Real.cos (Real.pi / (L + 2)) with hc
  set s := Real.sin (Real.pi / (L + 2)) with hs
  have hθ0 : 0 < Real.pi / ((L : ℝ) + 2) := by positivity
  have hθ1 : Real.pi / ((L : ℝ) + 2) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcs : 0 < c ^ (2 * (k + l)) * s := by positivity
  -- the count of explorations
  have h1 : (4 : ℝ) ^ (k + l) * (c ^ (2 * (k + l)) * s) * (k ^ l * (3 ^ k * k !)) ≤
      closed k l (k + l) * ((6 * k) ^ L * l !) := by
    have hA : (2 * c) ^ (2 * (k + l)) ≤ (2 * c) ^ (2 * (k + l) - L) * 2 ^ L := by
      calc (2 * c) ^ (2 * (k + l)) = (2 * c) ^ (2 * (k + l) - L) * (2 * c) ^ L := by
            rw [← pow_add]
            congr 1
            omega
        _ ≤ _ := by
            gcongr
            linarith [Real.cos_le_one (Real.pi / ((L : ℝ) + 2))]
    have hB : (3 : ℝ) ^ k * k ! ≤ 3 ^ (k - L) * (k - L)! * (3 * k) ^ L := by
      have h2 : k ! ≤ (k - L)! * k ^ L := by
        rw [← Nat.factorial_mul_descFactorial hLk]
        exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
      have h3 : (k ! : ℝ) ≤ (k - L)! * k ^ L := by exact_mod_cast h2
      calc (3 : ℝ) ^ k * k ! ≤ 3 ^ k * ((k - L)! * k ^ L) := by gcongr
        _ = 3 ^ (k - L) * 3 ^ L * ((k - L)! * k ^ L) := by
            rw [← pow_add]
            congr 3
            omega
        _ = _ := by rw [mul_pow]; ring
    have hC : (k : ℝ) ^ l ≤ (k + l).choose k * l ! := by
      have h2 := Nat.pow_le_choose (α := ℝ) l (k + l)
      rw [div_le_iff₀ (by positivity)] at h2
      have h3 : (k + l).choose l = (k + l).choose k := (Nat.choose_symm_add).symm
      rw [h3] at h2
      refine le_trans ?_ h2
      gcongr
      omega
    calc (4 : ℝ) ^ (k + l) * (c ^ (2 * (k + l)) * s) * (k ^ l * (3 ^ k * k !))
        = (2 * c) ^ (2 * (k + l)) * s * k ^ l * (3 ^ k * k !) := by
          rw [mul_pow 2 c, pow_mul 2 2, show (2 : ℝ) ^ 2 = 4 by norm_num]
          ring
      _ ≤ ((2 * c) ^ (2 * (k + l) - L) * 2 ^ L) * s * ((k + l).choose k * l !) *
            (3 ^ (k - L) * (k - L)! * (3 * k) ^ L) := by gcongr
      _ = (2 * c) ^ (2 * (k + l) - L) * s * ((k + l).choose k * (3 ^ (k - L) * (k - L)!)) *
            ((6 * k) ^ L * l !) := by
          rw [show (6 * k : ℝ) = 2 * (3 * k) by ring, mul_pow 2 (3 * k : ℝ)]
          ring
      _ ≤ _ := by
          gcongr
          exact le_closed hL hLk
  -- the terms with `k` reticulations
  have h2 : (N ! : ℝ) * (12 ^ k * k ! * (2 * k) ^ l) * (c ^ (2 * (k + l)) * s) ≤
      countWith N k * ((6 * k) ^ L * l !) := by
    rw [hcount, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (N ! : ℝ) * (12 ^ k * k ! * (2 * k) ^ l) * (c ^ (2 * (k + l)) * s) * 2 ^ l
        = N ! * (4 ^ (k + l) * (c ^ (2 * (k + l)) * s) * (k ^ l * (3 ^ k * k !))) := by
          rw [pow_add 4, show (12 : ℝ) = 4 * 3 by norm_num, mul_pow 4 3, mul_pow 2 (k : ℝ),
            show (4 : ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
          ring
      _ ≤ N ! * (closed k l (k + l) * ((6 * k) ^ L * l !)) := by gcongr
      _ = _ := by ring
  -- the dominant factor
  have h3 : ((N : ℝ) / Real.exp 1) ^ N * ((12 * k / Real.exp 1) ^ k * (2 * k) ^ l) ≤
      N ! * (12 ^ k * k ! * (2 * k) ^ l) := by
    gcongr
    · exact pow_div_exp_le_factorial N
    · calc (12 * k / Real.exp 1 : ℝ) ^ k = 12 ^ k * (k / Real.exp 1) ^ k := by
            rw [mul_div_assoc, mul_pow]
        _ ≤ _ := by
            gcongr
            exact pow_div_exp_le_factorial k
  have h4 : Real.exp l * l ! ≤ (2 * k / √(3 * (N : ℝ))) ^ l := by
    calc Real.exp l * l ! ≤ Real.exp 1 ^ l * (l : ℝ) ^ l := by
          rw [← Real.exp_nat_mul, mul_one]
          gcongr
          exact_mod_cast Nat.factorial_le_pow l
      _ = (Real.exp 1 * l) ^ l := by rw [mul_pow]
      _ ≤ _ := by
          gcongr
          rw [le_div_iff₀ (by positivity)]
          exact hl
  have h5 : growthScale N * (Real.exp l * l !) * (c ^ (2 * (k + l)) * s) ≤
      3 * N * (countWith N k * ((6 * k) ^ L * l !)) := by
    calc growthScale N * (Real.exp l * l !) * (c ^ (2 * (k + l)) * s)
        ≤ growthScale N * (2 * k / √(3 * (N : ℝ))) ^ l * (c ^ (2 * (k + l)) * s) := by
          have : 0 ≤ growthScale N := by rw [growthScale]; positivity
          gcongr
      _ = ((N : ℝ) / Real.exp 1) ^ N * ((3 * (N : ℝ) / Real.exp 1) ^ ((N : ℝ) / 4) *
            (2 * k / √(3 * (N : ℝ))) ^ l) * (c ^ (2 * (k + l)) * s) := by
          rw [hscale]
          ring
      _ ≤ ((N : ℝ) / Real.exp 1) ^ N * (3 * N * ((12 * k / Real.exp 1 : ℝ) ^ k * (2 * k) ^ l)) *
            (c ^ (2 * (k + l)) * s) := by gcongr
      _ = 3 * N * (((N : ℝ) / Real.exp 1) ^ N * ((12 * k / Real.exp 1) ^ k * (2 * k) ^ l) *
            (c ^ (2 * (k + l)) * s)) := by ring
      _ ≤ 3 * N * (N ! * (12 ^ k * k ! * (2 * k) ^ l) * (c ^ (2 * (k + l)) * s)) := by gcongr
      _ ≤ _ := by gcongr
  have h6 : growthScale N * Real.exp l * (c ^ (2 * (k + l)) * s) ≤
      countWith N k * (3 * N * (2 * N) ^ L) := by
    have hl0 : (0 : ℝ) < l ! := by positivity
    refine le_of_mul_le_mul_right ?_ hl0
    calc _ = growthScale N * (Real.exp l * l !) * (c ^ (2 * (k + l)) * s) := by ring
      _ ≤ _ := h5
      _ ≤ 3 * N * (countWith N k * ((2 * N) ^ L * l !)) := by gcongr
      _ = _ := by ring
  have h7 := exp_le_strip hL (k + l)
  rw [← hc, ← hs] at h7
  have h8 : Real.exp (-(10 * (N : ℝ) / L ^ 2 + L)) ≤ c ^ (2 * (k + l)) * s := by
    refine le_trans (Real.exp_le_exp.2 ?_) h7
    rw [neg_le_neg_iff]
    gcongr
  have h9 : (3 * N * (2 * N) ^ L : ℝ) =
      Real.exp (L * Real.log (2 * N) + Real.log (3 * N)) := by
    rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by positivity)]
    ring
  have h10 : 0 ≤ growthScale N := by rw [growthScale]; positivity
  have h11 : growthScale N * Real.exp l * Real.exp (-(10 * (N : ℝ) / L ^ 2 + L)) ≤
      countWith N k * Real.exp (L * Real.log (2 * N) + Real.log (3 * N)) := by
    rw [← h9]
    exact le_trans (by gcongr) h6
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (L * Real.log (2 * N) + Real.log (3 * N)))
  refine le_trans (le_of_eq ?_) h11
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private theorem isLittleO_rpow_of_lt {p q : ℝ} (h : p < q) :
    (fun x : ℝ => x ^ p) =o[atTop] fun x => x ^ q := by
  refine (isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx hx'
    exact absurd hx' (Real.rpow_pos_of_pos hx _).ne'
  · refine (tendsto_rpow_neg_atTop (sub_pos.2 h)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_sub hx, neg_sub]

/-- The lower-order terms are negligible. -/
private theorem eventually_error_le : ∀ᶠ x : ℝ in atTop,
    2 + 10 * x ^ (1 / 3 : ℝ) + (x ^ (1 / 3 : ℝ) + 1) +
      (x ^ (1 / 3 : ℝ) + 1) * Real.log (2 * x) + Real.log (3 * x) ≤ x ^ (1 / 2 : ℝ) / 24 := by
  have hcbrt : (fun x : ℝ => x ^ (1 / 3 : ℝ)) =o[atTop] fun x => x ^ (1 / 2 : ℝ) :=
    isLittleO_rpow_of_lt (by norm_num)
  have hconst : ∀ c : ℝ, (fun _ : ℝ => c) =o[atTop] fun x : ℝ => x ^ (1 / 2 : ℝ) := fun c =>
    isLittleO_const_left.2
      (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by norm_num))))
  have hlog : ∀ c : ℝ, 0 < c → (fun x : ℝ => Real.log (c * x)) =o[atTop]
      fun x => x ^ (1 / 6 : ℝ) := by
    intro c hc
    have h1 : (fun x : ℝ => Real.log c + Real.log x) =o[atTop] fun x => x ^ (1 / 6 : ℝ) :=
      (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
        (tendsto_rpow_atTop (by norm_num))))).add (isLittleO_log_rpow_atTop (by norm_num))
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.log_mul hc.ne' hx.ne']
  have hlog' : ∀ c : ℝ, 0 < c → (fun x : ℝ => Real.log (c * x)) =o[atTop]
      fun x => x ^ (1 / 2 : ℝ) := fun c hc =>
    (hlog c hc).trans (isLittleO_rpow_of_lt (by norm_num))
  have hmul : (fun x : ℝ => x ^ (1 / 3 : ℝ) * Real.log (2 * x)) =o[atTop]
      fun x => x ^ (1 / 2 : ℝ) := by
    refine ((isBigO_refl (fun x : ℝ => x ^ (1 / 3 : ℝ)) atTop).mul_isLittleO
      (hlog 2 two_pos)).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_add hx]
    norm_num
  have hall : (fun x : ℝ => 2 + 10 * x ^ (1 / 3 : ℝ) + (x ^ (1 / 3 : ℝ) + 1) +
      (x ^ (1 / 3 : ℝ) + 1) * Real.log (2 * x) + Real.log (3 * x)) =o[atTop]
      fun x => x ^ (1 / 2 : ℝ) := by
    refine ((((hconst 2).add (hcbrt.const_mul_left 10)).add (hcbrt.add (hconst 1))).add
      ((hmul.add (hlog' 2 two_pos)).congr_left fun x => ?_)).add (hlog' 3 three_pos)
    ring
  filter_upwards [hall.def (c := 1 / 24) (by norm_num), eventually_gt_atTop 0] with x hx hx0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le (1 / 2 : ℝ))] at hx
  refine (le_abs_self _).trans (hx.trans (le_of_eq ?_))
  ring

/-- **The lower bound for the number of labelled tree-child networks.** -/
private theorem eventually_le_nodeLabelledCount : ∀ᶠ m : ℕ in atTop,
    growthScale (2 * m + 1) * Real.exp (√((2 * m + 1 : ℕ) : ℝ) / 24) ≤
      nodeLabelledCount (2 * m + 1) := by
  have hN : Tendsto (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id)
  filter_upwards [hN.eventually eventually_error_le, hN.eventually (eventually_ge_atTop 10000)]
    with m herr hlarge
  obtain ⟨N, hNm⟩ : ∃ N, N = 2 * m + 1 := ⟨_, rfl⟩
  rw [← hNm] at herr hlarge ⊢
  have hN0 : (0 : ℝ) < N := by linarith
  rw [← Real.sqrt_eq_rpow] at herr
  set S := √(N : ℝ) with hS
  have hS2 : S * S = N := Real.mul_self_sqrt hN0.le
  have hS100 : 100 ≤ S := by
    rw [hS]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hNS : 100 * S ≤ N := by
    rw [← hS2]
    exact mul_le_mul_of_nonneg_right hS100 (by linarith)
  -- the height of the strip
  obtain ⟨L, hLdef⟩ : ∃ L, L = ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ := ⟨_, rfl⟩
  have hcbrt1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hcbrtS : (N : ℝ) ^ (1 / 3 : ℝ) ≤ S := by
    rw [hS, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hLge : (N : ℝ) ^ (1 / 3 : ℝ) ≤ L := hLdef ▸ Nat.le_ceil _
  have hLle : (L : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) + 1 := by
    rw [hLdef]
    exact (Nat.ceil_lt_add_one (by linarith)).le
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := hcbrt1.trans hLge
    exact_mod_cast this
  have hL0 : (0 : ℝ) < L := by linarith
  -- the number of further path starts
  obtain ⟨j, hj⟩ : ∃ j, j = ⌊S / 24⌋₊ := ⟨_, rfl⟩
  have hj1 : (j : ℝ) ≤ S / 24 := hj ▸ Nat.floor_le (by positivity)
  have hj2 : S / 24 < j + 1 := hj ▸ Nat.lt_floor_add_one _
  obtain ⟨l, hl⟩ : ∃ l, l = 2 * j + m % 2 := ⟨_, rfl⟩
  have hl1 : (l : ℝ) ≤ S / 12 + 1 := by
    have : l ≤ 2 * j + 1 := by omega
    have : (l : ℝ) ≤ 2 * j + 1 := by exact_mod_cast this
    linarith
  have hl2 : S / 12 - 2 ≤ l := by
    have : 2 * j ≤ l := by omega
    have : (2 * j : ℝ) ≤ l := by exact_mod_cast this
    linarith
  have hNm' : (N : ℝ) = 2 * m + 1 := by rw [hNm]; push_cast; ring
  have hlm : l ≤ m := by
    have : (l : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + l := ⟨(m - l) / 2, by omega⟩
  have hk' : (m : ℝ) = 2 * k + l := by rw [hk]; push_cast; ring
  have hNkl : N = 4 * k + 2 * l + 1 := by omega
  have hLk : L ≤ k := by
    have : (L : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hcond : Real.exp 1 * l * √(3 * (N : ℝ)) ≤ 2 * k := by
    have h3 : √(3 * (N : ℝ)) ≤ 1.7321 * S := by
      rw [Real.sqrt_mul (by norm_num), ← hS]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h4 : Real.exp 1 ≤ 2.7183 := Real.exp_one_lt_d9.le.trans (by norm_num)
    calc Real.exp 1 * l * √(3 * (N : ℝ)) ≤ 2.7183 * (S / 12 + 1) * (1.7321 * S) := by gcongr
      _ = 2.7183 * 1.7321 / 12 * (S * S) + 2.7183 * 1.7321 * S := by ring
      _ ≤ 2 * k := by
          rw [hS2]
          linarith
  have hmain := le_countWith hL1 hLk (l := l) (by rw [← hNkl]; exact hcond)
  rw [← hNkl] at hmain
  have hg : 0 ≤ growthScale N := by rw [growthScale]; positivity
  have hterm : (countWith N k : ℝ) ≤ nodeLabelledCount N := by
    rw [hNm, nodeLabelledCount_eq_sum]
    exact_mod_cast Finset.single_le_sum (f := fun k => countWith (2 * m + 1) k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  refine le_trans ?_ (hmain.trans hterm)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hg
  -- the error terms
  have h1 : 10 * (N : ℝ) / L ^ 2 ≤ 10 * (N : ℝ) ^ (1 / 3 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : (N : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      norm_num
    calc 10 * (N : ℝ) = 10 * (N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
          rw [mul_assoc, ← h2]
      _ ≤ _ := by gcongr
  have h2 : (L : ℝ) * Real.log (2 * N) ≤ ((N : ℝ) ^ (1 / 3 : ℝ) + 1) * Real.log (2 * N) :=
    mul_le_mul_of_nonneg_right hLle (Real.log_nonneg (by linarith))
  linarith

end Lower

/-! ### Growth -/

section Growth

open WantedExt.Biology.TreeChildNetworkGrowthWanted
open Filter Asymptotics
open scoped Nat Topology

private theorem tendsto_odd : Tendsto (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id)

private theorem growthScale_pos (m : ℕ) : 0 < growthScale (2 * m + 1) := by
  rw [growthScale]
  positivity

private theorem lower_isBigO (a : ℝ) :
    (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ) ^ (1 / 12 : ℝ) *
      Real.exp (a * (3 * ((2 * m + 1 : ℕ) : ℝ) / 4) ^ (1 / 3 : ℝ)) *
        growthScale (2 * m + 1)) =O[atTop]
      (fun m : ℕ => (nodeLabelledCount (2 * m + 1) : ℝ)) := by
  have h1 : ∀ᶠ x : ℝ in atTop,
      1 / 12 * Real.log x + a * (3 * x / 4) ^ (1 / 3 : ℝ) ≤ √x / 24 := by
    have h2 : (fun x : ℝ => 1 / 12 * Real.log x + a * (3 / 4 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ))
        =o[atTop] fun x => x ^ (1 / 2 : ℝ) :=
      ((isLittleO_log_rpow_atTop (by norm_num)).const_mul_left _).add
        ((isLittleO_rpow_of_lt (by norm_num)).const_mul_left _)
    filter_upwards [h2.def (c := 1 / 24) (by norm_num), eventually_gt_atTop 0] with x hx hx0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le (1 / 2 : ℝ)), ← Real.sqrt_eq_rpow] at hx
    have h3 := (le_abs_self _).trans hx
    rw [show 3 * x / 4 = 3 / 4 * x by ring, Real.mul_rpow (by norm_num) hx0.le]
    linarith
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_le_nodeLabelledCount, tendsto_odd.eventually h1] with m hm hm'
  have hN : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hg := (growthScale_pos m).le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  refine le_trans ?_ hm
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hg
  rw [Real.rpow_def_of_pos hN, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith

private theorem tendsto_growth : Tendsto (fun m : ℕ =>
    ((nodeLabelledCount (2 * m + 1) : ℝ) /
      ((2 * m + 1 : ℕ) : ℝ) ^ (5 * ((2 * m + 1 : ℕ) : ℝ) / 4)) ^
        (4 / ((2 * m + 1 : ℕ) : ℝ))) atTop (𝓝 (3 / Real.exp 5)) := by
  have hb : (0 : ℝ) < 3 / Real.exp 5 := by positivity
  have hscale : ∀ m : ℕ, growthScale (2 * m + 1) /
      ((2 * m + 1 : ℕ) : ℝ) ^ (5 * ((2 * m + 1 : ℕ) : ℝ) / 4) =
      (3 / Real.exp 5) ^ (((2 * m + 1 : ℕ) : ℝ) / 4) := by
    intro m
    rw [growthScale, mul_div_assoc, div_self (by positivity), mul_one]
  have hroot : ∀ m : ℕ, ((3 / Real.exp 5) ^ (((2 * m + 1 : ℕ) : ℝ) / 4)) ^
      (4 / ((2 * m + 1 : ℕ) : ℝ)) = 3 / Real.exp 5 := by
    intro m
    have hN : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_mul hb.le, div_mul_div_cancel₀ (by norm_num), div_self hN.ne', Real.rpow_one]
  have hC : (0 : ℝ) < 2 * Real.exp 1 ^ 2 := by positivity
  -- the exponent of the upper bound
  have hzero : Tendsto (fun x : ℝ => 4 / x * (Real.log (2 * Real.exp 1 ^ 2) + 2 * Real.log x +
      √(3 * x) / 2)) atTop (𝓝 0) := by
    have h1 : (fun x : ℝ =>
        Real.log (2 * Real.exp 1 ^ 2) + 2 * Real.log x + √3 / 2 * x ^ (1 / 2 : ℝ)) =o[atTop]
        fun x : ℝ => x ^ (1 : ℝ) :=
      ((isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
        (tendsto_rpow_atTop one_pos)))).add
        ((isLittleO_log_rpow_atTop one_pos).const_mul_left _)).add
        ((isLittleO_rpow_of_lt (by norm_num)).const_mul_left _)
    have h2 := h1.tendsto_div_nhds_zero.const_mul 4
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_one, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow x]
    ring
  have hupper : Tendsto (fun m : ℕ => 3 / Real.exp 5 * Real.exp (4 / ((2 * m + 1 : ℕ) : ℝ) *
      (Real.log (2 * Real.exp 1 ^ 2) + 2 * Real.log ((2 * m + 1 : ℕ) : ℝ) +
        √(3 * ((2 * m + 1 : ℕ) : ℝ)) / 2))) atTop (𝓝 (3 / Real.exp 5)) := by
    have := ((Real.continuous_exp.tendsto 0).comp (hzero.comp tendsto_odd)).const_mul
      (3 / Real.exp 5)
    rwa [Real.exp_zero, mul_one] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_le_nodeLabelledCount] with m hm
    have hN : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    rw [← hroot m, ← hscale m]
    have hg := (growthScale_pos m).le
    have : growthScale (2 * m + 1) ≤ nodeLabelledCount (2 * m + 1) :=
      (le_mul_of_one_le_right hg (Real.one_le_exp (by positivity))).trans hm
    gcongr
  · refine Eventually.of_forall fun m => ?_
    have hN : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have hg := (growthScale_pos m).le
    set N : ℝ := ((2 * m + 1 : ℕ) : ℝ) with hNdef
    have h1 : (nodeLabelledCount (2 * m + 1) : ℝ) / N ^ (5 * N / 4) ≤
        Real.exp (Real.log (2 * Real.exp 1 ^ 2) + 2 * Real.log N + √(3 * N) / 2) *
          (3 / Real.exp 5) ^ (N / 4) := by
      rw [← hscale m, ← hNdef, ← mul_div_assoc]
      gcongr
      refine (nodeLabelledCount_le m).trans (le_of_eq ?_)
      rw [Real.exp_add, Real.exp_add, Real.exp_log hC, two_mul (Real.log N), Real.exp_add,
        Real.exp_log hN]
      ring
    calc _ ≤ (Real.exp (Real.log (2 * Real.exp 1 ^ 2) + 2 * Real.log N + √(3 * N) / 2) *
          (3 / Real.exp 5) ^ (N / 4)) ^ (4 / N) := by gcongr
      _ = _ := by
        rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), hroot m, ← Real.exp_mul,
          mul_comm, mul_comm (4 / N)]

end Growth

end Domains.Biology.Phylogenetics.TreeChildNetworkGrowth

namespace WantedExt.Biology.TreeChildNetworkGrowthWanted

open Filter Topology Asymptotics
open Domains.Biology.Phylogenetics.TreeChildNetworkGrowth

-- The hypotheses on `Ai` and `a₁` belong to the statement; the proof does not use them.
set_option linter.unusedVariables false in
/-- Exponential growth of node-labelled tree-child networks, including the reduction to
leaf-labelled counts and the lower and upper refinements. Every tree-child network with `N`
non-root vertices, `n` leaves and `k` reticulations has `2(n + k) = N + 1`, so there is none for
even `N`. Every asymptotic runs through
`N = 2m + 1`. The root has out-degree one, and the networks are finite connected DAGs without
parallel edges. The normalized fourth-root limit is the formulation of
`(3/e^5 + o(1))^(N/4) N^(5N/4)`; it does not assert asymptotic equivalence to `growthScale`.
The natural-number quotient `(N + 6) / 4` is `ceil((N + 3) / 4)` in the reduction formula.

The Airy function `Ai` is specified by `Ai''(x) = x Ai(x)` and its standard initial values
`Ai(0) = 1/(3^(2/3) Γ(2/3))`, `Ai'(0) = -1/(3^(1/3) Γ(1/3))`; these characterize the unique
real Airy solution. `ha₁` says that `a₁` is its largest real zero (approximately `-2.3381`).
The lower bound is expressed as the lower comparison function being big-O of the count.

Sources: Michael Fuchs, Guan-Ru Yu and Louxin Zhang, "On the asymptotic growth of the number
of tree-child networks", European Journal of Combinatorics 93 (2021), 103278,
https://doi.org/10.1016/j.ejc.2020.103278; arXiv:2003.08049,
https://doi.org/10.48550/arXiv.2003.08049, Corollary 1, Lemma 6 and Propositions 6–7.
Airy initial values: NIST Digital Library of Mathematical Functions, §9.2,
https://dlmf.nist.gov/9.2. -/
theorem nodeLabelledCount_growth
    (Ai : ℝ → ℝ)
    (hAi : ∀ x, HasDerivAt Ai (deriv Ai x) x)
    (hAiODE : ∀ x, HasDerivAt (deriv Ai) (x * Ai x) x)
    (hAiZero : Ai 0 = 1 / ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)))
    (hAiDerivZero : deriv Ai 0 = -1 / ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3)))
    (a₁ : ℝ) (ha₁ : IsGreatest {x : ℝ | Ai x = 0} a₁) :
    (∀ (N : ℕ) (G : Digraph (Option (Fin N))), IsTreeChild N G →
      2 * (leafCount G + reticulationCount G) = N + 1) ∧
    (∀ N : ℕ, Even N → nodeLabelledCount N = 0) ∧
    (∀ N : ℕ, Odd N →
      (nodeLabelledCount N : ℝ) =
        ∑ n ∈ Finset.Icc ((N + 6) / 4) ((N + 1) / 2),
          (N.factorial : ℝ) / (n.factorial : ℝ) *
            (leafLabelledCount n ((N + 1) / 2 - n) : ℝ)) ∧
    Tendsto (fun m : ℕ =>
      ((nodeLabelledCount (2 * m + 1) : ℝ) /
        ((2 * m + 1 : ℕ) : ℝ) ^ (5 * ((2 * m + 1 : ℕ) : ℝ) / 4)) ^
          (4 / ((2 * m + 1 : ℕ) : ℝ))) atTop (𝓝 (3 / Real.exp 5)) ∧
    ((fun m : ℕ =>
      ((2 * m + 1 : ℕ) : ℝ) ^ (1 / 12 : ℝ) *
        Real.exp (a₁ * (3 * ((2 * m + 1 : ℕ) : ℝ) / 4) ^ (1 / 3 : ℝ)) *
          growthScale (2 * m + 1)) =O[atTop]
      (fun m : ℕ => (nodeLabelledCount (2 * m + 1) : ℝ))) ∧
    ((fun m : ℕ => (nodeLabelledCount (2 * m + 1) : ℝ)) =O[atTop]
      (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (Real.sqrt (3 * ((2 * m + 1 : ℕ) : ℝ)) / 2) *
          growthScale (2 * m + 1))) := by
  refine ⟨fun N G h => two_mul_leafCount_add_reticulationCount h,
    fun N hN => nodeLabelledCount_eq_zero hN,
    fun N hN => nodeLabelledCount_eq_sum_leafLabelledCount hN, tendsto_growth, lower_isBigO a₁, ?_⟩
  refine IsBigO.of_bound (2 * Real.exp 1 ^ 2) (Eventually.of_forall fun m => ?_)
  have hg : 0 ≤ growthScale (2 * m + 1) := by rw [growthScale]; positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact nodeLabelledCount_le m

end WantedExt.Biology.TreeChildNetworkGrowthWanted

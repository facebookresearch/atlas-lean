/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ContagionThresholdHalf
import Mathlib.Data.Set.Finite.Lattice

/-!
# Progressive and nonprogressive contagion are equivalent

On a locally finite graph and for a threshold `q ≤ 1`, some finite set of initial adopters is
contagious when every vertex updates to its best response in each round exactly when some finite
set is contagious when adopters also keep adopting.

## Main results

* `exists_isBestResponseContagious_iff_exists_isContagious`: the equivalence.

The other public declarations are helpers, each with a `--` comment: `adoptersAfter_mono_left`
and `adoptersAfter_add`, monotonicity in the initial adopters and the composition of rounds of
the progressive dynamics.

## Implementation notes

* **From best-response to progressive contagion.** This is
  `IsBestResponseContagious.isContagious`.
* **From progressive to best-response contagion.** For `q ≤ 0` the best response is to adopt
  everywhere, so the empty set is contagious. For `0 < q ≤ 1`, let `S` be finite and contagious
  under the progressive dynamics, and let `K` be a round by which `S` and all neighbors of its
  members have adopted. The progressive adopters after `K` rounds, isolated vertices removed,
  form a finite set `T`: a vertex with a neighbor adopts only next to an adopter, so these
  vertices lie within distance `K` of `S`. Every member of `T` has adoption as a best response
  against `T` (a member of `S` has all its neighbors in `T`, as `q ≤ 1`, and a later adopter
  had enough adopting neighbors when it adopted), so the best-response rounds from `T` grow and
  agree with the progressive rounds from `T`. These contain, one round later, the progressive
  adopters from `S` after `K` more rounds, as an isolated vertex always adopts.

## References

* Jon Kleinberg, *Cascading Behavior in Networks: Algorithmic and Economic Issues*, in
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, Chapter 24, pp. 613–632 (not read); numbering of the author's
  version posted on J. Kleinberg's page at Cornell University (the version read): §2,
  Theorem 2.1 (p. 4).
* Stephen Morris, *Contagion*, Review of Economic Studies 67(1) (2000), 57–78, as posted on the
  MIT Department of Economics' site (the version read): Appendix, Lemma 2 (p. 75), and §5
  (pp. 67–68).
-/

@[expose] public section

namespace MathlibExt.GameTheory.NetworkCoordination

open Finset

variable {V : Type*} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

-- More initial adopters give at least as many progressive adopters after every round.
theorem adoptersAfter_mono_left (q : ℝ) {S T : Set V} (h : S ⊆ T) (n : ℕ) :
    adoptersAfter G q S n ⊆ adoptersAfter G q T n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Set.union_subset_union ih (bestResponseStep_mono G q ih)

-- Running `m + n` progressive rounds from `S` is running `n` rounds from the adopters after `m`.
theorem adoptersAfter_add (q : ℝ) (S : Set V) (m n : ℕ) :
    adoptersAfter G q S (m + n) = adoptersAfter G q (adoptersAfter G q S m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change progressiveStep G q (adoptersAfter G q S (m + n)) =
      progressiveStep G q (adoptersAfter G q (adoptersAfter G q S m) n)
    rw [ih]

-- A progressive adopter is an initial adopter or adopted as a best response in an earlier round.
private theorem mem_or_exists_of_mem_adoptersAfter (q : ℝ) (S : Set V) {v : V} {n : ℕ}
    (hv : v ∈ adoptersAfter G q S n) :
    v ∈ S ∨ ∃ j < n, v ∈ bestResponseStep G q (adoptersAfter G q S j) := by
  induction n with
  | zero => exact Or.inl hv
  | succ n ih =>
    rcases hv with hv | hv
    · rcases ih hv with h | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, h⟩
    · exact Or.inr ⟨n, Nat.lt_succ_self n, hv⟩

-- An isolated vertex always has adoption as a best response.
private theorem mem_bestResponseStep_of_degree_eq_zero (q : ℝ) (S : Set V) {v : V}
    (hv : G.degree v = 0) : v ∈ bestResponseStep G q S := by
  change q * (G.degree v : ℝ) ≤ neighborAdopters G S v
  rw [hv, Nat.cast_zero, mul_zero]
  exact Nat.cast_nonneg _

-- For `q ≤ 0` every vertex has adoption as a best response.
private theorem mem_bestResponseStep_of_nonpos {q : ℝ} (hq : q ≤ 0) (S : Set V) (v : V) :
    v ∈ bestResponseStep G q S := by
  change q * (G.degree v : ℝ) ≤ neighborAdopters G S v
  exact (mul_nonpos_of_nonpos_of_nonneg hq (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)

-- Two sets with the same neighbors of `v` give `v` the same number of adopting neighbors.
private theorem neighborAdopters_congr {S T : Set V} {v : V}
    (h : ∀ w, G.Adj v w → (w ∈ S ↔ w ∈ T)) : neighborAdopters G S v = neighborAdopters G T v := by
  classical
  unfold neighborAdopters
  congr 1
  ext w
  simp only [mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun hw => ⟨hw.1, (h w hw.1).1 hw.2⟩, fun hw => ⟨hw.1, (h w hw.1).2 hw.2⟩⟩

-- A set containing all neighbors of `v` gives `v` as many adopting neighbors as its degree.
private theorem neighborAdopters_eq_degree {S : Set V} {v : V} (h : ∀ w, G.Adj v w → w ∈ S) :
    neighborAdopters G S v = G.degree v := by
  classical
  unfold neighborAdopters
  rw [filter_true_of_mem fun w hw => h w ((G.mem_neighborFinset v w).mp hw),
    SimpleGraph.card_neighborFinset_eq_degree]

-- For `q > 0`, the progressive adopters with a neighbor lie in a finite set.
private theorem finite_adoptersAfter_degree_pos {q : ℝ} (hq : 0 < q) {S : Set V}
    (hS : S.Finite) (n : ℕ) : {v | v ∈ adoptersAfter G q S n ∧ 0 < G.degree v}.Finite := by
  induction n with
  | zero => exact hS.subset fun v hv => hv.1
  | succ n ih =>
    refine (ih.union (ih.biUnion fun x _ => (G.neighborSet x).toFinite)).subset ?_
    rintro v ⟨hv | hv, hdeg⟩
    · exact Or.inl ⟨hv, hdeg⟩
    · right
      have hv' : q * (G.degree v : ℝ) ≤ neighborAdopters G (adoptersAfter G q S n) v := hv
      have hpos : 0 < neighborAdopters G (adoptersAfter G q S n) v := by
        have h0 : (0 : ℝ) < q * G.degree v := mul_pos hq (by exact_mod_cast hdeg)
        exact_mod_cast h0.trans_le hv'
      classical
      unfold neighborAdopters at hpos
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hx
      have hxdeg : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).mpr ⟨v, hx.1.symm⟩
      exact Set.mem_biUnion (x := x) ⟨hx.2, hxdeg⟩ ((G.mem_neighborSet x v).mpr hx.1.symm)

/-- **Progressive and nonprogressive contagion are equivalent.** Let $G$ be a locally finite
simple graph and $q \le 1$. Some finite set is contagious under the best-response dynamics if and
only if some finite set is contagious under the progressive dynamics.

Here each vertex chooses between an old and a new behavior, and adopting the new one is a best
response at a vertex $v$ exactly when $q \deg(v)$ is at most the number of neighbors of $v$ that
have adopted it. Under the best-response dynamics $h_q$ every vertex updates to its best response
in each round; under the progressive dynamics $\bar h_q(S) = S \cup h_q(S)$ adopters also keep
the new behavior. A set of initial adopters is contagious when every vertex eventually adopts the
new behavior permanently.

Source: derived here, for Theorem 2.1 of Jon Kleinberg, "Cascading Behavior in Networks:
Algorithmic and Economic Issues", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani
(eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 24, pp. 613–632
(not read); numbering of the author's version posted on J. Kleinberg's page at Cornell
University (the version read): §2, Theorem 2.1 (p. 4), which is stated there for countably
infinite, locally finite graphs and $0 < q < 1$.

Source: derived here, for Lemma 2 of Stephen Morris, "Contagion", *Review of Economic Studies*
67(1) (2000), 57–78, as posted on the MIT Department of Economics' site (the version read):
Appendix, Lemma 2 (p. 75), the equivalence of its conditions [3] and [4], whose condition [4]
asks the best-response rounds from a finite set to increase to all vertices, a stronger form of
contagion under the best-response dynamics, and which is stated there for connected, countably
infinite graphs with bounded degree. -/
theorem exists_isBestResponseContagious_iff_exists_isContagious {q : ℝ} (hq : q ≤ 1) :
    (∃ S : Finset V, IsBestResponseContagious G q (S : Set V)) ↔
      ∃ S : Finset V, IsContagious G q (S : Set V) := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, hS.isContagious⟩
  rintro ⟨S, hS⟩
  rw [isContagious_iff_eventually_adopts] at hS
  rcases le_or_gt q 0 with hq0 | hq0
  · -- Every vertex adopts as a best response, so the empty set is contagious.
    refine ⟨∅, fun v => ⟨1, fun k hk => ?_⟩⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact mem_bestResponseStep_of_nonpos G hq0 _ v
  classical
  -- A round `K` by which `S` and all neighbors of its members have adopted.
  set N : Set V := (S : Set V) ∪ ⋃ s ∈ (S : Set V), G.neighborSet s with hN
  have hNfin : N.Finite :=
    S.finite_toSet.union (S.finite_toSet.biUnion fun s _ => (G.neighborSet s).toFinite)
  choose n hn using hS
  set K := hNfin.toFinset.sup n
  have hNK : N ⊆ adoptersAfter G q S K := fun w hw =>
    adoptersAfter_mono G q S (le_sup (f := n) (hNfin.mem_toFinset.mpr hw)) (hn w)
  -- The progressive adopters after `K` rounds with a neighbor.
  set T : Set V := {v | v ∈ adoptersAfter G q S K ∧ 0 < G.degree v} with hT
  have hTfin : T.Finite := finite_adoptersAfter_degree_pos G hq0 S.finite_toSet K
  -- A neighbor of any vertex has a neighbor, so it lies in `T` exactly when it has adopted.
  have hnbr : ∀ v, neighborAdopters G (adoptersAfter G q S K) v = neighborAdopters G T v :=
    fun v => neighborAdopters_congr G fun w hw =>
      ⟨fun h => ⟨h, (G.degree_pos_iff_exists_adj w).mpr ⟨v, hw.symm⟩⟩, fun h => h.1⟩
  -- Every member of `T` has adoption as a best response against `T`.
  have hTstep : T ⊆ bestResponseStep G q T := by
    rintro v ⟨hv, hdeg⟩
    change q * (G.degree v : ℝ) ≤ neighborAdopters G T v
    rw [← hnbr]
    rcases mem_or_exists_of_mem_adoptersAfter G q S hv with hvS | ⟨j, hj, hvj⟩
    · have hall : ∀ w, G.Adj v w → w ∈ adoptersAfter G q S K := fun w hw =>
        hNK (Or.inr (Set.mem_biUnion hvS ((G.mem_neighborSet v w).mpr hw)))
      rw [neighborAdopters_eq_degree G hall]
      have : (0 : ℝ) ≤ G.degree v := Nat.cast_nonneg _
      nlinarith
    · have hvj' : q * (G.degree v : ℝ) ≤ neighborAdopters G (adoptersAfter G q S j) v := hvj
      exact hvj'.trans (by
        exact_mod_cast neighborAdopters_mono G (adoptersAfter_mono G q S hj.le) v)
  -- So the best-response rounds from `T` grow and agree with the progressive rounds.
  have hgrow : ∀ m, bestResponseAfter G q T m ⊆ bestResponseAfter G q T (m + 1) := by
    intro m
    induction m with
    | zero => exact hTstep
    | succ m ih => exact bestResponseStep_mono G q ih
  have hagree : ∀ m, bestResponseAfter G q T m = adoptersAfter G q T m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change bestResponseStep G q (bestResponseAfter G q T m) =
        adoptersAfter G q T m ∪ bestResponseStep G q (adoptersAfter G q T m)
      rw [← ih]
      exact (Set.union_eq_right.mpr (hgrow m)).symm
  have hmono : Monotone (bestResponseAfter G q T) := monotone_nat_of_le_succ hgrow
  -- The progressive adopters from `S` after `K` rounds adopt after one round from `T`.
  have hKT : adoptersAfter G q S K ⊆ adoptersAfter G q T 1 := by
    intro v hv
    by_cases hdeg : G.degree v = 0
    · exact Or.inr (mem_bestResponseStep_of_degree_eq_zero G q T hdeg)
    · exact Or.inl ⟨hv, Nat.pos_of_ne_zero hdeg⟩
  refine ⟨hTfin.toFinset, fun v => ⟨n v + 1, fun k hk => ?_⟩⟩
  rw [hTfin.coe_toFinset]
  apply hmono hk
  rw [hagree, Nat.add_comm, adoptersAfter_add]
  apply adoptersAfter_mono_left G q hKT
  rw [← adoptersAfter_add]
  exact adoptersAfter_mono G q S (Nat.le_add_left _ _) (hn v)

end MathlibExt.GameTheory.NetworkCoordination

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57.DenseCore
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sets of vertices with a small boundary

Let `s` be a minimal almost dense set without a complete bipartite subgraph with `k` vertices on
each side, with density parameter `n > 4 * (21 * j + k + 5)`, where `k ≤ j` and every size from `j`
on is large (`IsLargeSize`; all large numbers are, as the module `ResilientSubgraph` proves). If the
subsets of `C ⊆ s` with a small boundary and at most half as many vertices as `s` have fewer than
`L` vertices, and `s` has many vertices in terms of `k`, `L` and the number of vertices of `s`
outside `C` (`boundaryCap`, `sizeThreshold`), then `C` has a nonempty subset in which every vertex
has at least two neighbours and at every vertex of which `C` expands strongly
(`MinimalAlmostDense.exists_stronglyExpanding_core`).

Here `|s|` stands for `s.ncard`, which is 0 for an infinite set.
-/

@[expose] public section

open Finset SimpleGraph SimpleGraph.Walk

namespace MathlibExt.GraphTheory.OddCycleLengths

variable {V : Type*} {G : SimpleGraph V} {i j k m n L : ℕ} {s : Set V} {a b : V} {A C Q : Set V}
  {B : Set (Set V)}

/-! ### Disjoint sets with a small boundary -/

/-- The number $\lfloor \sqrt{400i} \rfloor + 1$, which exceeds every natural number $b$ with $b^2 <
400i$. -/
def boundaryCap (i : ℕ) : ℕ := Nat.sqrt (400 * i) + 1

/-- With $c$ the value of `boundaryCap` at $i$ and $\ell$ the value of `logScale` at $i^3 + i^2 c$,
the inequality $\ell^2 c < i$ holds. -/
def IsLargeSize (i : ℕ) : Prop :=
  (logScale (i ^ 3 + i ^ 2 * boundaryCap i)) ^ 2 * boundaryCap i < i

/-- The family of the sets $X \subseteq C$ with $i$ vertices such that fewer than $20\sqrt{i}$
vertices of $C \setminus X$ have a neighbour in $X$ and all neighbours in $s$ of vertices of $X$ lie
in $C \cup Q$. -/
private def thinSets (G : SimpleGraph V) (s C Q : Set V) (i : ℕ) : Set (Set V) :=
  {X | X ⊆ C ∧ X.ncard = i ∧ (C ∩ G.externalNeighborSet X).ncard ^ 2 < 400 * i ∧
    ∀ x ∈ X, ∀ z ∈ s, G.Adj x z → z ∈ C ∨ z ∈ Q}

/-- Let $s$ be minimal almost dense and $i$ a large size (`IsLargeSize`) with $3(i^3 + i^2 c) \le
2|s|$ for $c$ the value of `boundaryCap` at $i$, and let $C, Q \subseteq s$ with $|Q| \le i^2$. Then
pairwise disjoint members of `thinSets G s C Q i` are fewer than $i^2$ in number. -/
private lemma MinimalAlmostDense.ncard_disjoint_thinSets_lt (h : MinimalAlmostDense G s n)
    (hc : C ⊆ s) (hq : Q ⊆ s) (hi : IsLargeSize i)
    (hsmall : 3 * (i ^ 3 + i ^ 2 * boundaryCap i) ≤ 2 * s.ncard) (ha : Q.ncard ≤ i ^ 2)
    (hb : B ⊆ thinSets G s C Q i) (hd : B.PairwiseDisjoint id) : B.ncard < i ^ 2 := by
  classical
  have ip : 0 < i := lt_of_le_of_lt (Nat.zero_le _) hi
  by_contra! hn
  obtain ⟨I, hI, hfin, he⟩ := Set.exists_subset_ncard_eq hn
  have props : I ⊆ thinSets G s C Q i := hI.trans hb
  let X := ⋃₀ I
  let F := ⋃ P ∈ I, C ∩ G.externalNeighborSet P
  let U := X ∪ (F ∪ Q)
  have xs : X ⊆ s := Set.sUnion_subset fun p hp ↦ (props hp).1.trans hc
  have fs : F ⊆ s := Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left.trans hc
  have us : U ⊆ s := Set.union_subset xs (Set.union_subset fs hq)
  have xc : X.ncard = i ^ 3 := by
    let := hfin.fintype
    have eq : X = ⋃ p : I, p.val := by ext; simp [X, Set.mem_sUnion]
    rw [eq, Set.ncard_iUnion_of_finite (fun p ↦ h.finite.subset ((props p.property).1.trans hc)),
      finsum_eq_sum_of_fintype]
    · rw [sum_congr (g := fun _ ↦ i) rfl (fun p _ ↦ (props p.property).2.1), sum_const,
        card_univ, Set.fintypeCard_eq_ncard, he, smul_eq_mul]; ring
    · intro a b hn
      exact hd (hI a.property) (hI b.property) (fun e ↦ hn (Subtype.ext e))
  have fc : F.ncard ≤ i ^ 2 * Nat.sqrt (400 * i) := by
    rw [← he]
    refine ncard_le_mul_of_cover hfin (fun P ↦ C ∩ G.externalNeighborSet P)
      (fun _ _ ↦ h.finite.subset (Set.inter_subset_left.trans hc))
      (fun p hp ↦ Nat.le_sqrt.mpr ?_) ?_
    · simpa [sq] using (props hp).2.2.1.le
    · intro z hz
      obtain ⟨p, hp, hz'⟩ := Set.mem_iUnion₂.mp hz
      exact ⟨p, hp, hz'⟩
  have bound : U.ncard ≤ i ^ 3 + i ^ 2 * boundaryCap i := by
    have := Set.ncard_union_le X (F ∪ Q); have := Set.ncard_union_le F Q
    unfold U boundaryCap; rw [mul_add, mul_one]; omega
  have cov : ∀ a ∈ X, ∀ b ∈ s, G.Adj a b → a ∈ U ∧ b ∈ U := by
    intro a haa b hbs e
    refine ⟨.inl haa, ?_⟩
    obtain ⟨P, hP, hap⟩ := haa
    rcases (props hP).2.2.2 a hap b hbs e with hp | hp
    · by_cases hb : b ∈ P
      · exact .inl (Set.mem_sUnion_of_mem hb hP)
      · exact .inr (.inl (Set.mem_iUnion₂.mpr ⟨P, hP, hp, hb, a, hap, e⟩))
    · exact .inr (.inr hp)
  have gap := h.ncard_le_of_cover xs us cov (logScale_mono bound)
    (logScale_lt (by positivity) hsmall)
  rw [xc] at gap
  have H := gap.trans (Nat.mul_le_mul_left _ (by omega : U.ncard - i ^ 3 ≤ i ^ 2 * boundaryCap i))
  unfold IsLargeSize at hi
  have hh := Nat.mul_lt_mul_of_pos_left hi (show 0 < i ^ 2 by positivity)
  rw [← sq] at H
  exact (not_lt.mpr H) (by convert hh using 1 <;> ring)

/-- Let $s$ be minimal almost dense and $i$ a large size (`IsLargeSize`) with $3(i^3 + i^2 c) \le
2|s|$ for $c$ the value of `boundaryCap` at $i$, and let $C, Q \subseteq s$ with $|Q| \le i^2$. Then
some set of at most $i^3$ vertices of $s$ meets every member of `thinSets G s C Q i`. -/
private lemma MinimalAlmostDense.exists_hitting_thinSets (h : MinimalAlmostDense G s n) (hc : C ⊆ s)
    (hq : Q ⊆ s) (hi : IsLargeSize i) (hsmall : 3 * (i ^ 3 + i ^ 2 * boundaryCap i) ≤ 2 * s.ncard)
    (ha : Q.ncard ≤ i ^ 2) :
    ∃ T ⊆ s, T.ncard ≤ i ^ 3 ∧ ∀ P ∈ thinSets G s C Q i, ∃ x ∈ P, x ∈ T := by
  let D := thinSets G s C Q i
  have fin : D.Finite := h.finite.finite_subsets.subset fun _ h ↦ h.1.trans hc
  let E := {B ⊆ D | B.PairwiseDisjoint id}
  have ef : E.Finite := fin.finite_subsets.subset fun _ h ↦ h.1
  obtain ⟨B, ⟨hb, hd⟩, hm⟩ := ef.exists_maximalFor id E ⟨∅, Set.empty_subset _, by simp⟩
  have bound := h.ncard_disjoint_thinSets_lt hc hq hi hsmall ha hb hd
  refine ⟨⋃₀ B, Set.sUnion_subset fun p hp ↦ (hb hp).1.trans hc, ?_, ?_⟩
  · rw [show i ^ 3 = i ^ 2 * i by ring]
    exact (ncard_le_mul_of_cover (fin.subset hb) id (fun p hp ↦ h.finite.subset
      ((hb hp).1.trans hc))
      (fun p hp ↦ (hb hp).2.1.le) (fun _ h ↦ h)).trans (Nat.mul_le_mul_right _ bound.le)
  intro P hp
  by_contra! hn
  have hdis : ∀ Q ∈ B, Disjoint P Q := fun Q hQ ↦ Set.disjoint_left.mpr
    (fun _ h h' ↦ hn _ h (Set.mem_sUnion_of_mem h' hQ))
  have hmem : insert P B ∈ E := by
    refine ⟨Set.insert_subset hp hb, ?_⟩
    rintro x (rfl | hx) y (rfl | hy) he
    · exact (he rfl).elim
    · exact hdis _ hy
    · exact (hdis _ hx).symm
    · exact hd hx hy he
  have mem : P ∈ B := hm hmem (Set.subset_insert _ _) (Set.mem_insert _ _)
  have hpos : 0 < i := lt_of_le_of_lt (Nat.zero_le _) hi
  obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero (show P.ncard ≠ 0 by rw [hp.2.1]; omega)
  exact hn _ hz (Set.mem_sUnion_of_mem hz mem)

/-! ### Sets that meet all sets with a small boundary -/

/-- A finite set $s$ has at most $(i + 1)(|s| + 1)^i$ subsets with at most $i$ elements. -/
private lemma ncard_small_subsets_le (hs : s.Finite) (i : ℕ) :
    {u ⊆ s | u.ncard ≤ i}.ncard ≤ (i + 1) * (s.ncard + 1) ^ i := by
  classical
  let f := fun j : ℕ ↦ {u ⊆ s | u.ncard = j}
  have hh : ∀ j ∈ (↑(range (i + 1)) : Set ℕ), (f j).ncard ≤ (s.ncard + 1) ^ i := by
    intro j hj
    have h := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [show (f j).ncard = _ from Set.ncard_powerset_ncard hs j]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) j).trans
      (Nat.pow_le_pow_right (by omega) h))
  simpa only [Set.ncard_coe_finset, card_range] using ncard_le_mul_of_cover
    (finite_toSet (range (i + 1))) f
    (fun _ _ ↦ hs.finite_subsets.subset fun _ h ↦ h.1) hh
    (s := {u ⊆ s | u.ncard ≤ i}) (fun u h ↦ ⟨u.ncard, mem_range.mpr (Nat.lt_succ_of_le h.2), h.1,
      rfl⟩)

/-- Let $s$ be minimal almost dense and $i \ge k$ a large size with $3(i^3 + i^2 c) \le 2|s|$ for
$c$ the value of `boundaryCap` at $i$, and let $C \subseteq s$. Then there is a set $T \subseteq s$
of at most $(ik + 1)(|s \setminus C| + 1)^{ik}\, i^3$ vertices such that every $X \subseteq C$ with
$i$ vertices, and with fewer than $20\sqrt{i}$ vertices of $C \setminus X$ next to it, contains a
vertex of $T$ or a vertex with at least $k$ neighbours in $s \setminus C$. -/
private lemma MinimalAlmostDense.exists_hitting_small_boundary (h : MinimalAlmostDense G s n)
    (hc : C ⊆ s) (hK : k ≤ i) (hi : IsLargeSize i)
    (hsmall : 3 * (i ^ 3 + i ^ 2 * boundaryCap i) ≤ 2 * s.ncard) :
    ∃ T ⊆ s, T.ncard ≤ (i * k + 1) * ((s \ C).ncard + 1) ^ (i * k) * i ^ 3 ∧
      ∀ X ⊆ C, X.ncard = i → (C ∩ G.externalNeighborSet X).ncard ^ 2 < 400 * i →
        ∃ x ∈ X, x ∈ T ∪ highDegreeInto G s (s \ C) k := by
  classical
  let I := {u ⊆ s \ C | u.ncard ≤ i * k}
  have fi : I.Finite := h.finite.sdiff.finite_subsets.subset (fun _ h ↦ h.1)
  have ex (Q : I) := h.exists_hitting_thinSets hc
    (Q.property.1.trans Set.sdiff_subset) hi hsmall
    (Q.property.2.trans (by rw [sq]; exact Nat.mul_le_mul_left _ hK))
  choose M hm bm pm using ex
  let T := ⋃ Q, M Q
  have ft := h.finite.sdiff (t := C)
  have := fi.fintype
  refine ⟨T, Set.iUnion_subset hm, ?_, ?_⟩
  · calc
      _ ≤ ∑ Q, (M Q).ncard := Set.ncard_iUnion_le_of_fintype M
      _ ≤ ∑ _Q : I, i ^ 3 := sum_le_sum fun Q _ ↦ bm Q
      _ = I.ncard * i ^ 3 := by simp [← Set.fintypeCard_eq_ncard]
      _ ≤ _ := Nat.mul_le_mul_right _ (ncard_small_subsets_le ft _)
  intro X hx he hb
  by_cases H : ∃ x ∈ X, x ∈ highDegreeInto G s (s \ C) k
  · obtain ⟨x, hh, hx'⟩ := H; exact ⟨x, hh, .inr hx'⟩
  push Not at H
  let Q := ⋃ x ∈ X, (s \ C) ∩ G.neighborSet x
  have qsub : Q ⊆ s \ C := Set.iUnion₂_subset fun _ _ _ h ↦ h.1
  have qb : Q.ncard ≤ i * k := by
    rw [← he]
    refine ncard_le_mul_of_cover (h.finite.subset (hx.trans hc)) (fun x ↦ (s \ C) ∩ G.neighborSet x)
      (fun _ _ ↦ ft.inter_of_left _) (fun x hh ↦ le_of_not_ge fun h ↦ H x hh ⟨hc (hx hh), h⟩) ?_
    intro z hz
    obtain ⟨x, hx, hz'⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨x, hx, hz'⟩
  let q : I := ⟨Q, qsub, qb⟩
  have hpatch : X ∈ thinSets G s C Q i := by
    refine ⟨hx, he, hb, fun x hh z hz e ↦ ?_⟩
    by_cases hc : z ∈ C
    · exact .inl hc
    exact .inr (Set.mem_iUnion₂.mpr ⟨x, hh, ⟨hz, hc⟩, e⟩)
  obtain ⟨x, hh, hm⟩ := pm q X hpatch
  exact ⟨x, hh, .inl (Set.mem_iUnion.mpr ⟨q, hm⟩)⟩

/-! ### Neighbourhoods through vertices of small degree -/

/-- The set obtained from $A$ in $i$ rounds, where each round adds all neighbours in $s$ of those
vertices of the set that have at most $m$ neighbours in $s$. -/
private noncomputable def lowDegreeHull (G : SimpleGraph V) (s : Set V) (m : ℕ) (A : Set V) :
    ℕ → Set V
  | 0 => A
  | i + 1 => lowDegreeHull G s m A i ∪ ⋃ x ∈ lowDegreeHull G s m A i,
      if (s ∩ G.neighborSet x).ncard ≤ m then s ∩ G.neighborSet x else ∅

/-- For $A \subseteq s$ with $s$ finite, the set obtained from $A$ in $i$ rounds lies in $s$ and has
at most $|A|(m + 1)^i$ vertices. -/
private lemma lowDegreeHull_subset_and_ncard_le (hs : s.Finite) (ha : A ⊆ s) (G : SimpleGraph V)
    (i m : ℕ) :
    lowDegreeHull G s m A i ⊆ s ∧ (lowDegreeHull G s m A i).ncard ≤ A.ncard * (m + 1) ^ i := by
  induction i with
  | zero => simp [lowDegreeHull, ha]
  | succ i ih =>
    let T := lowDegreeHull G s m A i
    let F := fun x ↦ if (s ∩ G.neighborSet x).ncard ≤ m then s ∩ G.neighborSet x else ∅
    let U := ⋃ x ∈ T, F x
    have fs (x) : F x ⊆ s := by
      unfold F; split
      · exact Set.inter_subset_left
      · exact Set.empty_subset _
    have bound : U.ncard ≤ T.ncard * m := by
      refine ncard_le_mul_of_cover (hs.subset ih.1) F (fun x _ ↦ hs.subset (fs _)) ?_ ?_
      · intro x _; unfold F; split <;> simp_all
      · intro x hx
        obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp hx
        exact ⟨y, hy, hx⟩
    change T ∪ U ⊆ s ∧ (T ∪ U).ncard ≤ _
    refine ⟨Set.union_subset ih.1 (Set.iUnion₂_subset fun x _ ↦ fs x), ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact (Set.ncard_union_le T U).trans ((show T.ncard + U.ncard ≤ T.ncard * (m + 1) by
      rw [mul_add, mul_one]; omega).trans (Nat.mul_le_mul_right _ ih.2))

/-- The start of a walk of length at most $i$ to a vertex of $A$, all of whose vertices lie in $s$
and have at most $m$ neighbours in $s$, belongs to the set obtained from $A$ in $i$ rounds. -/
private lemma mem_lowDegreeHull (p : G.Walk a b)
    (hp : ∀ x ∈ p.support, x ∈ s ∧ (s ∩ G.neighborSet x).ncard ≤ m) (hb : b ∈ A)
    (hl : p.length ≤ i) : a ∈ lowDegreeHull G s m A i := by
  induction i generalizing a with
  | zero => rw [p.eq_of_length_eq_zero (by omega)]; exact hb
  | succ i ih =>
    rw [lowDegreeHull]
    cases p with
    | nil => exact .inl (ih .nil hp (by simp))
    | @cons a z b e p =>
      rw [length_cons] at hl
      have H : ∀ x ∈ p.support, x ∈ s ∧ (s ∩ G.neighborSet x).ncard ≤ m :=
        fun x hx ↦ hp _ (List.mem_cons_of_mem _ hx)
      refine .inr (Set.mem_iUnion₂.mpr ⟨z, ih p H (by omega), ?_⟩)
      rw [ite_eq_left (H _ p.start_mem_support).2]
      exact ⟨(hp _ (Walk.cons e p).start_mem_support).1, e.symm⟩

/-! ### Strongly expanding cores -/

/-- The number $(Lk + 1)(t + 1)^{Lk} L^3$. It is used in `avoidBound`. -/
def hittingBound (k t L : ℕ) : ℕ := (L * k + 1) * (t + 1) ^ (L * k) * L ^ 3

/-- The number $t + (L h + t^k k)(21L + 1)^L$, where $h = (Lk + 1)(t + 1)^{Lk} L^3$. It is used in
`sizeThreshold`. -/
def avoidBound (k t L : ℕ) : ℕ :=
  t + (L * hittingBound k t L + t ^ k * k) * (21 * L + 1) ^ L

/-- The number $10(b + b^k k)$, where $b$ is `avoidBound k t L`. It is the lower bound for $|s|$ in
`MinimalAlmostDense.exists_stronglyExpanding_core`. -/
def sizeThreshold (k t L : ℕ) : ℕ := 10 * (avoidBound k t L + (avoidBound k t L) ^ k * k)

/-- Let $s$ be minimal almost dense with parameter $n > 4(21j + k + 5)$ and without a biclique with
$k$ vertices on each side, where $k \le j$ and every $i \ge j$ is a large size, and let $C \subseteq
s$ with $|s \setminus C| \le m$. Suppose that every $X \subseteq C$ with $2|X| \le |s|$ and
$|\partial X|^2 < 400|X|$ has fewer than $L$ vertices, where $\partial X$ is the set of vertices of
$C \setminus X$ with a neighbour in $X$, that $3(i^3 + i^2 c_i) \le 2|s|$ for all $i < L$, with
$c_i$ the value of `boundaryCap` at $i$, and that $|s|$ exceeds `sizeThreshold k m L`. Then $C$ has
a nonempty subset in which every vertex has at least two neighbours and every vertex $y$ satisfies
`ExpandsStronglyAt G C s.ncard y`. -/
lemma MinimalAlmostDense.exists_stronglyExpanding_core (h : MinimalAlmostDense G s n)
    (box : NoBiclique G s k) (hc : C ⊆ s) (ht : (s \ C).ncard ≤ m) (hK : k ≤ j)
    (hn : 4 * (21 * j + k + 5) < n) (had : ∀ i ≥ j, IsLargeSize i)
    (hsmall : ∀ i < L, 3 * (i ^ 3 + i ^ 2 * boundaryCap i) ≤ 2 * s.ncard)
    (he : ∀ X ⊆ C, 2 * X.ncard ≤ s.ncard → (C ∩ G.externalNeighborSet X).ncard ^ 2 < 400 * X.ncard →
      X.ncard < L) (hb : sizeThreshold k m L < s.ncard) :
    ∃ Y ⊆ C, Y.Nonempty ∧ (∀ y ∈ Y, ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ G.Adj y a ∧ G.Adj y b) ∧
      ∀ y ∈ Y, ExpandsStronglyAt G C s.ncard y := by
  classical
  let W := s \ C
  let B := highDegreeInto G s W k
  have hw : W ⊆ s := Set.sdiff_subset
  have hB : B ⊆ s := fun _ h ↦ h.1
  have ex (i : Fin L) : ∃ T ⊆ s, T.ncard ≤ hittingBound k m L ∧
      ∀ X ⊆ C, X.ncard = i.val → (C ∩ G.externalNeighborSet X).ncard ^ 2 < 400 * i.val →
        (∀ x ∈ X, (C ∩ G.neighborSet x).ncard ≤ 21 * i.val) → ∃ x ∈ X, x ∈ T ∪ B := by
    by_cases hi : j ≤ i.val
    · obtain ⟨T, hts, htb, H⟩ := h.exists_hitting_small_boundary hc (hK.trans hi)
        (had _ hi) (hsmall _ i.isLt)
      refine ⟨T, hts, htb.trans ?_, fun X hX h1 h2 _ ↦ H X hX h1 h2⟩
      unfold hittingBound
      have hik := Nat.mul_le_mul_right k i.isLt.le
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left
        (Nat.add_le_add_right ht 1) _).trans (Nat.pow_le_pow_right (by omega) hik)))
        (Nat.pow_le_pow_left i.isLt.le _)
    refine ⟨∅, by simp, by simp, fun X hX h1 h2 deg ↦ ?_⟩
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (show X.ncard ≠ 0 by omega)
    refine ⟨x, hx, .inr ⟨hc (hX hx), ?_⟩⟩
    have sub : s ∩ G.neighborSet x ⊆ C ∩ G.neighborSet x ∪ W ∩ G.neighborSet x := by
      rintro y ⟨hy, e⟩
      by_cases h : y ∈ C
      · exact .inl ⟨h, e⟩
      exact .inr ⟨⟨hy, h⟩, e⟩
    have H := (Set.ncard_le_ncard sub (((h.finite.subset hc).inter_of_left (G.neighborSet x)).union
      ((h.finite.subset hw).inter_of_left (G.neighborSet x)))).trans (Set.ncard_union_le _ _)
    have := h.le_four_mul_ncard_neighbors (hc (hX hx)); have := deg x hx; omega
  choose P ps pb ph using ex
  let Z := (⋃ i, P i) ∪ B
  have zs : Z ⊆ s := Set.union_subset (Set.iUnion_subset ps) hB
  have zb : Z.ncard ≤ L * hittingBound k m L + m ^ k * k := by
    apply (Set.ncard_union_le _ _).trans
    refine Nat.add_le_add ?_ ((box.ncard_highDegreeInto_le h.finite hw).trans
      (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left ht k)))
    exact (Set.ncard_iUnion_le_of_fintype P).trans ((sum_le_sum
      (s := univ) (fun i _ ↦ pb i)).trans (by simp))
  let T := lowDegreeHull G C (21 * L) (Z ∩ C) L
  obtain ⟨ts, tb⟩ := lowDegreeHull_subset_and_ncard_le (h.finite.subset hc)
    (show Z ∩ C ⊆ C from Set.inter_subset_right) G L (21 * L)
  have wt : (W ∪ T).ncard ≤ avoidBound k m L := by
    have ze := (Set.ncard_le_ncard (Set.inter_subset_left (t := C)) (h.finite.subset zs)).trans zb
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add ht (tb.trans (Nat.mul_le_mul_right _ ze)))
  obtain ⟨Y, hy, hy', hd⟩ := h.exists_two_core_sdiff box
    (Set.union_subset hw (ts.trans hc)) (by omega)
    (lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.add_le_add wt
      (Nat.mul_le_mul_right k (Nat.pow_le_pow_left wt k)))) hb)
  have yc : Y ⊆ C := fun y h ↦ by
    by_contra he
    exact (hy h).2 (.inl ⟨(hy h).1, he⟩)
  refine ⟨Y, yc, hy', hd, ?_⟩
  intro y hyY X hx hyx conn hsize
  by_contra! bad
  have hl := he X hx hsize bad
  have hdeg : ∀ z ∈ X, (C ∩ G.neighborSet z).ncard ≤ 21 * X.ncard := by
    intro z hz
    have sub : C ∩ G.neighborSet z ⊆ X ∪ C ∩ G.externalNeighborSet X := by
      rintro v ⟨hv, e⟩
      by_cases h : v ∈ X
      · exact .inl h
      exact .inr ⟨hv, h, z, hz, e⟩
    have H := (Set.ncard_le_ncard sub ((h.finite.subset (hx.trans hc)).union
      ((h.finite.subset hc).subset Set.inter_subset_left))).trans (Set.ncard_union_le _ _)
    nlinarith [Nat.le_mul_self X.ncard]
  obtain ⟨x, hxx, hxz⟩ := ph ⟨_, hl⟩ X hx rfl bad hdeg
  have mem : x ∈ Z ∩ C := by
    refine ⟨?_, hx hxx⟩
    rcases hxz with h | h
    · exact .inl (Set.mem_iUnion.mpr ⟨⟨X.ncard, hl⟩, h⟩)
    · exact .inr h
  obtain ⟨_, p, hp, _, psub⟩ := conn x hxx
  have pc := Set.ncard_le_ncard (show {v | v ∈ p.support} ⊆ X from fun _ hz ↦ psub _ hz)
    (h.finite.subset (hx.trans hc))
  rw [ncard_support_of_isPath p hp] at pc
  exact (hy hyY).2 (.inr
    (mem_lowDegreeHull p (fun z hz ↦ ⟨hx (psub _ hz), (hdeg z (psub _ hz)).trans
    (Nat.mul_le_mul_left 21 hl.le)⟩) mem (by omega)))

end MathlibExt.GraphTheory.OddCycleLengths

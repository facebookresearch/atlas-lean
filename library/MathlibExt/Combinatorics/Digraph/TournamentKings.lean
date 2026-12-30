/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.SecondNeighborhood
public import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
public import
  MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014LocalToGlobalColouringHolds

/-!
# Tournament kings and the uncovered set

A king can reach every vertex in at most two steps. In a tournament, failure to be a king is
witnessed by a rival that beats the vertex and all its successors. In a finite tournament every
nonking is covered by a king, not just by a vertex of higher score. A finite tournament has only
one king precisely when that vertex beats every rival.
-/

@[expose] public section

namespace Digraph.TournamentKings

open Digraph.SecondNeighborhood
open MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014Wanted (IsTournament)

variable {V : Type*} {G : Digraph V} {x y z : V}

/-- **Reachability within two tournament arcs.** Allow zero steps to the same vertex,
one step along an arc, or two steps through a common intermediate vertex.

Source: Mande, Paraashar, Sanyal and Saurabh, [§2, p. 8](https://arxiv.org/pdf/2402.14751v1#page=8). -/
def ReachesInTwo (G : Digraph V) (x y : V) : Prop :=
  x = y ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y

/-- **A tournament king.** From this vertex every vertex is reachable within two directed
arcs. The definition itself makes sense for any digraph.

Source: Mande et al., [§2, p. 8](https://arxiv.org/pdf/2402.14751v1#page=8). -/
def IsKing (G : Digraph V) (x : V) : Prop := ∀ y, ReachesInTwo G x y

/-- **Tournament covering.** Vertex `y` covers `x` if it beats `x` directly and also
beats every vertex that `x` beats. In a tournament such a rival certifies that `x` is not a king.

Source: Brill, Schmidt-Kraepelin and Suksompong, [p. 3, uncovered set](https://arxiv.org/pdf/1911.06289v1#page=3),
for covering by inclusion of out-neighborhoods in a tournament. -/
def Covers (G : Digraph V) (y x : V) : Prop :=
  G.Adj y x ∧ outNeighborhood G x ⊆ outNeighborhood G y

private theorem asymm (ht : IsTournament G) (xy : G.Adj x y) : ¬G.Adj y x := by
  by_cases eq : x = y
  · subst y; exact ht.1 x
  · exact (ht.2 x y eq).mp xy

/-- **The pairwise obstruction to two-step reachability.** In a tournament `y` covers
`x` exactly when `x` cannot reach `y` in zero, one or two arcs.

Source: Brill et al., [p. 3, uncovered set](https://arxiv.org/pdf/1911.06289v1#page=3), for the
covering and two-step characterizations; this is their pairwise form. -/
theorem covers_iff_not_reachesInTwo (ht : IsTournament G) : Covers G y x ↔ ¬ReachesInTwo G x y := by
  constructor
  · rintro ⟨yx, sub⟩ (eq | xy | ⟨v, xv, vy⟩)
    · subst y; exact ht.1 x yx
    · exact asymm ht yx xy
    · exact asymm ht (sub xv) vy
  · intro miss
    have ne : y ≠ x := fun eq => miss (Or.inl eq.symm)
    refine ⟨(ht.2 y x ne).mpr (fun xy => miss (.inr (.inl xy))), ?_⟩
    intro v xv
    have nvy : ¬G.Adj v y := fun vy => miss (.inr (.inr ⟨v, xv, vy⟩))
    have nyv : y ≠ v := fun eq => miss (.inr (.inl (eq ▸ xv)))
    exact (ht.2 y v nyv).mpr nvy

/-- **Kings are precisely the uncovered vertices.** In a tournament no rival covers a king,
and a vertex with no covering rival reaches every vertex within two arcs. This holds for
infinite as well as finite tournaments.

Source: Brill et al., [p. 3, uncovered set](https://arxiv.org/pdf/1911.06289v1#page=3). -/
theorem isKing_iff_uncovered (ht : IsTournament G) : IsKing G x ↔ ∀ y, ¬Covers G y x := by
  classical simp only [IsKing, covers_iff_not_reachesInTwo ht, not_not]

/-- **Covering is strict out-neighborhood containment.** In a tournament, $y$ covers $x$
exactly when the successors of $x$ form a proper subset of the successors of $y$. This is
set inclusion; in an infinite tournament a proper subset can have the same cardinality.

Source: Brill et al., [p. 3, definition of the uncovered set](https://arxiv.org/pdf/1911.06289v1#page=3). -/
theorem covers_iff_ssubset (ht : IsTournament G) :
    Covers G y x ↔ outNeighborhood G x ⊂ outNeighborhood G y := by
  constructor
  · rintro ⟨yx, sub⟩; exact ⟨sub, fun inv => ht.1 x (inv yx)⟩
  · intro sub
    have ne : y ≠ x := fun eq => by subst y; exact sub.2 (fun _ h => h)
    exact ⟨(ht.2 y x ne).mpr (fun xy => ht.1 y (sub.1 xy)), sub.1⟩

/-- **Maximum outdegree implies kingship.** Every vertex attaining the largest outdegree
in a finite tournament is a king; ties are allowed. This need not exhaust all kings.

Source: Mande et al., [§2, Lemma 2.2, p. 8](https://arxiv.org/pdf/2402.14751v1#page=8),
crediting Landau. -/
theorem isKing_of_maximum_outDegree [Finite V] (ht : IsTournament G)
    (maximal : ∀ y, outDegree G y ≤ outDegree G x) : IsKing G x := by
  apply (isKing_iff_uncovered ht).mpr
  intro y h; exact (not_lt_of_ge (maximal y)) (Set.ncard_lt_ncard ((covers_iff_ssubset ht).mp h))

/-- **Every finite nonempty tournament has a king.** One can choose a vertex that
maximizes the outdegree. The nonempty assumption excludes the empty tournament.

Source: Mande et al., [§2, Lemmas 2.1–2.2, p. 8](https://arxiv.org/pdf/2402.14751v1#page=8). -/
theorem exists_king_of_nonempty [Finite V] [Nonempty V] (ht : IsTournament G) :
    ∃ x, IsKing G x := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨k, _, h⟩ := Finset.exists_max_image Finset.univ (outDegree G) Finset.univ_nonempty
  exact ⟨k, isKing_of_maximum_outDegree ht (fun v => h v (Finset.mem_univ v))⟩

/-- **Every nonking is covered by a king.** In a finite tournament every vertex is
itself a king or has a king that beats it and all its successors. Thus every nonking loses
directly to a member of the uncovered set.

Source: Brill et al., [p. 3, uncovered set](https://arxiv.org/pdf/1911.06289v1#page=3), for
the covering characterization; the finite covering-witness conclusion is derived here. -/
theorem exists_king_equal_or_covering [Finite V] (ht : IsTournament G) (x : V) :
    ∃ k, IsKing G k ∧ (k = x ∨ Covers G k x) := by
  classical
  let _ := Fintype.ofFinite V
  let S := Finset.univ.filter (fun y => y = x ∨ Covers G y x)
  have mem (y : V) : y ∈ S ↔ y = x ∨ Covers G y x := by simp [S]
  obtain ⟨k, hk, best⟩ := Finset.exists_max_image S (outDegree G) ⟨x, (mem x).mpr (.inl rfl)⟩
  refine ⟨k, (isKing_iff_uncovered ht).mpr ?_, (mem k).mp hk⟩
  intro y hy
  have below := (covers_iff_ssubset ht).mp hy
  have ymem : y ∈ S := by
    apply (mem y).mpr; right
    rcases (mem k).mp hk with rfl | kx
    · exact hy
    · exact (covers_iff_ssubset ht).mpr (((covers_iff_ssubset ht).mp kx).trans below)
  exact (not_lt_of_ge (best y ymem)) (Set.ncard_lt_ncard below)

/-- **Unique king criterion.** A vertex of a finite tournament is its only king if and
only if it is a Condorcet winner: it beats every distinct rival directly.

Source: Mande et al., [§1, pp. 3–4](https://arxiv.org/pdf/2402.14751v1#page=4), for unique
kings and tournament sources. -/
theorem unique_king_iff_beats_all [Finite V] (ht : IsTournament G) (x : V) :
    (IsKing G x ∧ ∀ y, IsKing G y → y = x) ↔ ∀ y, y ≠ x → G.Adj x y := by
  constructor
  · rintro ⟨_, uniq⟩ y ne
    obtain ⟨k, king, eq | cover⟩ := exists_king_equal_or_covering ht y
    · exact (ne (eq ▸ uniq k king)).elim
    · exact uniq k king ▸ cover.1
  · intro wins
    refine ⟨fun y => ?_, fun y hy => ?_⟩
    · by_cases h : y = x
      · exact .inl h.symm
      · exact .inr (.inl (wins y h))
    · by_contra h
      have cover : Covers G x y := ⟨wins y h, by
        intro z yz; apply wins; rintro rfl; exact asymm ht (wins y h) yz⟩
      exact (isKing_iff_uncovered ht).mp hy x cover

/-- **Two distinct kings imply a third.** A finite tournament cannot have exactly two
kings. Ties for maximum outdegree are allowed.

Source: Mande et al., [§1, pp. 3, 7](https://arxiv.org/pdf/2402.14751v1#page=3), for the
impossibility of exactly two kings. -/
theorem exists_third_king [Finite V] (ht : IsTournament G) (hx : IsKing G x) (hy : IsKing G y)
    (ne : x ≠ y) : ∃ k, IsKing G k ∧ k ≠ x ∧ k ≠ y := by
  have oriented {a b : V} (arc : G.Adj a b) (kb : IsKing G b) :
      ∃ k, IsKing G k ∧ k ≠ a ∧ k ≠ b := by
    rcases kb a with eq | back | ⟨z, bz, za⟩
    · subst b; exact (ht.1 a arc).elim
    · exact (asymm ht arc back).elim
    · obtain ⟨k, king, same | cover⟩ := exists_king_equal_or_covering ht z
      · subst k
        exact ⟨z, king, fun eq => ht.1 a (eq ▸ za), fun eq => ht.1 b (eq ▸ bz)⟩
      · refine ⟨k, king, ?_, ?_⟩
        · rintro rfl; exact asymm ht za cover.1
        · rintro rfl; exact asymm ht arc (cover.2 za)
  by_cases xy : G.Adj x y
  · exact oriented xy hy
  · obtain ⟨k, king, ky, kx⟩ := oriented ((ht.2 y x ne.symm).mpr xy) hx
    exact ⟨k, king, kx, ky⟩

/-- **Kings via the first and second out-neighborhoods.** Together with the vertex itself,
these two sets contain the whole vertex set exactly when the vertex is a king. This uses
the exact-distance-two neighborhood, which excludes both the vertex and its direct successors.

Source: Mande et al., [§2, p. 8](https://arxiv.org/pdf/2402.14751v1#page=8), for the one- or
two-step criterion; this form uses the existing digraph neighborhoods. -/
theorem isKing_iff_neighborhoods (G : Digraph V) (x : V) :
    IsKing G x ↔ ({x} ∪ outNeighborhood G x ∪ secondOutNeighborhood G x) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  simp only [IsKing, ReachesInTwo, Set.mem_union, Set.mem_singleton_iff, mem_outNeighborhood,
    mem_secondOutNeighborhood]
  constructor
  · intro h y; rcases h y with rfl | xy | two
    · exact .inl (.inl rfl)
    · exact .inl (.inr xy)
    · by_cases eq : y = x
      · exact .inl (.inl eq)
      · by_cases arc : G.Adj x y
        · exact .inl (.inr arc)
        · exact .inr ⟨two, eq, arc⟩
  · intro h y; rcases h y with (eq | arc) | ⟨two, _, _⟩
    · exact .inl eq.symm
    · exact .inr (.inl arc)
    · exact .inr (.inr two)

open MathlibExt.GraphTheory.TournamentScoreSequenceWanted (score)

/-- **Boolean tournament tables give exactly the digraph tournaments.** Viewing a
`Fin n` score table as a Mathlib digraph preserves the no-loop and unique-winner laws.

Source: Mande et al., [§2, p. 8](https://arxiv.org/pdf/2402.14751v1#page=8), for the tournament
encoding. The equivalence between the existing Lean representations is proved here. -/
theorem isTournament_mk'_iff {n : ℕ} (T : Fin n → Fin n → Bool) :
    IsTournament (Digraph.mk' T) ↔
      MathlibExt.GraphTheory.TournamentScoreSequenceWanted.IsTournament T := by
  have opp (a b : Bool) : (a = true ↔ ¬ b = true) ↔ a ≠ b := by cases a <;> cases b <;> decide
  constructor
  · rintro ⟨loop, orient⟩
    exact ⟨fun i => Bool.eq_false_iff.mpr (loop i), fun i j ne => (opp _ _).mp (orient i j ne)⟩
  · rintro ⟨loop, orient⟩
    exact ⟨fun i => Bool.eq_false_iff.mp (loop i), fun i j ne => (opp _ _).mpr (orient i j ne)⟩

/-- **A maximum score in the Boolean table certifies a king.** This uses the score
(outdegree) supplied by the tournament score-sequence API, with no unique-maximum assumption.

Source: Mande et al., [§2, Lemma 2.2, p. 8](https://arxiv.org/pdf/2402.14751v1#page=8). -/
theorem isKing_of_max_score {n : ℕ} {T : Fin n → Fin n → Bool}
    (ht : MathlibExt.GraphTheory.TournamentScoreSequenceWanted.IsTournament T) {i : Fin n}
    (hs : ∀ j, score T j ≤ score T i) : IsKing (Digraph.mk' T) i := by
  have eq (j : Fin n) : outDegree (Digraph.mk' T) j = score T j := by
    change Set.ncard {v | T j v = true} = _
    rw [Set.ncard_eq_toFinset_card]; congr 1; ext v; simp
  exact isKing_of_maximum_outDegree ((isTournament_mk'_iff T).mpr ht)
    (fun j => by simpa [eq] using hs j)

/-- **Compute the kings of a Boolean tournament table.** Retain exactly those indices
from which a direct comparison or two successive comparisons reach each rival. The loop
over targets treats the starting index as reachable with zero steps.

Source: Mande et al., [§2, p. 8](https://arxiv.org/pdf/2402.14751v1#page=8), for king
membership. The finite filter below makes no query or time complexity claim. -/
def kingFinset {n : ℕ} (T : Fin n → Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∀ j, i = j ∨ T i j = true ∨ ∃ k, T i k = true ∧ T k j = true)

/-- **The king filter returns exactly the uncovered set.** A row is retained precisely
when no rival covers it in the associated tournament digraph.

Source: Brill et al., [p. 3, uncovered set](https://arxiv.org/pdf/1911.06289v1#page=3),
for the two-step characterization. -/
theorem mem_kingFinset_iff_uncovered {n : ℕ} {T : Fin n → Fin n → Bool}
    (ht : MathlibExt.GraphTheory.TournamentScoreSequenceWanted.IsTournament T) (i : Fin n) :
    i ∈ kingFinset T ↔ ∀ j, ¬Covers (Digraph.mk' T) j i := by
  refine Iff.trans ?_ (isKing_iff_uncovered ((isTournament_mk'_iff T).mpr ht))
  simp only [kingFinset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

end Digraph.TournamentKings

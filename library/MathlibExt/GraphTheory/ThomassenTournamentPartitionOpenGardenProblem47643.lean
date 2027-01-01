/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.TransitiveSubtournament
public import MathlibExt.GraphTheory.TournamentStrongConnectivityShared

import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
import Mathlib.Order.Interval.Finset.Nat

/-!
# Strongly connected partitions of tournaments

For any nonempty list of positive connectivity requirements, `thomassenTournamentPartition_holds`
gives a connectivity threshold sufficient for a tournament to split into the prescribed parts.

The proof splits off one part at a time. Its vertices include disjoint shortest paths between
stars chosen to dominate in opposite directions, together with extra neighbors near the path ends.
Deleting a shortest path costs at most four units of connectivity in the remaining tournament.


## Attribution
Source: Open Problem Garden, Partitionning a tournament into k-strongly connected subtournaments
(node 47643; C. Thomassen),
http://www.openproblemgarden.org/op/partitionning_a_tournament_into_k_strongly_connected_subtournaments.
UnsolvedMath record UM-00003279 (`OPG-47643`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ThomassenTournamentPartitionOpenGardenProblem47643Wanted

open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted
open MathlibExt.GraphTheory.TournamentStrongConnectivityShared

/-- Thomassen's problem, answered affirmatively: for positive integers `k₁, …, k_t` (`t ≥ 1`) there
is `g` such that every strongly `g`-connected tournament `T` has a partition `V₁, …, V_t` of its
vertex set with `T[Vᵢ]` strongly `kᵢ`-connected for every `i`. -/
def thomassenTournamentPartition : Prop :=
  ∀ (t : ℕ), 0 < t → ∀ k : Fin t → ℕ, (∀ i, 0 < k i) → ∃ g : ℕ,
    ∀ (n : ℕ) (T : Fin n → Fin n → Prop), IsTournament T →
      IsStronglyKConnectedOn T Finset.univ g →
        ∃ part : Fin n → Fin t,
          ∀ i, IsStronglyKConnectedOn T (Finset.univ.filter fun v => part v = i) (k i)

open Finset

variable {n : ℕ} {T : Fin n → Fin n → Prop} {W : Finset (Fin n)}

private theorem deleteVertices {k : ℕ} {D : Finset (Fin n)} (hD : D ⊆ W)
    (h : IsStronglyKConnectedOn T W (k + D.card)) :
    IsStronglyKConnectedOn T (W \ D) k := by
  refine ⟨?_, ?_⟩
  · rw [card_sdiff_of_subset hD]
    have := h.1
    omega
  · intro S hS hs
    have hsub : D ∪ S ⊆ W := union_subset hD (hS.trans sdiff_subset)
    have hcard := card_union_le D S
    have heq : W \ (D ∪ S) = (W \ D) \ S := by
      ext v
      simp only [mem_sdiff, mem_union]
      tauto
    rw [← heq]
    exact h.2 _ hsub (by omega)

private abbrev WalkOn (T : Fin n → Fin n → Prop) (X : Finset (Fin n)) :=
  Relation.ReflTransGen fun a b => a ∈ X ∧ b ∈ X ∧ T a b

private theorem walk_closed {X : Finset (Fin n)} {P : Fin n → Prop}
    (closed : ∀ x ∈ X, ∀ y ∈ X, T x y → P x → P y)
    {x y : Fin n} (h : WalkOn T X x y) (hx : P x) : P y := by
  induction h with
  | refl => exact hx
  | tail _ edge ih => exact closed _ edge.1 _ edge.2.1 edge.2.2 ih

open scoped Classical in
private theorem outdegree_bound {g : ℕ} (tour : IsTournament T)
    (h : IsStronglyKConnectedOn T W g) {x : Fin n} (hx : x ∈ W) :
    g ≤ (W.filter fun y => T x y).card := by
  classical
  by_contra! hsmall
  let D := W.filter fun y => T x y
  have hD : D ⊆ W := filter_subset _ _
  have hx' : x ∈ W \ D := by simp [D, hx, tour.1]
  have hsize := h.1
  have hcard := card_sdiff_of_subset hD
  change D.card < g at hsmall
  have hmany : 1 < (W \ D).card := by omega
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ W \ D, y ≠ x := by
    by_contra! heq
    exact hmany.not_ge (card_le_one.mpr fun a ha b hb => (heq a ha).trans (heq b hb).symm)
  apply hxy
  apply walk_closed (P := fun v => v = x) (h := h.2 _ hD hsmall x hx' y hy) (hx := rfl)
  rintro _ _ y hy hedge rfl
  exact False.elim ((mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hedge⟩))

/-- A separating cut after deletion extends to a cut of the original tournament by removing
at most four consecutive levels from the deleted set. -/
private theorem deleteDistinctLevels {D : Finset (Fin n)} (hD : D ⊆ W)
    (tour : IsTournament T) (level : Fin n → ℕ)
    (slope : ∀ x ∈ W, ∀ y ∈ W, T x y → level y ≤ level x + 1)
    (hinj : Set.InjOn level D) {k : ℕ} (h : IsStronglyKConnectedOn T W (k + 4)) :
    IsStronglyKConnectedOn T (W \ D) k := by
  classical
  have hsize := h.1
  refine ⟨?_, ?_⟩
  · rcases D.eq_empty_or_nonempty with rfl | hd
    · simpa using (by omega : k < W.card)
    obtain ⟨x, hx, hmin⟩ := D.exists_min_image level hd
    let F := D.filter fun y => T x y
    have next (z : Fin n) (hz : z ∈ F) : level z = level x + 1 := by
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      have hlo := hmin z hz
      have hhi := slope x (hD hx) z (hD hz) he
      have hne : level z ≠ level x := fun eq => tour.1 x (hinj hz hx eq ▸ he)
      omega
    have hF : F.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
      hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1 ((next a ha).trans (next b hb).symm)
    have hsub : (W.filter fun y => T x y) ⊆ (W \ D) ∪ F := by
      intro y hy
      obtain ⟨hy, he⟩ := mem_filter.mp hy
      by_cases hd : y ∈ D
      · exact mem_union_right _ (mem_filter.mpr ⟨hd, he⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hd⟩)
    have := card_le_card hsub
    have := card_union_le (W \ D) F
    have := outdegree_bound tour h (hD hx)
    omega
  · intro S hS hs u hu v hv
    let X := (W \ D) \ S
    let B := X.filter fun b => WalkOn T X u b
    by_contra hno
    have huB : u ∈ B := mem_filter.mpr ⟨hu, .refl⟩
    have hvA : v ∈ X \ B := mem_sdiff.mpr ⟨hv, fun hvB => hno (mem_filter.mp hvB).2⟩
    obtain ⟨a, ha, hmin⟩ := (X \ B).exists_min_image level ⟨v, hvA⟩
    have subX : X ⊆ W := sdiff_subset.trans sdiff_subset
    have forward {a b} (ha : a ∈ X \ B) (hb : b ∈ B) : T a b := by
      have haX := (mem_sdiff.mp ha).1
      obtain ⟨hbX, hpath⟩ := mem_filter.mp hb
      apply (tour.2 a b (fun e => (mem_sdiff.mp ha).2 (e ▸ mem_filter.mpr ⟨hbX, hpath⟩))).mpr
      intro hba
      exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨haX, hpath.tail ⟨hbX, haX, hba⟩⟩)
    have bound {b} (hb : b ∈ B) : level b ≤ level a + 1 :=
      slope a (subX (mem_sdiff.mp ha).1) b (subX (mem_filter.mp hb).1) (forward ha hb)
    let C := D.filter fun x => level a ≤ level x + 1 ∧ level x ≤ level a + 2
    have hC : C.card ≤ 4 := by
      have hmap : C.card ≤ (Icc (level a - 1) (level a + 2)).card :=
        card_le_card_of_injOn level (fun x hx => by
          obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hx
          exact Finset.mem_Icc.mpr ⟨by omega, h₂⟩)
          (hinj.mono (filter_subset _ _))
      rw [Nat.card_Icc] at hmap
      omega
    have hCS : C ∪ S ⊆ W := union_subset ((filter_subset _ _).trans hD) (hS.trans sdiff_subset)
    have hcount := card_union_le C S
    let Y := W \ (C ∪ S)
    have inY {x} (hx : x ∈ X) : x ∈ Y := by
      obtain ⟨hd, hs⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨subX hx, fun hc => (mem_union.mp hc).elim
        (fun h => (mem_sdiff.mp hd).2 (filter_subset _ _ h)) hs⟩
    let P := fun x => x ∈ B ∨ (x ∈ D ∧ level x + 1 < level a)
    have closed : ∀ x ∈ Y, ∀ y ∈ Y, T x y → P x → P y := by
      intro x hx y hy he hxP
      have hxy := slope x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 he
      have hyS : y ∉ S := fun hys => (mem_sdiff.mp hy).2 (mem_union_right _ hys)
      rcases hxP with hb | ⟨_, hlo⟩
      · by_cases hyd : y ∈ D
        · right
          refine ⟨hyd, ?_⟩
          have hbx := bound hb
          by_contra! bad
          exact (mem_sdiff.mp hy).2 (mem_union_left _ (mem_filter.mpr ⟨hyd, bad, by omega⟩))
        · have hyX : y ∈ X := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyd⟩, hyS⟩
          obtain ⟨hxX, hp⟩ := mem_filter.mp hb
          exact Or.inl (mem_filter.mpr ⟨hyX, hp.tail ⟨hxX, hyX, he⟩⟩)
      · by_cases hyd : y ∈ D
        · right
          refine ⟨hyd, ?_⟩
          by_contra! bad
          exact (mem_sdiff.mp hy).2 (mem_union_left _ (mem_filter.mpr ⟨hyd, bad, by omega⟩))
        · left
          by_contra hyb
          have hyX : y ∈ X := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyd⟩, hyS⟩
          have := hmin y (mem_sdiff.mpr ⟨hyX, hyb⟩)
          omega
    have path := h.2 _ hCS (by omega) u (inY hu) v (inY hv)
    rcases walk_closed closed path (Or.inl huB) with hvB | ⟨hvd, _⟩
    · exact (mem_sdiff.mp hvA).2 hvB
    · exact (mem_sdiff.mp (mem_sdiff.mp hv).1).2 hvd

private theorem walk_mono {X Y : Finset (Fin n)} (h : X ⊆ Y) {a b : Fin n}
    (p : WalkOn T X a b) : WalkOn T Y a b := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨h e.1, h e.2.1, e.2.2⟩

private inductive FromSet (T : Fin n → Fin n → Prop) (W B : Finset (Fin n)) :
    ℕ → Fin n → Prop where
  | start {x} : x ∈ B → FromSet T W B 0 x
  | step {i x y} : FromSet T W B i x → y ∈ W → T x y → FromSet T W B (i + 1) y

private noncomputable def distance (T : Fin n → Fin n → Prop) (W B : Finset (Fin n))
    (v : Fin n) : ℕ := by
  classical
  exact if h : ∃ i, FromSet T W B i v then Nat.find h else 0

private theorem shortest {B : Finset (Fin n)} {y : Fin n} (h : ∃ i, FromSet T W B i y) :
    FromSet T W B (distance T W B y) y := by
  classical
  simpa only [distance, dite_eq_left h] using Nat.find_spec h

private theorem distance_le {B : Finset (Fin n)} {y : Fin n} {i : ℕ} (p : FromSet T W B i y) :
    distance T W B y ≤ i := by
  classical
  have h : ∃ j, FromSet T W B j y := ⟨i, p⟩
  simpa only [distance, dite_eq_left h] using Nat.find_min' h p

private theorem hasDistance {B : Finset (Fin n)} (c : IsStronglyConnectedOn T W)
    (hB : B ⊆ W) (hne : B.Nonempty) {v} (hv : v ∈ W) : ∃ i, FromSet T W B i v := by
  obtain ⟨b, hb⟩ := hne
  apply walk_closed (P := fun x => ∃ i, FromSet T W B i x) (h := c b (hB hb) v hv)
  · rintro _ _ _ hy he ⟨l, hl⟩
    exact ⟨l + 1, hl.step hy he⟩
  · exact ⟨0, .start hb⟩

private structure GradedPath (T : Fin n → Fin n → Prop) (W B : Finset (Fin n))
    (level : Fin n → ℕ) (y : Fin n) where
  vertices : Finset (Fin n)
  sub : vertices ⊆ W
  inj : Set.InjOn level vertices
  span : ∀ i ≤ level y, ∃ x ∈ vertices, level x = i
  bound : ∀ x ∈ vertices, level x ≤ level y
  src : Fin n
  origin : src ∈ B
  start_mem : src ∈ vertices
  last_mem : y ∈ vertices
  path : WalkOn T vertices src y

private theorem gradedPath {B : Finset (Fin n)} (hB : B ⊆ W) {l : ℕ} {y : Fin n}
    (p : FromSet T W B l y) (hl : distance T W B y = l) :
    Nonempty (GradedPath T W B (distance T W B) y) := by
  induction p with
  | @start x hx =>
    exact ⟨⟨{x}, singleton_subset_iff.mpr (hB hx), by simp,
      fun i hi => ⟨x, mem_singleton_self _, by omega⟩,
      fun _ hm => le_of_eq (congrArg _ (mem_singleton.mp hm)),
      x, hx, mem_singleton_self _, mem_singleton_self _, .refl⟩⟩
  | @step i x y prev hy edge ih =>
    have le := distance_le prev
    have lb := distance_le ((shortest ⟨i, prev⟩).step hy edge)
    have eq : distance T W B x = i := by omega
    obtain ⟨q⟩ := ih eq
    have hi : ∀ z ∈ q.vertices, distance T W B z < distance T W B y := by
      intro z hz
      have := q.bound z hz
      omega
    have hs : q.vertices ⊆ insert y q.vertices := subset_insert _ _
    refine ⟨⟨insert y q.vertices, insert_subset hy q.sub, ?_, ?_, ?_, q.src, q.origin,
      hs q.start_mem, mem_insert_self .., (walk_mono hs q.path).tail
        ⟨hs q.last_mem, mem_insert_self .., edge⟩⟩⟩
    · rintro u hu v hv huv
      rcases mem_insert.mp hu with eu | hu'
      · rcases mem_insert.mp hv with ev | hv'
        · exact eu.trans ev.symm
        · have := hi _ hv'
          rw [eu] at huv
          omega
      · rcases mem_insert.mp hv with ev | hv'
        · have := hi _ hu'
          rw [ev] at huv
          omega
        · exact q.inj hu' hv' huv
    · intro j hj
      by_cases h : j = distance T W B y
      · exact ⟨y, mem_insert_self .., h.symm⟩
      · obtain ⟨z, hz, ez⟩ := q.span j (by omega)
        exact ⟨z, hs hz, ez⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · rfl
      · exact (hi z hz).le

private structure Connection (T : Fin n → Fin n → Prop) (k : ℕ) where
  vertices : Finset (Fin n)
  src : Fin n
  dst : Fin n
  start_mem : src ∈ vertices
  last_mem : dst ∈ vertices
  path : WalkOn T vertices src dst
  ends : Finset (Fin n)
  ends_sub : ends ⊆ vertices
  small : ends.card ≤ 2 * (k + 1)
  back : ∀ x ∈ vertices, x ∉ ends → ∃ U ⊆ ends, U.card = k ∧ ∀ u ∈ U, T x u
  ahead : ∀ x ∈ vertices, x ∉ ends → ∃ U ⊆ ends, U.card = k ∧ ∀ u ∈ U, T u x

/-- Only a bounded number of vertices near the two ends of a shortest path need protection.
Tournament arcs skipping a level point backwards, giving each middle vertex both kinds of
neighbors among the ends. -/
private theorem extractConnection {B A : Finset (Fin n)} (hB : B ⊆ W) (hA : A ⊆ W)
    (bne : B.Nonempty) (ane : A.Nonempty) (tour : IsTournament T) (k g : ℕ)
    (h : IsStronglyKConnectedOn T W (g + 4)) :
    ∃ c : Connection T k, c.vertices ⊆ W ∧ c.src ∈ B ∧ c.dst ∈ A ∧
      (∀ x ∈ c.vertices, x ∈ B → x = c.src) ∧ (∀ x ∈ c.vertices, x ∈ A → x = c.dst) ∧
      IsStronglyKConnectedOn T (W \ c.vertices) g := by
  classical
  let d := distance T W B
  have strong : IsStronglyConnectedOn T W := by simpa using h.2 ∅ (empty_subset _) (by simp)
  have reachable {v} (hv : v ∈ W) := hasDistance strong hB bne hv
  have slope (x : Fin n) (hx : x ∈ W) (y : Fin n) (hy : y ∈ W) (he : T x y) :
      d y ≤ d x + 1 := distance_le ((shortest (reachable hx)).step hy he)
  obtain ⟨a, ha, hmin⟩ := A.exists_min_image d ane
  obtain ⟨q⟩ := gradedPath hB (shortest (reachable (hA ha))) rfl
  let P := q.vertices
  let L := P.filter fun x => d x ≤ k
  let H := P.filter fun x => d a ≤ d x + k
  have scard (F : Finset (Fin n)) (hF : F ⊆ P) (I : Finset ℕ) (hI : ∀ x ∈ F, d x ∈ I) :
      F.card ≤ I.card := card_le_card_of_injOn _ hI (q.inj.mono hF)
  have cnt (I : Finset ℕ) (hi : ∀ i ∈ I, i ≤ d a) :
      (P.filter fun x => d x ∈ I).card = I.card := by
    let U := P.filter fun x => d x ∈ I
    have heq : U.image d = I := by
      ext j
      constructor
      · rintro hj
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
        exact (mem_filter.mp hv).2
      · intro hj
        obtain ⟨v, hv, hval⟩ := q.span j (hi _ hj)
        change d v = j at hval
        exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hval.symm ▸ hj⟩, hval⟩
    exact (card_image_of_injOn (q.inj.mono (filter_subset _ _))).symm.trans (congrArg card heq)
  have hL : L.card ≤ k + 1 := by
    have := scard L (filter_subset _ _) (range (k + 1))
      (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2))
    simpa using this
  have hH : H.card ≤ k + 1 := by
    have hle := scard H (filter_subset _ _) (Icc (d a - k) (d a)) (fun x hx =>
      mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr (mem_filter.mp hx).2, q.bound x (mem_filter.mp hx).1⟩)
    rw [Nat.card_Icc] at hle
    omega
  have hbwd {x y} (hx : x ∈ P) (hy : y ∈ P) (hl : d y + 1 < d x) : T x y := by
    apply (tour.2 _ _ (by rintro rfl; omega)).mpr
    intro he
    have := slope y (q.sub hy) x (q.sub hx) he
    omega
  have fromB {v} (hv : v ∈ B) : d v = 0 := Nat.eq_zero_of_le_zero (distance_le (.start hv))
  refine ⟨⟨P, q.src, a, q.start_mem, q.last_mem, q.path, L ∪ H,
    union_subset (filter_subset _ _) (filter_subset _ _), ?_, ?_, ?_⟩, q.sub, q.origin, ha,
    fun x hx hxb => q.inj hx q.start_mem ((fromB hxb).trans (fromB q.origin).symm),
    fun x hx hxa => q.inj hx q.last_mem ((q.bound x hx).antisymm (hmin _ hxa)),
    deleteDistinctLevels q.sub tour d slope q.inj h⟩
  · have := card_union_le L H
    omega
  · intro x hx hne
    have hlo : k < d x := by
      by_contra! bad
      exact hne (mem_union_left H (mem_filter.mpr ⟨hx, bad⟩))
    have hdx := q.bound x hx
    change d x ≤ d a at hdx
    refine ⟨P.filter fun u => d u ∈ range k, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨hz, hj⟩ := mem_filter.mp hz
      exact mem_union_left H (mem_filter.mpr ⟨hz, (mem_range.mp hj).le⟩)
    · rw [cnt _ (by intro j hj; have := mem_range.mp hj; omega), card_range]
    · intro z hz
      obtain ⟨hz, hj⟩ := mem_filter.mp hz
      have := mem_range.mp hj
      exact hbwd hx hz (by omega)
  · intro x hx hne
    have hhi : d x + k < d a := by
      by_contra! bad
      exact hne (mem_union_right L (mem_filter.mpr ⟨hx, bad⟩))
    let I := Ioc (d a - k) (d a)
    refine ⟨P.filter fun u => d u ∈ I, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨hz, hj⟩ := mem_filter.mp hz
      obtain ⟨hlo, _⟩ := mem_Ioc.mp hj
      exact mem_union_right L (mem_filter.mpr ⟨hz, by omega⟩)
    · rw [cnt _ (fun _ hj => (mem_Ioc.mp hj).2)]
      simp only [Nat.card_Ioc]
      omega
    · intro z hz
      obtain ⟨hz, hj⟩ := mem_filter.mp hz
      obtain ⟨hlo, _⟩ := mem_Ioc.mp hj
      exact hbwd hz hx (by omega)

private noncomputable def predecessors (T : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (v : Fin n) : Finset (Fin n) := by
  classical
  exact U.filter fun w => T w v

private theorem flipTournament (tour : IsTournament T) : IsTournament (flip T) :=
  ⟨tour.1, fun a b hab => tour.2 b a hab.symm⟩

private theorem halfPredecessors (tour : IsTournament T) {U : Finset (Fin n)} (hne : U.Nonempty) :
    ∃ x ∈ U, 2 * (predecessors T U x).card ≤ U.card := by
  classical
  let R (i j : Fin n) := decide (T j i)
  have hr : MathlibExt.GraphTheory.TournamentScoreSequenceWanted.IsTournament R := by
    refine ⟨fun i => by simp [R, tour.1], fun i j hij => ?_⟩
    by_cases h : T i j <;> simp [R, tour.2 j i hij.symm, h]
  have hsum := MathlibExt.GraphTheory.TournamentScoreSequenceWanted.sum_card_filter_eq_choose hr U
  simp only [R, decide_eq_true_eq] at hsum
  change ∑ i ∈ U, (predecessors T U i).card = U.card.choose 2 at hsum
  by_contra! bad
  have sums := Finset.sum_lt_sum_of_nonempty (g := fun i => 2 * (predecessors T U i).card) hne bad
  rw [sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum, Nat.choose_two_right] at sums
  simp only [Nat.cast_id] at sums
  have := Nat.div_mul_le_self (U.card * (U.card - 1)) 2
  have := Nat.mul_le_mul_left U.card (Nat.sub_le U.card 1)
  omega

private structure Star (n : ℕ) where
  vertices : Finset (Fin n)
  root : Fin n
  root_mem : root ∈ vertices

private def Star.outward (s : Star n) (T : Fin n → Fin n → Prop) :=
  ∀ x ∈ s.vertices, x = s.root ∨ T s.root x

private noncomputable def missed (T : Fin n → Fin n → Prop) (U : Finset (Fin n)) (s : Star n) :
    Finset (Fin n) := by
  classical
  exact U.filter fun v => v ∉ s.vertices ∧ ∀ x ∈ s.vertices, ¬T x v

private theorem missed_iff {U : Finset (Fin n)} {s : Star n} {v : Fin n} :
    v ∈ missed T U s ↔ v ∈ U ∧ v ∉ s.vertices ∧ ∀ x ∈ s.vertices, ¬T x v := by
  classical
  simp [missed]

private theorem refineStar (tour : IsTournament T) (U : Finset (Fin n)) (s : Star n)
    (hs : s.vertices ⊆ U) (ho : s.outward T) (r : ℕ) :
    ∃ s' : Star n, s'.vertices ⊆ U ∧ s'.outward T ∧ s'.vertices.card ≤ s.vertices.card + r ∧
      2 ^ r * (missed T U s').card ≤ (missed T U s).card := by
  classical
  induction r generalizing s with
  | zero => exact ⟨s, hs, ho, by simp, by simp⟩
  | succ r ih =>
    rcases (missed T U s).eq_empty_or_nonempty with hempty | hne
    · exact ⟨s, hs, ho, by omega, by simp [hempty]⟩
    obtain ⟨x, hx, half⟩ := halfPredecessors tour hne
    obtain ⟨hxU, hxs, hno⟩ := missed_iff.mp hx
    let s' : Star n := ⟨insert x s.vertices, x, mem_insert_self ..⟩
    have ho' : s'.outward T := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr ((tour.2 x y (fun e => hxs (e ▸ hy))).mpr (hno y hy))
    have hsub : missed T U s' ⊆ predecessors T (missed T U s) x := by
      intro v hv
      obtain ⟨hvU, hv', hn⟩ := missed_iff.mp hv
      have hvx : v ≠ x := fun e => hv' (e ▸ mem_insert_self ..)
      refine mem_filter.mpr ⟨missed_iff.mpr ⟨hvU, fun hm => hv' (mem_insert_of_mem hm), ?_⟩,
        (tour.2 v x hvx).mpr (hn x (mem_insert_self ..))⟩
      exact fun y hy => hn y (mem_insert_of_mem hy)
    obtain ⟨p, hp, hpo, hpc, hpf⟩ := ih s' (insert_subset hxU hs) ho'
    have hsc : s'.vertices.card = s.vertices.card + 1 := card_insert_of_notMem hxs
    refine ⟨p, hp, hpo, by omega, ?_⟩
    calc
      2 ^ (r + 1) * (missed T U p).card = 2 * (2 ^ r * (missed T U p).card) := by ring
      _ ≤ 2 * (missed T U s').card := Nat.mul_le_mul_left _ hpf
      _ ≤ 2 * (predecessors T (missed T U s) x).card := Nat.mul_le_mul_left _ (card_le_card hsub)
      _ ≤ _ := half

/-- Starting at a vertex of minimum indegree bounds the missed set relative to every indegree.
Each extension halves the current missed set. -/
private theorem findStar (tour : IsTournament T) {U : Finset (Fin n)} (hne : U.Nonempty) (r : ℕ) :
    ∃ s : Star n, s.vertices ⊆ U ∧ s.outward T ∧ s.vertices.card ≤ r + 1 ∧
      ∀ v ∈ U, 2 ^ r * (missed T U s).card ≤ (predecessors T U v).card := by
  classical
  obtain ⟨x, hx, hmin⟩ := U.exists_min_image (fun y => (predecessors T U y).card) hne
  let s : Star n := ⟨{x}, x, mem_singleton_self _⟩
  have hm : missed T U s ⊆ predecessors T U x := by
    intro y hy
    obtain ⟨hy, hne, hn⟩ := missed_iff.mp hy
    refine mem_filter.mpr ⟨hy, (tour.2 y x (fun e => hne (e ▸ s.root_mem))).mpr ?_⟩
    exact hn x s.root_mem
  obtain ⟨p, hp, ho, hc, hd⟩ := refineStar tour U s (singleton_subset_iff.mpr hx)
    (fun _ hy => Or.inl (mem_singleton.mp hy)) r
  refine ⟨p, hp, ho, by simpa [s, Nat.add_comm] using hc, fun v hv => ?_⟩
  exact hd.trans ((card_le_card hm).trans (hmin v hv))

private theorem starFamily (tour : IsTournament T) {U : Finset (Fin n)} (r m : ℕ)
    (hsize : m * (r + 1) ≤ U.card) :
    ∃ (G E : Finset (Fin n)) (F : Finset (Star n)),
      G ⊆ U ∧ G.card ≤ m * (r + 1) ∧ F.card = m ∧
      (∀ s ∈ F, s.vertices ⊆ G ∧ s.outward T) ∧
      (∀ s ∈ F, ∀ t ∈ F, s ≠ t → Disjoint s.vertices t.vertices) ∧
      (∀ v ∈ U \ G, 2 ^ r * E.card ≤ m * (predecessors T U v).card) ∧
      ∀ v ∈ U \ G, v ∉ E → ∀ s ∈ F, ∃ x ∈ s.vertices, T x v := by
  classical
  induction m generalizing U with
  | zero => exact ⟨∅, ∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hsize
    obtain ⟨s, hs, ho, hc, hmiss⟩ := findStar tour (card_pos.mp (by omega : 0 < U.card)) r
    have hcard := card_sdiff_of_subset hs
    obtain ⟨G, E, F, hG, hgc, hFc, hF, dis, bound, covers⟩ :=
      ih (U := U \ s.vertices) (by omega)
    have hd : Disjoint s.vertices G := disjoint_left.mpr fun x hx h => (mem_sdiff.mp (hG h)).2 hx
    have hnot : s ∉ F := fun h => disjoint_left.mp hd s.root_mem ((hF s h).1 s.root_mem)
    let M := missed T U s
    refine ⟨s.vertices ∪ G, M ∪ E, insert s F, union_subset hs (hG.trans sdiff_subset), ?_,
      by simp [hnot, hFc], ?_, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]
      have := card_union_le s.vertices G
      omega
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨subset_union_left, ho⟩
      · exact ⟨(hF _ hz).1.trans subset_union_right, (hF _ hz).2⟩
    · intro z hz t ht hzt
      rcases mem_insert.mp hz with ez | hz'
      · subst z
        rcases mem_insert.mp ht with et | ht'
        · exact (hzt et.symm).elim
        · exact hd.mono_right (hF t ht').1
      · rcases mem_insert.mp ht with et | ht'
        · subst t
          exact hd.symm.mono_left (hF z hz').1
        · exact dis _ hz' _ ht' hzt
    · intro v hv
      obtain ⟨hvU, hvG⟩ := mem_sdiff.mp hv
      have hv' := mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨hvU, fun h => hvG (mem_union_left G h)⟩, fun h => hvG (mem_union_right _ h)⟩
      have hpred : predecessors T (U \ s.vertices) v ⊆ predecessors T U v := by
        exact filter_subset_filter _ sdiff_subset
      calc
        2 ^ r * (M ∪ E).card ≤ 2 ^ r * (M.card + E.card) :=
          Nat.mul_le_mul_left _ (card_union_le ..)
        _ = 2 ^ r * M.card + 2 ^ r * E.card := Nat.mul_add ..
        _ ≤ (predecessors T U v).card + m * (predecessors T U v).card :=
          Nat.add_le_add (hmiss _ hvU) ((bound _ hv').trans
            (Nat.mul_le_mul_left _ (card_le_card hpred)))
        _ = _ := by rw [Nat.succ_mul, Nat.add_comm]
    · intro v hv hem z hz
      obtain ⟨hvU, hvG⟩ := mem_sdiff.mp hv
      have hv' := mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨hvU, fun h => hvG (mem_union_left G h)⟩, fun h => hvG (mem_union_right _ h)⟩
      rcases mem_insert.mp hz with rfl | hz
      · by_contra! hno
        exact hem (mem_union_left _ (missed_iff.mpr ⟨hvU, (mem_sdiff.mp (mem_sdiff.mp hv').1).2,
          hno⟩))
      · exact covers _ hv' (fun h => hem (mem_union_right _ h)) _ hz

private structure Bridge (T : Fin n → Fin n → Prop) (k : ℕ) where
  left : Star n
  right : Star n
  route : Connection T k
  src_eq : route.src = left.root
  dst_eq : route.dst = right.root

private def Bridge.support {k : ℕ} (c : Bridge T k) :=
  c.left.vertices ∪ c.right.vertices ∪ c.route.vertices

private theorem diff_union (X Y Z : Finset (Fin n)) : X \ (Y ∪ Z) = (X \ Y) \ Z := by
  ext x
  simp only [mem_union, mem_sdiff]
  tauto

private theorem packRoutes {V : Finset (Fin n)} {B A : Finset (Star n)} (k m g : ℕ)
    (bc : B.card = m) (ac : A.card = m)
    (bd : ∀ s ∈ B, ∀ t ∈ B, s ≠ t → Disjoint s.vertices t.vertices)
    (ad : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → Disjoint s.vertices t.vertices)
    (ba : ∀ s ∈ B, ∀ t ∈ A, Disjoint s.vertices t.vertices)
    (broot : ∀ s ∈ B, s.root ∈ V) (aroot : ∀ s ∈ A, s.root ∈ V)
    (bv : ∀ s ∈ B, ∀ x ∈ s.vertices, x ∈ V → x = s.root)
    (av : ∀ s ∈ A, ∀ x ∈ s.vertices, x ∈ V → x = s.root)
    (tour : IsTournament T) (strong : IsStronglyKConnectedOn T V (g + 4 * m)) :
    ∃ C : Finset (Bridge T k), C.card = m ∧
      (∀ c ∈ C, c.left ∈ B ∧ c.right ∈ A ∧ c.route.vertices ⊆ V) ∧
      (∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint c.support d.support) ∧
      IsStronglyKConnectedOn T (V \ C.biUnion (fun c => c.route.vertices)) g := by
  classical
  induction m generalizing V B A with
  | zero => exact ⟨∅, by simp, by simp, by simp, by simpa using strong⟩
  | succ m ih =>
    let roots (F : Finset (Star n)) := F.image Star.root
    have bne : B.Nonempty := card_pos.mp (by omega)
    have ane : A.Nonempty := card_pos.mp (by omega)
    have hstrong : IsStronglyKConnectedOn T V ((g + 4 * m) + 4) := by
      simpa only [Nat.mul_succ, Nat.add_assoc] using strong
    obtain ⟨p, pv, ps, pt, noB, noA, pr⟩ := extractConnection
      (B := roots B) (A := roots A) (image_subset_iff.mpr broot) (image_subset_iff.mpr aroot)
      (bne.image _) (ane.image _) tour k _ hstrong
    obtain ⟨b, hb, eb⟩ := mem_image.mp ps
    obtain ⟨a, ha, ea⟩ := mem_image.mp pt
    let c : Bridge T k := ⟨b, a, p, eb.symm, ea.symm⟩
    have br {t} (ht : t ∈ B.erase b) : t.root ∉ p.vertices := by
      obtain ⟨hne, ht⟩ := mem_erase.mp ht
      intro hm
      have eq := noB _ hm (mem_image_of_mem _ ht)
      exact disjoint_left.mp (bd t ht b hb hne) t.root_mem ((eq.trans eb.symm).symm ▸ b.root_mem)
    have ar {t} (ht : t ∈ A.erase a) : t.root ∉ p.vertices := by
      obtain ⟨hne, ht⟩ := mem_erase.mp ht
      intro hm
      have eq := noA _ hm (mem_image_of_mem _ ht)
      exact disjoint_left.mp (ad t ht a ha hne) t.root_mem ((eq.trans ea.symm).symm ▸ a.root_mem)
    obtain ⟨F, fc, valid, sep, rest⟩ := ih (B := B.erase b) (A := A.erase a)
      (by rw [card_erase_of_mem hb, bc]; omega) (by rw [card_erase_of_mem ha, ac]; omega)
      (fun _ h _ h' => bd _ (mem_of_mem_erase h) _ (mem_of_mem_erase h'))
      (fun _ h _ h' => ad _ (mem_of_mem_erase h) _ (mem_of_mem_erase h'))
      (fun _ h _ h' => ba _ (mem_of_mem_erase h) _ (mem_of_mem_erase h'))
      (fun t ht => mem_sdiff.mpr ⟨broot t (mem_of_mem_erase ht), br ht⟩)
      (fun t ht => mem_sdiff.mpr ⟨aroot t (mem_of_mem_erase ht), ar ht⟩)
      (fun _ h _ hx hv => bv _ (mem_of_mem_erase h) _ hx (mem_sdiff.mp hv).1)
      (fun _ h _ hx hv => av _ (mem_of_mem_erase h) _ hx (mem_sdiff.mp hv).1) pr
    have cnot : c ∉ F := fun h => (mem_erase.mp (valid c h).1).1 rfl
    have dis {d} (hd : d ∈ F) : Disjoint c.support d.support := by
      obtain ⟨hl, hr, hv⟩ := valid d hd
      have hdl := mem_of_mem_erase hl
      have hdr := mem_of_mem_erase hr
      have lb : Disjoint b.vertices d.left.vertices := (bd _ hdl _ hb (mem_erase.mp hl).1).symm
      have la : Disjoint a.vertices d.right.vertices := (ad _ hdr _ ha (mem_erase.mp hr).1).symm
      refine disjoint_left.mpr fun {x} hx hy => ?_
      rcases mem_union.mp hy with hy | hp
      · rcases mem_union.mp hy with hl' | hr'
        · rcases mem_union.mp hx with hx | hx
          · rcases mem_union.mp hx with hx | hx
            · exact disjoint_left.mp lb hx hl'
            · exact disjoint_left.mp (ba _ hdl _ ha) hl' hx
          · exact br hl (bv _ hdl _ hl' (pv hx) ▸ hx)
        · rcases mem_union.mp hx with hx | hx
          · rcases mem_union.mp hx with hx | hx
            · exact disjoint_left.mp (ba _ hb _ hdr) hx hr'
            · exact disjoint_left.mp la hx hr'
          · exact ar hr (av _ hdr _ hr' (pv hx) ▸ hx)
      · obtain ⟨xin, xout⟩ := mem_sdiff.mp (hv hp)
        rcases mem_union.mp hx with hx | hx
        · rcases mem_union.mp hx with hx | hx
          · exact xout ((bv _ hb _ hx xin).trans eb ▸ p.start_mem)
          · exact xout ((av _ ha _ hx xin).trans ea ▸ p.last_mem)
        · exact xout hx
    refine ⟨insert c F, by simp [cnot, fc], ?_, ?_, ?_⟩
    · intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact ⟨hb, ha, pv⟩
      · obtain ⟨hl, hr, hv⟩ := valid d hd
        exact ⟨mem_of_mem_erase hl, mem_of_mem_erase hr, hv.trans sdiff_subset⟩
    · intro d hd e he hne
      rcases mem_insert.mp hd with eq | hd'
      · subst d
        exact dis ((mem_insert.mp he).resolve_left hne.symm)
      · rcases mem_insert.mp he with rfl | he'
        · exact (dis hd').symm
        · exact sep _ hd' _ he' hne
    · simpa only [biUnion_insert, diff_union] using rest

private def prependPart {m : ℕ} (D : Finset (Fin n)) (part : Fin n → Fin m)
    (v : Fin n) : Fin (m + 1) := if v ∈ D then 0 else (part v).succ

private theorem prependPart_zero {m : ℕ} {D : Finset (Fin n)} (hD : D ⊆ W)
    (part : Fin n → Fin m) :
    (W.filter fun v => prependPart D part v = 0) = D := by
  ext v
  by_cases hv : v ∈ D
  · simp [prependPart, hv, hD hv]
  · simp [prependPart, hv]

private theorem prependPart_succ {m : ℕ} (D : Finset (Fin n))
    (part : Fin n → Fin m) (i : Fin m) :
    (W.filter fun v => prependPart D part v = i.succ) =
      (W \ D).filter fun v => part v = i := by
  ext v
  simp only [mem_filter, mem_sdiff]
  by_cases hv : v ∈ D <;> simp [prependPart, hv, Ne.symm (Fin.succ_ne_zero i)]

private theorem connectivity_mono {j k : ℕ} (h : IsStronglyKConnectedOn T W k) (hle : j ≤ k) :
    IsStronglyKConnectedOn T W j :=
  ⟨hle.trans_lt h.1, fun S hS hcard => h.2 S hS (hcard.trans_le hle)⟩

private def Fans (R : Fin n → Fin n → Prop) (k : ℕ) (X Y : Finset (Fin n)) :=
  ∀ x ∈ X, ∃ F ⊆ Y, F.card = k ∧ ∀ y ∈ F, R x y

private def Protected (R : Fin n → Fin n → Prop) (k : ℕ) (H Good : Finset (Fin n)) :=
  ∀ P : Fin n → Prop, (∀ x ∈ H, x ∈ Good → P x) →
    (∀ x ∈ H, ∀ F ⊆ H, F.card = k → (∀ y ∈ F, R x y ∧ P y) → P x) → ∀ x ∈ H, P x

open scoped Classical in
private theorem selectFans (R : Fin n → Fin n → Prop) (k : ℕ) (X Y : Finset (Fin n))
    (room : ∀ x ∈ X, k ≤ (Y.filter (R x)).card) :
    ∃ A ⊆ Y, A.card ≤ X.card * k ∧ Fans R k X A := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simp, by simp [Fans]⟩
  | @insert x X hx ih =>
    obtain ⟨A, hA, hcard, hf⟩ := ih (fun v hv => room v (mem_insert_of_mem hv))
    obtain ⟨F, hF, hc⟩ := exists_subset_card_eq (room x (mem_insert_self ..))
    refine ⟨F ∪ A, union_subset (hF.trans (filter_subset ..)) hA, ?_, ?_⟩
    · rw [card_insert_of_notMem hx, Nat.succ_mul]
      have := card_union_le F A
      omega
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨F, subset_union_left, hc, fun y hy => (mem_filter.mp (hF hy)).2⟩
      obtain ⟨U, hu, hc, he⟩ := hf v hv
      exact ⟨U, hu.trans subset_union_right, hc, he⟩

private theorem Fans.propagate {R : Fin n → Fin n → Prop} {k : ℕ} {X Y H : Finset (Fin n)}
    {P : Fin n → Prop} (h : Fans R k X Y) (hx : X ⊆ H) (hy : Y ⊆ H)
    (closed : ∀ x ∈ H, ∀ F ⊆ H, F.card = k → (∀ y ∈ F, R x y ∧ P y) → P x)
    (base : ∀ y ∈ Y, P y) : ∀ x ∈ X, P x := by
  intro x hmem
  obtain ⟨F, hF, hc, he⟩ := h x hmem
  exact closed x (hx hmem) F (hF.trans hy) hc (fun y h => ⟨he y h, base y (hF h)⟩)

private def extraBound (k x : ℕ) :=
  let y := x * k + x * k
  x + y + y * k + y * k + y * k * k

open scoped Classical in
/-- The first layer of neighbors leaves the stars. In one direction the next layer can reach
vertices good in both directions. In the other direction it reaches vertices good in that
direction, which need just one more layer to reach vertices good in both directions. -/
private theorem protectAsym (R L : Fin n → Fin n → Prop) (k : ℕ)
    (X U A B : Finset (Fin n)) (xw : X ⊆ W) (uw : U ⊆ W) (au : A ⊆ U) (bu : B ⊆ U)
    (r₀ : ∀ x ∈ X, k ≤ (U.filter (R x)).card)
    (l₀ : ∀ x ∈ X, k ≤ (U.filter (L x)).card)
    (r : ∀ x ∈ U, k ≤ ((A ∩ B).filter (R x)).card)
    (l : ∀ x ∈ U, k ≤ (B.filter (L x)).card) :
    ∃ H ⊆ W, X ⊆ H ∧ H.card ≤ extraBound k X.card ∧ Protected R k H A ∧ Protected L k H B := by
  classical
  obtain ⟨Yr, yr, cyr, fyr⟩ := selectFans R k X U r₀
  obtain ⟨Yl, yl, cyl, fyl⟩ := selectFans L k X U l₀
  let Y := Yr ∪ Yl
  have yu : Y ⊆ U := union_subset yr yl
  obtain ⟨Zr, zr, czr, fzr⟩ := selectFans R k Y (A ∩ B) (fun x h => r x (yu h))
  obtain ⟨Zl, zl, czl, fzl⟩ := selectFans L k Y B (fun x h => l x (yu h))
  obtain ⟨D, d, cd, fd⟩ := selectFans R k Zl (A ∩ B) (fun x h => r x (bu (zl h)))
  let H := X ∪ Y ∪ Zr ∪ Zl ∪ D
  have subsets : X ⊆ H ∧ Y ⊆ H ∧ Zr ⊆ H ∧ Zl ⊆ H ∧ D ⊆ H := by
    simp only [H, subset_iff, mem_union]
    tauto
  obtain ⟨xh, yh, zrh, zlh, dh⟩ := subsets
  refine ⟨H, ?_, xh, ?_, ?_, ?_⟩
  · exact union_subset (union_subset (union_subset (union_subset xw (yu.trans uw))
      (zr.trans (inter_subset_left.trans (au.trans uw)))) (zl.trans (bu.trans uw)))
      (d.trans (inter_subset_left.trans (au.trans uw)))
  · have cy : Y.card ≤ X.card * k + X.card * k := (card_union_le Yr Yl).trans (by omega)
    have cz := Nat.mul_le_mul_right k cy
    have cd' := Nat.mul_le_mul_right k (czl.trans cz)
    have := card_union_le X Y
    have := card_union_le (X ∪ Y) Zr
    have := card_union_le (X ∪ Y ∪ Zr) Zl
    have := card_union_le (X ∪ Y ∪ Zr ∪ Zl) D
    dsimp only [H, extraBound]
    omega
  · intro P base closed
    have pzr := fun z hz => base z (zrh hz) (mem_inter.mp (zr hz)).1
    have pd := fun z hz => base z (dh hz) (mem_inter.mp (d hz)).1
    have pzl := fd.propagate zlh dh closed pd
    have py := fzr.propagate yh zrh closed pzr
    have iy : Yr ⊆ Y := subset_union_left
    have px := fyr.propagate xh (iy.trans yh) closed (fun z hz => py z (iy hz))
    intro z hz
    rcases mem_union.mp hz with h | h
    · rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact (mem_union.mp h).elim (px z) (py z)
        · exact pzr z h
      · exact pzl z h
    · exact pd z h
  · intro P base closed
    have pzl := fun z hz => base z (zlh hz) (zl hz)
    have py := fzl.propagate yh zlh closed pzl
    have iy : Yl ⊆ Y := subset_union_right
    have px := fyl.propagate xh (iy.trans yh) closed (fun z hz => py z (iy hz))
    intro z hz
    rcases mem_union.mp hz with h | h
    · rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact (mem_union.mp h).elim (px z) (py z)
        · exact base z (zrh h) (mem_inter.mp (zr h)).2
      · exact pzl z h
    · exact base z (dh h) (mem_inter.mp (d h)).2

private theorem reverseWalk {X : Finset (Fin n)} {x y : Fin n} (p : WalkOn T X x y) :
    WalkOn (flip T) X y x := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact (Relation.ReflTransGen.single ⟨e.2.1, e.1, e.2.2⟩).trans ih

private theorem reverseStrong {g : ℕ} (h : IsStronglyKConnectedOn T W g) :
    IsStronglyKConnectedOn (flip T) W g :=
  ⟨h.1, fun S hs hc x hx y hy => reverseWalk (h.2 S hs hc y hy x hx)⟩

open scoped Classical in
private theorem filterLoss (U M : Finset (Fin n)) (p : Fin n → Prop) :
    (U.filter p).card ≤ ((U \ M).filter p).card + M.card := by
  classical
  apply (card_le_card (t := (U \ M).filter p ∪ M) ?_).trans (card_union_le ..)
  intro x hx
  by_cases h : x ∈ M
  · exact mem_union_right _ h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hx).1, h⟩,
      (mem_filter.mp hx).2⟩)

open scoped Classical in
private theorem protectVertices {k : ℕ} {X G E F : Finset (Fin n)}
    (xw : X ⊆ W) (tour : IsTournament T) {g : ℕ} (h : IsStronglyKConnectedOn T W g)
    (slack : 2 * (k + G.card) ≤ g)
    (eo : ∀ x ∈ W \ G, 4 * E.card ≤ (W.filter (T x)).card)
    (ei : ∀ x ∈ W \ G, 4 * F.card ≤ (W.filter (flip T x)).card) :
    ∃ H ⊆ W, X ⊆ H ∧ H.card ≤ extraBound k X.card ∧
      Protected T k H ((W \ G) \ E) ∧ Protected (flip T) k H ((W \ G) \ F) := by
  classical
  let U := W \ G
  let A := U \ E
  let B := U \ F
  have slack' (R : Fin n → Fin n → Prop) (hh : IsStronglyKConnectedOn R W g)
      (hr : IsTournament R) (x : Fin n) (hx : x ∈ W) :
      2 * (k + G.card) ≤ (W.filter (R x)).card := slack.trans (outdegree_bound hr hh hx)
  have deg := slack' T h tour
  have rev := slack' (flip T) (reverseStrong h) (flipTournament tour)
  have free (p : Fin n → Prop) (hh : 2 * (k + G.card) ≤ (W.filter p).card) :
      k ≤ (U.filter p).card := by
    have := filterLoss W G p
    dsimp [U]
    omega
  have room (p : Fin n → Prop) (M N : Finset (Fin n))
      (hh : 2 * (k + G.card) ≤ (W.filter p).card)
      (hm : 4 * M.card ≤ (W.filter p).card) (hn : N.card ≤ M.card) :
      k ≤ (((U \ M) \ N).filter p).card := by
    have h₁ := filterLoss W G p
    change (W.filter p).card ≤ (U.filter p).card + G.card at h₁
    have := filterLoss U M p
    have := filterLoss (U \ M) N p
    omega
  have alone (p : Fin n → Prop) (M : Finset (Fin n))
      (hh : 2 * (k + G.card) ≤ (W.filter p).card)
      (hm : 4 * M.card ≤ (W.filter p).card) : k ≤ ((U \ M).filter p).card := by
    simpa using room p M ∅ hh hm (by simp)
  have interDiff (M N : Finset (Fin n)) : (U \ M) ∩ (U \ N) = (U \ M) \ N := by
    ext x
    simp only [mem_inter, mem_sdiff]
    tauto
  have r₀ := fun x hx => free _ (deg x (xw hx))
  have l₀ := fun x hx => free _ (rev x (xw hx))
  by_cases hc : F.card ≤ E.card
  · apply protectAsym T (flip T) k X U A B xw sdiff_subset sdiff_subset sdiff_subset r₀ l₀
    · intro x hx
      rw [show A ∩ B = _ from interDiff E F]
      exact room _ E F (deg x (sdiff_subset hx)) (eo x hx) hc
    · exact fun x hx => alone _ F (rev x (sdiff_subset hx)) (ei x hx)
  · obtain ⟨H, hw, xh, hcard, left, right⟩ := protectAsym (flip T) T k X U B A
      xw sdiff_subset sdiff_subset sdiff_subset l₀ r₀ (fun x hx => by
        rw [show B ∩ A = _ from interDiff F E]
        exact room _ F E (rev x (sdiff_subset hx)) (ei x hx) (by omega))
      (fun x hx => alone _ E (deg x (sdiff_subset hx)) (eo x hx))
    exact ⟨H, hw, xh, hcard, right, left⟩

private theorem surviving {α : Type*} {F S : Finset α} (h : S.card < F.card) :
    ∃ x ∈ F, x ∉ S := by
  by_contra! bad
  exact h.not_ge (card_le_card bad)

private structure Network (T : Fin n → Fin n → Prop) (k : ℕ) where
  bridges : Finset (Bridge T k)
  count : bridges.card = k + 1
  dis : ∀ c ∈ bridges, ∀ d ∈ bridges, c ≠ d → Disjoint c.support d.support

private theorem Network.intact {k : ℕ} (N : Network T k) (S : Finset (Fin n))
    (hs : S.card < N.bridges.card) : ∃ c ∈ N.bridges, Disjoint c.support S := by
  classical
  by_contra! allHit
  have hit c (hc : c ∈ N.bridges) : ∃ x, x ∈ c.support ∧ x ∈ S :=
    not_disjoint_iff.mp (allHit c hc)
  let f (c : Bridge T k) := if h : c ∈ N.bridges then (hit c h).choose else c.route.src
  have hf c (hc : c ∈ N.bridges) : f c ∈ c.support ∧ f c ∈ S := by
    simpa only [f, dite_eq_left hc] using (hit c hc).choose_spec
  apply hs.not_ge (card_le_card_of_injOn f (fun c hc => (hf c hc).2) ?_)
  intro c hc d hd eq
  by_contra hne
  exact disjoint_left.mp (N.dis c hc d hd hne) (hf c hc).1 (eq.symm ▸ (hf d hd).1)

private def Network.paths {k : ℕ} (N : Network T k) := N.bridges.biUnion (·.route.vertices)

private def Network.ends {k : ℕ} (N : Network T k) := N.bridges.biUnion (·.route.ends)

/-- After a small deletion one bridge remains intact. Each surviving vertex can reach its
left root and can be reached from its right root. -/
private theorem networkStrong {k : ℕ} (N : Network T k) {H A B : Finset (Fin n)}
    (ends : N.ends ⊆ H)
    (left : ∀ c ∈ N.bridges, c.left.vertices ⊆ H ∧ c.left.outward (flip T))
    (right : ∀ c ∈ N.bridges, c.right.vertices ⊆ H ∧ c.right.outward T)
    (outCover : ∀ c ∈ N.bridges, ∀ x ∈ A, ∃ y ∈ c.left.vertices, T x y)
    (inCover : ∀ c ∈ N.bridges, ∀ x ∈ B, ∃ y ∈ c.right.vertices, T y x)
    (pout : Protected T k H A) (pin : Protected (flip T) k H B) :
    IsStronglyKConnectedOn T (H ∪ N.paths) k := by
  classical
  let D := H ∪ N.paths
  have pathSub {c} (hc : c ∈ N.bridges) : c.route.vertices ⊆ D :=
    fun _ hx => mem_union_right H (mem_biUnion.mpr ⟨c, hc, hx⟩)
  have supportSub {c} (hc : c ∈ N.bridges) : c.support ⊆ D :=
    union_subset (union_subset ((left c hc).1.trans subset_union_left)
      ((right c hc).1.trans subset_union_left)) (pathSub hc)
  refine ⟨?_, ?_⟩
  · by_contra! small
    obtain ⟨c, hc, hd⟩ := N.intact D (by rw [N.count]; exact Nat.lt_succ_of_le small)
    have hm : c.route.src ∈ c.support := mem_union_right _ c.route.start_mem
    exact disjoint_left.mp hd hm (supportSub hc hm)
  · intro S _ hs
    obtain ⟨c, hc, clean⟩ := N.intact S (by rw [N.count]; omega)
    let V := D \ S
    have live {x} (hx : x ∈ c.support) : x ∈ V :=
      mem_sdiff.mpr ⟨supportSub hc hx, disjoint_left.mp clean hx⟩
    have lv {x} (hx : x ∈ c.left.vertices) : x ∈ V :=
      live (mem_union_left _ (mem_union_left _ hx))
    have rv {x} (hx : x ∈ c.right.vertices) : x ∈ V :=
      live (mem_union_left _ (mem_union_right _ hx))
    have mid : WalkOn T V c.left.root c.right.root := by
      rw [← c.src_eq, ← c.dst_eq]
      exact walk_mono (fun _ hx => live (mem_union_right _ hx)) c.route.path
    let P x := x ∈ V → WalkOn T V x c.left.root
    let Q x := x ∈ V → WalkOn T V c.right.root x
    have outBase (x : Fin n) (_ : x ∈ H) (hx : x ∈ A) : P x := by
      intro hv
      obtain ⟨y, hy, he⟩ := outCover c hc x hx
      have step : WalkOn T V x y := .single ⟨hv, lv hy, he⟩
      rcases (left c hc).2 y hy with eq | arc
      · exact eq ▸ step
      · exact step.tail ⟨lv hy, lv c.left.root_mem, arc⟩
    have inBase (x : Fin n) (_ : x ∈ H) (hx : x ∈ B) : Q x := by
      intro hv
      obtain ⟨y, hy, he⟩ := inCover c hc x hx
      have step : WalkOn T V y x := .single ⟨rv hy, hv, he⟩
      rcases (right c hc).2 y hy with eq | arc
      · exact eq ▸ step
      · exact (Relation.ReflTransGen.single ⟨rv c.right.root_mem, rv hy, arc⟩).trans step
    have survives {F : Finset (Fin n)} (hf : F ⊆ H) (fc : F.card = k) : ∃ y ∈ F, y ∈ V := by
      obtain ⟨y, hy, hys⟩ := surviving (F := F) (S := S) (by omega)
      exact ⟨y, hy, mem_sdiff.mpr ⟨mem_union_left _ (hf hy), hys⟩⟩
    have outStep (x : Fin n) (F : Finset (Fin n)) (hf : F ⊆ H) (fc : F.card = k)
        (hp : ∀ y ∈ F, T x y ∧ P y) : P x := by
      intro hx
      obtain ⟨y, hy, hyv⟩ := survives hf fc
      exact (Relation.ReflTransGen.single ⟨hx, hyv, (hp y hy).1⟩).trans ((hp y hy).2 hyv)
    have inStep (x : Fin n) (F : Finset (Fin n)) (hf : F ⊆ H) (fc : F.card = k)
        (hp : ∀ y ∈ F, flip T x y ∧ Q y) : Q x := by
      intro hx
      obtain ⟨y, hy, hyv⟩ := survives hf fc
      exact ((hp y hy).2 hyv).tail ⟨hyv, hx, (hp y hy).1⟩
    have safeOut := pout P outBase (fun x _ => outStep x)
    have safeIn := pin Q inBase (fun x _ => inStep x)
    have safe (x : Fin n) (hv : x ∈ D) : P x ∧ Q x := by
      rcases mem_union.mp hv with hx | hx
      · exact ⟨safeOut x hx, safeIn x hx⟩
      obtain ⟨b, hb, hbx⟩ := mem_biUnion.mp hx
      have bh : b.route.ends ⊆ H := fun _ hy => ends (mem_biUnion.mpr ⟨b, hb, hy⟩)
      by_cases he : x ∈ b.route.ends
      · exact ⟨safeOut x (bh he), safeIn x (bh he)⟩
      obtain ⟨F, hf, fc, arcs⟩ := b.route.back x hbx he
      obtain ⟨J, hj, jc, back⟩ := b.route.ahead x hbx he
      exact ⟨outStep x F (hf.trans bh) fc (fun y h => ⟨arcs y h, safeOut y (bh (hf h))⟩),
        inStep x J (hj.trans bh) jc (fun y h => ⟨back y h, safeIn y (bh (hj h))⟩)⟩
    intro x hx y hy
    exact (((safe x (mem_sdiff.mp hx).1).1 hx).trans mid).trans
      ((safe y (mem_sdiff.mp hy).1).2 hy)

private theorem deleteBounded {D : Finset (Fin n)} {k b : ℕ} (hc : D.card ≤ b)
    (h : IsStronglyKConnectedOn T W (k + b)) : IsStronglyKConnectedOn T (W \ D) k := by
  let I := W ∩ D
  have sub : I ⊆ W := inter_subset_left
  have bound : I.card ≤ b := (card_le_card inter_subset_right).trans hc
  have eq : W \ I = W \ D := by
    ext x
    simp only [I, mem_sdiff, mem_inter]
    tauto
  rw [← eq]
  exact deleteVertices sub (connectivity_mono h (by omega))

private theorem quarterBound {m r e d : ℕ} (hm : 0 < m) (hr : 4 * m ≤ 2 ^ r)
    (h : 2 ^ r * e ≤ m * d) : 4 * e ≤ d := by
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    m * (4 * e) = 4 * m * e := by ring
    _ ≤ 2 ^ r * e := Nat.mul_le_mul_right _ hr
    _ ≤ m * d := h

private theorem extraBound_mono (k : ℕ) {x y : ℕ} (h : x ≤ y) :
    extraBound k x ≤ extraBound k y := by
  dsimp [extraBound]
  gcongr

private theorem packStarFamilies {k q a : ℕ} {B A : Finset (Star n)} {G : Finset (Fin n)}
    (tour : IsTournament T) (hG : G ⊆ W) (gc : G.card ≤ a)
    (bc : B.card = k + 1) (ac : A.card = k + 1)
    (bd : ∀ s ∈ B, ∀ t ∈ B, s ≠ t → Disjoint s.vertices t.vertices)
    (ad : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → Disjoint s.vertices t.vertices)
    (ba : ∀ s ∈ B, ∀ t ∈ A, Disjoint s.vertices t.vertices)
    (bg : ∀ s ∈ B, s.vertices ⊆ G) (ag : ∀ s ∈ A, s.vertices ⊆ G)
    (h : IsStronglyKConnectedOn T W (q + 4 * (k + 1) + a)) :
    ∃ (N : Network T k) (V : Finset (Fin n)), W \ G ⊆ V ∧ V ⊆ W ∧
      (∀ c ∈ N.bridges, c.left ∈ B ∧ c.right ∈ A ∧ c.route.vertices ⊆ V) ∧
      IsStronglyKConnectedOn T (V \ N.paths) q := by
  classical
  let F := B ∪ A
  have incl (s : Star n) (hs : s ∈ F) : s.vertices ⊆ G :=
    (mem_union.mp hs).elim (bg s) (ag s)
  have dis (s : Star n) (hs : s ∈ F) (t : Star n) (ht : t ∈ F) (hne : s ≠ t) :
      Disjoint s.vertices t.vertices := by
    rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp ht with ht | ht
    · exact bd _ hs _ ht hne
    · exact ba _ hs _ ht
    · exact (ba _ ht _ hs).symm
    · exact ad _ hs _ ht hne
  let roots := F.image Star.root
  let V := W \ (G \ roots)
  have root (s : Star n) (hs : s ∈ F) : s.root ∈ V := by
    exact mem_sdiff.mpr ⟨hG (incl s hs s.root_mem), fun h =>
      (mem_sdiff.mp h).2 (mem_image_of_mem _ hs)⟩
  have uniqueRoot (s : Star n) (hs : s ∈ F) (x : Fin n) (hx : x ∈ s.vertices)
      (hv : x ∈ V) : x = s.root := by
    have hroot : x ∈ roots := by
      by_contra hnot
      exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨incl s hs hx, hnot⟩)
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hroot
    by_cases eq : s = t
    · rw [eq]
    · exact (disjoint_left.mp (dis s hs t ht eq) hx t.root_mem).elim
  have vg : G \ roots ⊆ G := sdiff_subset
  obtain ⟨C, cc, valid, sep, rest⟩ := packRoutes k (k + 1) q bc ac bd ad ba
    (fun s hs => root s (mem_union_left _ hs)) (fun s hs => root s (mem_union_right _ hs))
    (fun s hs => uniqueRoot s (mem_union_left _ hs))
    (fun s hs => uniqueRoot s (mem_union_right _ hs)) tour
    (deleteBounded ((card_le_card vg).trans gc) h)
  refine ⟨⟨C, cc, sep⟩, V, ?_, sdiff_subset, valid, rest⟩
  exact fun _ hx => mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (vg h)⟩

private theorem splitOff (k q : ℕ) : ∃ g : ℕ, ∀ (n : ℕ) (T : Fin n → Fin n → Prop)
    (W : Finset (Fin n)), IsTournament T → IsStronglyKConnectedOn T W g →
    ∃ D ⊆ W, IsStronglyKConnectedOn T D k ∧ IsStronglyKConnectedOn T (W \ D) q := by
  classical
  let m := k + 1
  let r := 4 * m
  let a := m * (r + 1)
  let b := extraBound k (2 * a + m * (2 * (k + 1)))
  let g := q + b + 4 * m + 2 * a + 2 * (k + 2 * a)
  refine ⟨g, ?_⟩
  intro n T W tour h
  have size := h.1
  change g < W.card at size
  have ha : a ≤ W.card := by dsimp only [g] at size; omega
  obtain ⟨G₁, E, B, g₁w, c₁, bc, bval, bd, be, bcov⟩ :=
    starFamily (flipTournament tour) r m (U := W) ha
  change G₁.card ≤ a at c₁
  have rem := card_sdiff_of_subset g₁w
  have ha' : a ≤ (W \ G₁).card := by dsimp only [g] at size; omega
  obtain ⟨G₂, F, A, g₂u, c₂, ac, aval, ad, ae, acov⟩ :=
    starFamily tour r m (U := W \ G₁) ha'
  change G₂.card ≤ a at c₂
  let G := G₁ ∪ G₂
  have gc : G.card ≤ 2 * a := by have := card_union_le G₁ G₂; dsimp [G]; omega
  have gw : G ⊆ W := union_subset g₁w (g₂u.trans sdiff_subset)
  have ba (s : Star n) (hs : s ∈ B) (t : Star n) (ht : t ∈ A) :
      Disjoint s.vertices t.vertices :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (g₂u ((aval _ ht).1 hy))).2 ((bval _ hs).1 hx)
  have bg (s : Star n) (hs : s ∈ B) : s.vertices ⊆ G := (bval s hs).1.trans subset_union_left
  have ag (s : Star n) (hs : s ∈ A) : s.vertices ⊆ G := (aval s hs).1.trans subset_union_right
  obtain ⟨N, V, uv, vw, valid, rest⟩ := packStarFamilies (k := k) (q := q + b)
    tour gw gc bc ac bd ad ba bg ag (connectivity_mono h (by dsimp only [g, m]; omega))
  have pw : N.paths ⊆ W := by
    intro x hx
    obtain ⟨c, hc, hcx⟩ := mem_biUnion.mp hx
    exact vw ((valid _ hc).2.2 hcx)
  have ew : N.ends ⊆ W := by
    intro x hx
    obtain ⟨c, hc, hcx⟩ := mem_biUnion.mp hx
    exact vw ((valid _ hc).2.2 (c.route.ends_sub hcx))
  have ec : N.ends.card ≤ m * (2 * (k + 1)) := by
    calc
      N.ends.card ≤ ∑ c ∈ N.bridges, c.route.ends.card := card_biUnion_le
      _ ≤ ∑ _c ∈ N.bridges, 2 * (k + 1) := sum_le_sum fun c _ => c.route.small
      _ = _ := by simp [N.count, m]
  let X := G ∪ N.ends
  have xc : X.card ≤ 2 * a + m * (2 * (k + 1)) := (card_union_le ..).trans (Nat.add_le_add gc ec)
  have outSide {x} (hx : x ∈ W \ G) : x ∈ W \ G₁ :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)⟩
  have inSide {x} (hx : x ∈ W \ G) : x ∈ (W \ G₁) \ G₂ :=
    mem_sdiff.mpr ⟨outSide hx, fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)⟩
  have hr : 4 * m ≤ 2 ^ r := Nat.lt_two_pow_self.le
  have hm : 0 < m := Nat.zero_lt_succ k
  obtain ⟨H, hw, xh, hc, po, pi⟩ := protectVertices (k := k) (X := X) (G := G) (E := E) (F := F)
    (union_subset gw ew) tour h (by dsimp only [g]; omega)
    (fun x hx => quarterBound hm hr (be x (outSide hx)))
    (fun x hx => (quarterBound hm hr (ae x (inSide hx))).trans
      (card_le_card (filter_subset_filter _ sdiff_subset)))
  have gh : G ⊆ H := subset_union_left.trans xh
  let D := H ∪ N.paths
  have strong : IsStronglyKConnectedOn T D k := networkStrong N (subset_union_right.trans xh)
    (fun c hc => ⟨(bg _ (valid c hc).1).trans gh, (bval _ (valid c hc).1).2⟩)
    (fun c hc => ⟨(ag _ (valid c hc).2.1).trans gh, (aval _ (valid c hc).2.1).2⟩)
    (fun c hc x hx => bcov x (outSide (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2 _ (valid c hc).1)
    (fun c hc x hx => acov x (inSide (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2 _ (valid c hc).2.1)
    po pi
  have eq : W \ D = (V \ N.paths) \ H := by
    ext x
    simp only [D, mem_sdiff, mem_union]
    constructor
    · intro ⟨hx, hn⟩
      exact ⟨⟨uv (mem_sdiff.mpr ⟨hx, fun hg => hn (Or.inl (gh hg))⟩), fun hp => hn (Or.inr hp)⟩,
        fun hh => hn (Or.inl hh)⟩
    · rintro ⟨⟨hv, hp⟩, hh⟩
      exact ⟨vw hv, fun hm => hm.elim hh hp⟩
  refine ⟨D, union_subset hw pw, strong, ?_⟩
  rw [eq]
  exact deleteBounded (hc.trans (extraBound_mono k xc)) rest

/--
Resolved true: Kühn, Osthus and Townsend proved (Theorem 1.2) that every strongly `10⁷ k⁶ t³ log(k
t²)`-connected tournament has a vertex partition into `t` strongly `k`-connected subtournaments, and
state that this answers all cases of Thomassen's problem with `k₁, …, k_t` in the affirmative.
Source: Open Problem Garden, Partitionning a tournament into k-strongly connected subtournaments
(node 47643; C. Thomassen),
http://www.openproblemgarden.org/op/partitionning_a_tournament_into_k_strongly_connected_subtournaments;
resolution: D. Kühn, D. Osthus and T. Townsend, Proof of a tournament partition conjecture and an
application to 1-factors with prescribed cycle lengths, Combinatorica 36 (2016), 451-469,
doi:10.1007/s00493-015-3186-8; arXiv:1309.7677, Problem 1.1 (Thomassen's problem with k_1, ..., k_t)
and the sentence after it: 'Our main result answers all cases of the above problem of Thomassen in
the affirmative'; Theorem 1.2: for t ≥ 2 every strongly 10^7 k^6 t^3 log(kt^2)-connected tournament
has a partition into t classes each inducing a strongly k-connected subtournament,
https://doi.org/10.1007/s00493-015-3186-8.
-/
public theorem thomassenTournamentPartition_holds : thomassenTournamentPartition
    := by
  classical
  intro t ht k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  suffices h : ∃ g : ℕ, ∀ (s : ℕ) (R : Fin s → Fin s → Prop) (X : Finset (Fin s)),
      IsTournament R → IsStronglyKConnectedOn R X g → ∃ part : Fin s → Fin (m + 1),
        ∀ i, IsStronglyKConnectedOn R (X.filter fun v => part v = i) (k i) by
    obtain ⟨g, hg⟩ := h
    exact ⟨g, fun s R hR => hg s R univ hR⟩
  induction m with
  | zero =>
    refine ⟨k 0, fun s R X _ hX => ⟨fun _ => 0, ?_⟩⟩
    intro i
    have hi : i = 0 := Fin.ext (by simp)
    subst i
    simpa using hX
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih (by omega) (fun i => k i.succ) (fun i => hk i.succ)
    obtain ⟨g, hg⟩ := splitOff (k 0) q
    refine ⟨g, fun s R X hR hX => ?_⟩
    obtain ⟨D, hd, first, rest⟩ := hg s R X hR hX
    obtain ⟨part, hp⟩ := hq s R (X \ D) hR rest
    refine ⟨prependPart D part, Fin.cases ?_ ?_⟩
    · simpa only [prependPart_zero hd] using first
    · intro i
      simpa only [prependPart_succ] using hp i

end MathlibExt.GraphTheory.ThomassenTournamentPartitionOpenGardenProblem47643Wanted

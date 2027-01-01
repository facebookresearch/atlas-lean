/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.ThomassenEdgeDisjointHamiltonCycles.Ports
public import MathlibExt.Combinatorics.Digraph.TransitiveSubtournament
public import Mathlib.Data.Fintype.Prod
import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
import Mathlib.Tactic.Linarith

/-!
# Prescribed paths through a highly connected tournament

Choose ports of minimum remaining outdegree. Reserve a short prefix from every source
to every port, then route the sinks backwards to these ports by an unpaired linkage.
Only one prefix per source is needed after the ports have been matched to the sinks.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.TournamentPaths

open MathlibExt.GraphTheory.TournamentStrongConnectivityShared
open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted
open Finset

variable {ι V : Type*} {n M f : ℕ} {T : Fin n → Fin n → Prop}

/-- Suppose that, for each of finitely many indices, a list of length at most `m`
satisfying `P` can be chosen outside any forbidden set of size at most `m` times
the number of indices. Such lists can be chosen pairwise disjointly. -/
theorem pack [Fintype ι] (m : ℕ) (P : ι → List V → Prop)
    (h : ∀ i (F : Finset V), F.card ≤ Fintype.card ι * m →
      ∃ l, P i l ∧ l.length ≤ m ∧ ∀ v ∈ l, v ∉ F) :
    ∃ l : ι → List V, (∀ i, P i (l i) ∧ (l i).length ≤ m) ∧
      Pairwise fun i j => (l i).Disjoint (l j) := by
  classical
  have aux (I : Finset ι) : ∃ l : ι → List V, (∀ i ∈ I, P i (l i) ∧ (l i).length ≤ m) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (l i).Disjoint (l j) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => [], by simp⟩
    | @insert i I hi ih =>
      obtain ⟨l, hl, hd⟩ := ih
      let F := I.biUnion fun j => (l j).toFinset
      have hf : F.card ≤ Fintype.card ι * m :=
        (card_biUnion_le_card_mul I _ m fun j hj =>
          (List.toFinset_card_le _).trans (hl j hj).2).trans
            (Nat.mul_le_mul_right _ (card_le_univ I))
      obtain ⟨p, hp, hlen, he⟩ := h i F hf
      have avoid {j} (hj : j ∈ I) : p.Disjoint (l j) := fun x hx hx' =>
        he x hx (mem_biUnion.mpr ⟨j, hj, List.mem_toFinset.mpr hx'⟩)
      refine ⟨Function.update l i p, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · rw [Function.update_self]
          exact ⟨hp, hlen⟩
        · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
          exact hl _ hj
      · intro j hj k hk hjk
        by_cases hji : j = i
        · subst j
          rw [Function.update_self, Function.update_of_ne hjk.symm]
          exact avoid ((mem_insert.mp hk).resolve_left hjk.symm)
        have hj' := (mem_insert.mp hj).resolve_left hji
        rw [Function.update_of_ne hji]
        by_cases hki : k = i
        · subst k
          rw [Function.update_self]
          exact (avoid hj').symm
        rw [Function.update_of_ne hki]
        exact hd _ hj' _ ((mem_insert.mp hk).resolve_left hki) hjk
  obtain ⟨l, hl, hd⟩ := aux univ
  exact ⟨l, fun i => hl i (mem_univ _), fun i j => hd i (mem_univ _) j (mem_univ _)⟩

/-- The reverse of a tournament is a tournament. -/
theorem reverse_tournament (h : IsTournament T) : IsTournament (flip T) :=
  ⟨h.1, fun a b e => h.2 b a e.symm⟩

/-- A vertex of any nonempty subtournament beats at most half its vertices, by
`TournamentScoreSequenceWanted.sum_card_filter_eq_choose`. -/
theorem half_degree [DecidableRel T] (ht : IsTournament T) {W : Finset (Fin n)}
    (hw : W.Nonempty) : ∃ x ∈ W, 2 * (W.filter (T x)).card ≤ W.card := by
  have hb : TournamentScoreSequenceWanted.IsTournament (fun i j => decide (T i j)) := by
    refine ⟨fun i => by simp [ht.1 i], ?_⟩
    intro i j hij
    by_cases he : T j i <;> simp [ht.2 i j hij, he]
  have count := TournamentScoreSequenceWanted.sum_card_filter_eq_choose hb W
  simp only [decide_eq_true_eq, Nat.choose_two_right] at count
  refine exists_le_of_sum_le (f := fun i => 2 * (W.filter (T i)).card)
    (g := fun _ => W.card) hw ?_
  rw [← Finset.mul_sum, count, sum_const_nat (by intros; rfl)]
  have := Nat.mul_le_mul_left W.card (Nat.sub_le W.card 1)
  omega

variable {U Z W : Finset (Fin n)}

private def Short (T : Fin n → Fin n → Prop) (x z : Fin n) (l : List (Fin n)) : Prop :=
  l.Nodup ∧ (x :: (l ++ [z])).IsChain T

private theorem short_path [DecidableRel T] (ht : IsTournament T) {x z : Fin n}
    (hmin : ∀ u ∈ W, (W.filter (T z)).card ≤ (W.filter (T u)).card)
    {F : Finset (Fin n)} (hf : z ∈ F) (hx : 3 * F.card < (W.filter (T x)).card) :
    ∃ l, Short T x z l ∧ l.length ≤ 2 ∧ ∀ v ∈ l, v ∉ F := by
  let A := W.filter (T x) \ F
  have hA : 2 * F.card < A.card := (show 2 * F.card < (W.filter (T x)).card - F.card by
    omega).trans_le (le_card_sdiff _ _)
  have hstep (u) (hu : u ∈ A) : u ∈ W ∧ T x u ∧ u ∉ F := by
    obtain ⟨hw, hf⟩ := mem_sdiff.mp hu
    exact ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2, hf⟩
  by_cases h : ∃ u ∈ A, T u z
  · obtain ⟨u, hu, e⟩ := h
    obtain ⟨_, e', hn⟩ := hstep u hu
    exact ⟨[u], ⟨by simp, by simp [e, e']⟩, by simp, by simpa⟩
  push Not at h
  let B := W.filter (T z)
  have hsub : A ⊆ B := by
    intro u hu
    obtain ⟨hw, _, hn⟩ := hstep u hu
    exact mem_filter.mpr ⟨hw, (ht.2 z u (fun e => hn (e ▸ hf))).mpr (h _ hu)⟩
  obtain ⟨u, hu, hu'⟩ := half_degree ht (W := A) (card_pos.mp (by omega))
  obtain ⟨hw, e, hn⟩ := hstep u hu
  have big : ((B \ A) ∪ A.filter (T u) ∪ F).card < (W.filter (T u)).card := by
    have hs := card_sdiff_add_card_eq_card hsub
    have h₁ := card_union_le (B \ A) (A.filter (T u))
    have h₂ : B.card ≤ (W.filter (T u)).card := hmin _ hw
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_card_lt_card big
  obtain ⟨hvW, huv⟩ := mem_filter.mp hv
  simp only [mem_union, not_or] at hv'
  have hvB : v ∉ B := by
    intro hB
    exact hv'.1.1 (mem_sdiff.mpr ⟨hB, fun h => hv'.1.2 (mem_filter.mpr ⟨h, huv⟩)⟩)
  have hvz : T v z := (ht.2 v z (fun e => hv'.2 (e.symm ▸ hf))).mpr
    (fun h => hvB (mem_filter.mpr ⟨hvW, h⟩))
  have huv' : u ≠ v := fun he => ht.1 v (he ▸ huv)
  exact ⟨[u, v], ⟨by simp [huv'], by simp [e, huv, hvz]⟩, by simp, by simp [hn, hv'.2]⟩

private theorem ports (ht : IsTournament T) (hc : IsStronglyKConnectedOn T univ f)
    (hf : 100 * (M + 1) ^ 2 ≤ f) (hu : U.card ≤ M) (k : ℕ) (hk : k ≤ M) :
    ∃ Z : Finset (Fin n), Z.card = k ∧ Disjoint U Z ∧
      ∀ z ∈ Z, ∀ x (F : Finset (Fin n)), z ∈ F → F.card ≤ 2 * M * M + 2 * M →
        ∃ l, Short T x z l ∧ l.length ≤ 2 ∧ ∀ v ∈ l, v ∉ F := by
  classical
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨Z, hz, hd, hZ⟩ := ih (by omega)
    let W := univ \ (U ∪ Z)
    have hW : (U ∪ Z).card ≤ 2 * M := (card_union_le _ _).trans (by omega)
    have hsize : f < (univ : Finset (Fin n)).card := hc.1
    have hne : W.Nonempty := by
      apply card_pos.mp
      exact lt_of_lt_of_le (by have : 2 * M < f := by nlinarith
                               omega) (le_card_sdiff _ _)
    obtain ⟨z, hw, hmin⟩ := exists_min_image W (fun x => (W.filter (T x)).card) hne
    have hnot := (mem_sdiff.mp hw).2
    refine ⟨insert z Z, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (fun h => hnot (mem_union_right _ h)), hz]
    · exact disjoint_left.mpr fun x hx he => (mem_insert.mp he).elim
        (fun e => hnot (mem_union_left _ (e ▸ hx))) (disjoint_left.mp hd hx)
    intro v hv x F hvF hF
    rcases mem_insert.mp hv with rfl | hv
    · apply short_path ht hmin hvF
      have hdeg := degree_ge hc (mem_univ x)
      have he : W.filter (T x) = univ.filter (T x) \ (U ∪ Z) := by
        ext a
        simp [W, and_comm]
      rw [he]
      refine lt_of_lt_of_le ?_ (le_card_sdiff _ _)
      have : 3 * F.card + (U ∪ Z).card < f := by nlinarith
      omega
    · exact hZ v hv x F hvF hF

variable [Fintype ι] {s t : ι → Fin n}

private theorem prefixes (ht : IsTournament T) (hc : IsStronglyKConnectedOn T univ f)
    (hf : 100 * (M + 1) ^ 2 ≤ f) (hu : U.card ≤ M) (hi : Fintype.card ι ≤ M) (s : ι → Fin n) :
    ∃ Z F : Finset (Fin n), Z.card = Fintype.card ι ∧ Disjoint U Z ∧
      F.card ≤ 2 * M * M ∧ Disjoint F (U ∪ Z) ∧
      ∃ p : ι → Fin n → List (Fin n),
        (∀ i, ∀ z ∈ Z, Short T (s i) z (p i z) ∧ ∀ v ∈ p i z, v ∈ F) ∧
        ∀ i j, i ≠ j → ∀ z ∈ Z, ∀ w ∈ Z, (p i z).Disjoint (p j w) := by
  classical
  obtain ⟨Z, hz, hd, hZ⟩ := ports ht hc hf hu _ hi
  have hcnt : Fintype.card (ι × ↥Z) * 2 ≤ 2 * M * M := by
    rw [Fintype.card_prod, Fintype.card_coe, hz]
    nlinarith
  let P (i : ι × ↥Z) (l : List (Fin n)) := Short T (s i.1) i.2 l ∧ ∀ v ∈ l, v ∉ U ∪ Z
  have step (i : ι × ↥Z) (F : Finset (Fin n)) (hF : F.card ≤ Fintype.card (ι × ↥Z) * 2) :
      ∃ l, P i l ∧ l.length ≤ 2 ∧ ∀ v ∈ l, v ∉ F := by
    have hsize : (F ∪ (U ∪ Z)).card ≤ 2 * M * M + 2 * M := by
      have := card_union_le U Z
      exact (card_union_le _ _).trans (by omega)
    obtain ⟨l, h, hlen, he⟩ := hZ i.2 i.2.property (s i.1) _
      (mem_union_right F (mem_union_right U i.2.property)) hsize
    exact ⟨l, ⟨h, fun v hv h => he v hv (mem_union_right _ h)⟩, hlen,
      fun v hv h => he v hv (mem_union_left _ h)⟩
  obtain ⟨l, hl, he⟩ := pack 2 P step
  let F := univ.biUnion (fun i => (l i).toFinset)
  let p (i : ι) (z : Fin n) := if h : z ∈ Z then l (i, ⟨z, h⟩) else []
  have ep (i) (z) (h : z ∈ Z) : p i z = l (i, ⟨z, h⟩) := dite_eq_left h
  refine ⟨Z, F, hz, hd, ?_, ?_, p, ?_, ?_⟩
  · exact (card_biUnion_le_card_mul univ _ 2 fun i _ =>
      (List.toFinset_card_le _).trans (hl i).2).trans (by simpa using hcnt)
  · refine disjoint_left.mpr ?_
    intro v hv
    obtain ⟨i, _, h⟩ := mem_biUnion.mp hv
    exact (hl i).1.2 _ (List.mem_toFinset.mp h)
  · intro i z h
    rw [ep i z h]
    exact ⟨(hl (i, ⟨z, h⟩)).1.1, fun v hv => mem_biUnion.mpr
      ⟨(i, ⟨z, h⟩), mem_univ _, List.mem_toFinset.mpr hv⟩⟩
  · intro i j hij z hz w hw
    rw [ep i z hz, ep j w hw]
    exact he (fun e => hij (congrArg Prod.fst e))

private theorem combine {F : Finset (Fin n)} {p : ι → Fin n → List (Fin n)}
    {l : ι → List (Fin n)} {z : ι → Fin n}
    (hu : Disjoint F (U ∪ Z))
    (hp : ∀ i, ∀ v ∈ Z, Short T (s i) v (p i v) ∧ ∀ x ∈ p i v, x ∈ F)
    (hd : ∀ i j, i ≠ j → ∀ v ∈ Z, ∀ w ∈ Z, (p i v).Disjoint (p j w))
    (hl : ∀ i, z i ∈ Z ∧ (l i).head? = some (t i) ∧ (l i).getLast? = some (z i) ∧
      (l i).Nodup ∧ (l i).IsChain (flip T) ∧ ∀ x ∈ l i, x ∈ univ \ ((U \ univ.image t) ∪ F))
    (he : Pairwise fun i j => (l i).Disjoint (l j)) :
    ∃ q : ι → List (Fin n),
      (∀ i, (q i).Nodup ∧ (s i :: (q i ++ [t i])).IsChain T ∧ ∀ x ∈ q i, x ∉ U) ∧
      Pairwise fun i j => (q i).Disjoint (q j) := by
  let a (i) := p i (z i)
  let b (i) := (l i).reverse
  let m (i) := a i ++ b i
  have hpre (i) := hp i _ (hl i).1
  have hb (i) : (b i).head? = some (z i) ∧ (b i).getLast? = some (t i) ∧
      (b i).Nodup ∧ (b i).IsChain T ∧ ∀ x ∈ b i, x ∉ (U \ univ.image t) ∪ F := by
    obtain ⟨_, h₁, h₂, hn, hc, hmem⟩ := hl i
    refine ⟨by simpa [b], by simpa [b], List.nodup_reverse.mpr hn,
      List.isChain_reverse.mpr hc, ?_⟩
    exact fun x hx => (mem_sdiff.mp (hmem x (List.mem_reverse.mp hx))).2
  have cross (i j) : (a i).Disjoint (b j) := fun x hx hx' =>
    (hb j).2.2.2.2 x hx' (mem_union_right _ ((hpre i).2 _ hx))
  have dis : Pairwise fun i j => (m i).Disjoint (m j) := by
    intro i j hij x hx hx'
    rcases List.mem_append.mp hx with u | u <;> rcases List.mem_append.mp hx' with v | v
    · exact hd i j hij _ (hl i).1 _ (hl j).1 u v
    · exact cross i j u v
    · exact cross j i v u
    · exact he hij (List.mem_reverse.mp u) (List.mem_reverse.mp v)
  have hlast (i) : (m i).getLast? = some (t i) := by
    have hne : b i ≠ [] := by
      intro e
      have h := (hb i).1
      rw [e] at h
      cases h
    exact (List.getLast?_append_of_ne_nil _ hne).trans (hb i).2.1
  choose q hq using fun i => List.getLast?_eq_some_iff.mp (hlast i)
  have sub (i) {x} (hx : x ∈ q i) : x ∈ m i := by rw [hq]; exact List.mem_append_left _ hx
  refine ⟨q, ?_, fun i j hij _ h h' => dis hij (sub i h) (sub j h')⟩
  intro i
  have hn : (m i).Nodup := List.nodup_append'.mpr
    ⟨(hpre i).1.1, (hb i).2.2.1, cross i i⟩
  rw [hq] at hn
  refine ⟨hn.of_append_left, ?_, ?_⟩
  · rw [← hq]
    have h : ((s i :: a i) ++ [z i]).IsChain T := (hpre i).1.2
    refine h.left_of_append.append (hb i).2.2.2.1 ?_
    rw [(hb i).1]
    exact (List.isChain_append.mp h).2.2
  · intro x hx hU
    have hxt : x ∈ univ.image t := by
      rcases List.mem_append.mp (sub i hx) with ha | he
      · exact (disjoint_left.mp hu ((hpre i).2 x ha) (mem_union_left _ hU)).elim
      · exact of_not_not fun hn => (hb i).2.2.2.2 x he
          (mem_union_left _ (mem_sdiff.mpr ⟨hU, hn⟩))
    obtain ⟨j, _, rfl⟩ := mem_image.mp hxt
    by_cases e : i = j
    · subst j
      exact hn.disjoint hx (by simp)
    · exact dis e (sub i hx) (List.mem_of_getLast? (hlast j))

/-- Let the tournament `T` be strongly `f`-connected, with `f ≥ 100 * (M + 1) ^ 2`.
For at most `M` ordered pairs `s i, t i` with distinct sinks in a set `U` of size at
most `M`, there are directed walks from the given sources to their prescribed sinks whose interior
lists have no repeats, are pairwise disjoint and avoid `U`. -/
theorem linkage (ht : IsTournament T) (hc : IsStronglyKConnectedOn T univ f)
    (hf : 100 * (M + 1) ^ 2 ≤ f) (hu : U.card ≤ M) (hi : Fintype.card ι ≤ M)
    (s t : ι → Fin n) (hit : Function.Injective t) (htU : ∀ i, t i ∈ U) :
    ∃ q : ι → List (Fin n),
      (∀ i, (q i).Nodup ∧ (s i :: (q i ++ [t i])).IsChain T ∧ ∀ x ∈ q i, x ∉ U) ∧
      Pairwise fun i j => (q i).Disjoint (q j) := by
  obtain ⟨Z, F, hz, huZ, hF, hd, p, hp, hdp⟩ := prefixes ht hc hf hu hi s
  let D := (U \ univ.image t) ∪ F
  have hd' : D.card + Fintype.card ι ≤ f := by
    have h := (card_le_card (sdiff_subset : U \ univ.image t ⊆ U)).trans hu
    have := card_union_le (U \ univ.image t) F
    dsimp [D]
    nlinarith
  have hW := delete_connected (reverse_connected hc) D hd'
  have hs (i) : t i ∈ univ \ D := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro e
    rcases mem_union.mp e with h | h
    · exact (mem_sdiff.mp h).2 (mem_image_of_mem t (mem_univ i))
    · exact disjoint_left.mp hd h (mem_union_left _ (htU i))
  have hZ : Z ⊆ univ \ D := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro e
    rcases mem_union.mp e with h | h
    · exact disjoint_left.mp huZ (mem_sdiff.mp h).1 hx
    · exact disjoint_left.mp hd h (mem_union_right _ hx)
  obtain ⟨l, z, hl, he⟩ := paths_to_ports t hit hs le_rfl hW hZ hz.ge
  exact combine hd hp hdp hl he

end MathlibExt.GraphTheory.TournamentPaths

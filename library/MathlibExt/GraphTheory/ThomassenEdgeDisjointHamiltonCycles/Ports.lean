/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.TournamentStrongConnectivityShared
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Hall.Finite

/-!
# Paths to a set of ports

Hall's theorem matches each nonsink to a nonsource by an arc or the identity. The
components from the sources cannot intersect, and each reaches a sink: otherwise
its successor map would inject a finite set into itself while missing the source.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.TournamentPaths

open MathlibExt.GraphTheory.TournamentStrongConnectivityShared
open Finset Relation

variable {n k : ℕ} {T : Fin n → Fin n → Prop} {W P Y : Finset (Fin n)}

/-- Reversing all arcs preserves strong `k`-connectivity on `W`. -/
theorem reverse_connected (h : IsStronglyKConnectedOn T W k) :
    IsStronglyKConnectedOn (flip T) W k := by
  refine ⟨h.1, ?_⟩
  intro S hs hk a ha b hb
  have path := h.2 S hs hk b hb a ha
  exact ReflTransGen.mono (r := Function.swap (fun x y => x ∈ W \ S ∧ y ∈ W \ S ∧ T x y))
    (fun _ _ e => ⟨e.2.1, e.1, e.2.2⟩) a b (ReflTransGen.swap a b path)

/-- Deleting `D` from `W` leaves strong `k`-connectivity if the original connectivity
is at least `D.card + k`. -/
theorem delete_connected {m : ℕ} (h : IsStronglyKConnectedOn T W m)
    (D : Finset (Fin n)) (hk : D.card + k ≤ m) : IsStronglyKConnectedOn T (W \ D) k := by
  have hW := h.1
  refine ⟨lt_of_lt_of_le (by omega : k < W.card - D.card) (le_card_sdiff D W), ?_⟩
  intro S hs hS
  have he : (W \ D) \ S = W \ ((W ∩ D) ∪ S) := by
    ext x
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  rw [he]
  apply h.2 _ (union_subset inter_subset_left (hs.trans sdiff_subset))
  have := card_le_card (inter_subset_right (s₁ := W) (s₂ := D))
  exact (card_union_le _ _).trans_lt (by omega)

/-- Given a directed path in `W` from `a ∈ S` to `b ∉ S`, some vertex in `S` sends
an arc to a vertex in `W` outside `S`. This is the contrapositive of
`Relation.TransGen.closed'` applied to nonmembership in `S`. -/
theorem crossing {a b : Fin n} {S : Finset (Fin n)}
    (h : ReflTransGen (fun x y => x ∈ W ∧ y ∈ W ∧ T x y) a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∈ W, y ∉ S ∧ T x y := by
  have p := (reflTransGen_iff_eq_or_transGen.mp h).resolve_left (fun e => hb (e ▸ ha))
  by_contra no
  exact p.closed' (P := fun v => v ∉ S)
    (fun e hy hx => no ⟨_, hx, _, e.2.1, hy, e.2.2⟩) hb ha

/-- At least `k` vertices of a strongly `k`-connected set `W` receive arcs from any
one vertex `v` of `W`. -/
theorem degree_ge (h : IsStronglyKConnectedOn T W k) {v : Fin n} (hv : v ∈ W)
    [DecidablePred (T v)] : k ≤ (W.filter (T v)).card := by
  by_contra! he
  let D := (W.filter (T v)).erase v
  have hd : D ⊆ W := (erase_subset _ _).trans (filter_subset _ _)
  have hl : D.card < k := (card_le_card (erase_subset _ _)).trans_lt he
  have hv' : v ∈ W \ D := mem_sdiff.mpr ⟨hv, notMem_erase _ _⟩
  have hW := h.1
  have := card_sdiff_add_card_eq_card hd
  obtain ⟨w, hw, hwv⟩ := exists_mem_notMem_of_card_lt_card
    (show ({v} : Finset _).card < (W \ D).card by rw [card_singleton]; omega)
  obtain ⟨x, hx, y, hy, hyv, e⟩ := crossing (h.2 D hd hl v hv' w hw) (mem_singleton_self v) hwv
  obtain rfl := mem_singleton.mp hx
  exact (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨mt mem_singleton.mpr hyv,
    mem_filter.mpr ⟨(mem_sdiff.mp hy).1, e⟩⟩)

private theorem boundary (h : IsStronglyKConnectedOn T W k) (hy : Y ⊆ W) (hy' : k ≤ Y.card)
    {S : Finset (Fin n)} (hs : S ⊆ W \ Y) (hne : S.Nonempty) :
    ∃ N : Finset (Fin n), k ≤ N.card ∧ Disjoint S N ∧
      ∀ y ∈ N, y ∈ W ∧ ∃ x ∈ S, T x y := by
  classical
  let N := (W \ S).filter fun y => ∃ x ∈ S, T x y
  have hN : N ⊆ W \ S := filter_subset _ _
  have hd : Disjoint S N := Finset.disjoint_left.mpr fun _ hx hn => (mem_sdiff.mp (hN hn)).2 hx
  refine ⟨N, ?_, hd, fun y hn => ⟨(mem_sdiff.mp (hN hn)).1, (mem_filter.mp hn).2⟩⟩
  by_contra! hlt
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb, hb'⟩ := exists_mem_notMem_of_card_lt_card (hlt.trans_le hy')
  have ha' : a ∈ W \ N := mem_sdiff.mpr ⟨(mem_sdiff.mp (hs ha)).1, disjoint_left.mp hd ha⟩
  have hbS : b ∉ S := fun e => (mem_sdiff.mp (hs e)).2 hb
  have path := h.2 N (hN.trans sdiff_subset) hlt a ha' b (mem_sdiff.mpr ⟨hy hb, hb'⟩)
  obtain ⟨u, hu, v, hv, hv', e⟩ := crossing path ha hbS
  exact (mem_sdiff.mp hv).2 (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hv'⟩, u, hu, e⟩)

private theorem match_successors (h : IsStronglyKConnectedOn T W k)
    (hp : P.card ≤ k) (hy : Y ⊆ W) (hy' : k ≤ Y.card) :
    ∃ f : Fin n → Fin n, Set.InjOn f ↑(W \ Y) ∧
      ∀ x ∈ W \ Y, f x ∈ W \ P ∧ (x = f x ∨ T x (f x)) := by
  classical
  let t := fun x : ↥(W \ Y) => (W \ P).filter fun y => x.val = y ∨ T x y
  have hall : ∀ L : Finset ↥(W \ Y), L.card ≤ (L.biUnion t).card := by
    intro L
    let S := L.image Subtype.val
    have hS : S.card = L.card := card_image_of_injective _ Subtype.val_injective
    have hs : S ⊆ W \ Y := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      exact z.property
    by_cases hne : S.Nonempty
    · obtain ⟨N, hn, hd, hN⟩ := boundary h hy hy' hs hne
      have hsub : (S ∪ N) \ P ⊆ L.biUnion t := by
        intro y hy
        obtain ⟨hyn, hyp⟩ := mem_sdiff.mp hy
        have aux : y ∈ W ∧ ∃ x ∈ S, x = y ∨ T x y := by
          rcases mem_union.mp hyn with e | e
          · exact ⟨(mem_sdiff.mp (hs e)).1, y, e, Or.inl rfl⟩
          · obtain ⟨hw, x, hx, hxy⟩ := hN y e
            exact ⟨hw, x, hx, Or.inr hxy⟩
        obtain ⟨hw, x, hx, hxy⟩ := aux
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
        exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw, hyp⟩, hxy⟩⟩
      have := card_union_of_disjoint hd
      exact le_trans (by omega) ((le_card_sdiff P (S ∪ N)).trans (card_le_card hsub))
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty] at hS
      omega
  obtain ⟨g, hg, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let f (x : Fin n) := if hx : x ∈ W \ Y then g ⟨x, hx⟩ else x
  have hfx (x) (hx : x ∈ W \ Y) : f x = g ⟨x, hx⟩ := dite_eq_left hx
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hfx x hx, hfx y hy] at hxy
    exact congrArg Subtype.val (hg hxy)
  · intro x hx
    rw [hfx x hx]
    exact mem_filter.mp (hmem ⟨x, hx⟩)

private def Step (W Y : Finset (Fin n)) (f : Fin n → Fin n) (x y : Fin n) :=
  x ∈ W \ Y ∧ f x = y

variable {f : Fin n → Fin n} {a b c : Fin n}

private theorem reach_sink (inj : Set.InjOn f ↑(W \ Y))
    (hf : ∀ x ∈ W \ Y, f x ∈ W \ P ∧ (x = f x ∨ T x (f x))) (ha : a ∈ P) (hw : a ∈ W) :
    ∃ b ∈ Y, ReflTransGen (Step W Y f) a b := by
  classical
  let S := W.filter (ReflTransGen (Step W Y f) a)
  by_contra! hn
  have sub : S ⊆ W \ Y := by
    intro x hx
    obtain ⟨hw, e⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hw, fun hy => hn x hy e⟩
  have hsub : S.image f ⊆ S := by
    refine image_subset_iff.mpr ?_
    intro x hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp (hf x (sub hx)).1).1,
      (mem_filter.mp hx).2.tail ⟨sub hx, rfl⟩⟩
  have eq := eq_of_subset_of_card_le hsub
    (card_image_of_injOn (f := f) (s := S) (inj.mono fun _ hx => sub hx)).ge
  have mem : a ∈ S.image f := eq.symm ▸ (show a ∈ S from mem_filter.mpr ⟨hw, .refl⟩)
  obtain ⟨x, hx, hxa⟩ := mem_image.mp mem
  exact (mem_sdiff.mp (hf x (sub hx)).1).2 (hxa.symm ▸ ha)

private theorem same_source (inj : Set.InjOn f ↑(W \ Y))
    (hf : ∀ x ∈ W \ Y, f x ∈ W \ P ∧ (x = f x ∨ T x (f x))) (ha : a ∈ P) (hb : b ∈ P)
    (u : ReflTransGen (Step W Y f) a c) (v : ReflTransGen (Step W Y f) b c) : a = b := by
  have no {x y} (s : Step W Y f x y) : y ∉ P := s.2 ▸ (mem_sdiff.mp (hf x s.1).1).2
  induction u with
  | refl =>
    rcases v.cases_tail with h | ⟨_, _, h⟩
    · exact h
    · exact (no h ha).elim
  | @tail x y _ e ih =>
    rcases v.cases_tail with rfl | ⟨z, p, g⟩
    · exact (no e hb).elim
    have eq : x = z := inj e.1 g.1 (e.2.trans g.2.symm)
    exact ih (eq.symm ▸ p)

private theorem route (hf : ∀ x ∈ W \ Y, f x ∈ W \ P ∧ (x = f x ∨ T x (f x)))
    (hw : a ∈ W) (u : ReflTransGen (Step W Y f) a b) :
    ∃ l : List (Fin n), l.head? = some a ∧ l.getLast? = some b ∧ l.Nodup ∧ l.IsChain T ∧
      ∀ x ∈ l, x ∈ W ∧ ReflTransGen (Step W Y f) a x := by
  induction u with
  | refl =>
    refine ⟨[a], rfl, rfl, List.nodup_singleton _, .singleton _, ?_⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨hw, .refl⟩
  | @tail x y u e ih =>
    obtain ⟨l, hh, ht, hn, hc, hm⟩ := ih
    by_cases hy : y ∈ l
    · obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hy
      have hp : p ++ y :: q = p ++ [y] ++ q := by simp
      rw [hp] at hn hc hm hh
      have hne : p ++ [y] ≠ [] := by simp
      refine ⟨p ++ [y], (List.head?_append_of_ne_nil _ hne).symm.trans hh,
        List.getLast?_concat, hn.of_append_left, hc.left_of_append, ?_⟩
      exact fun z hz => hm z (List.mem_append_left _ hz)
    have ht' := hf _ e.1
    rw [e.2] at ht'
    have hxy := ht'.2.resolve_left fun h => hy (h ▸ List.mem_of_getLast? ht)
    refine ⟨l ++ [y], ?_, List.getLast?_concat, ?_, hc.append (.singleton _) ?_, ?_⟩
    · exact (List.head?_append_of_ne_nil _ (by rintro rfl; cases hh)).trans hh
    · simpa only [List.concat_eq_append] using List.Nodup.concat hy hn
    · simpa [ht] using hxy
    · intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact hm _ h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨(mem_sdiff.mp ht'.1).1, u.tail e⟩

/-- In a strongly `k`-connected set `W`, any injectively indexed sources in `W` numbering
at most `k` have pairwise vertex-disjoint simple directed paths within `W` ending in any
prescribed set `Y ⊆ W` of at least `k` vertices. Sources in `Y` may use singleton paths. -/
theorem paths_to_ports {ι : Type*} [Fintype ι] (s : ι → Fin n) (hi : Function.Injective s)
    (hs : ∀ i, s i ∈ W) (hc : Fintype.card ι ≤ k) (h : IsStronglyKConnectedOn T W k)
    (hy : Y ⊆ W) (hy' : k ≤ Y.card) :
    ∃ (l : ι → List (Fin n)) (z : ι → Fin n),
      (∀ i, z i ∈ Y ∧ (l i).head? = some (s i) ∧ (l i).getLast? = some (z i) ∧
        (l i).Nodup ∧ (l i).IsChain T ∧ ∀ x ∈ l i, x ∈ W) ∧
      Pairwise fun i j => (l i).Disjoint (l j) := by
  let P := univ.image s
  have hp (i) : s i ∈ P := mem_image_of_mem s (mem_univ i)
  have hP : P.card ≤ k := card_image_le.trans (by simpa using hc)
  obtain ⟨f, inj, hf⟩ := match_successors h hP hy hy'
  choose z hz hu using fun i => reach_sink inj hf (hp i) (hs i)
  choose l hl ht hn hd he using fun i => route hf (hs i) (hu i)
  refine ⟨l, z, fun i => ⟨hz i, hl i, ht i, hn i, hd i, fun x hx => (he i x hx).1⟩, ?_⟩
  intro i j hij x hx hx'
  exact hij (hi (same_source inj hf (hp i) (hp j) (he i x hx).2 (he j x hx').2))

end MathlibExt.GraphTheory.TournamentPaths

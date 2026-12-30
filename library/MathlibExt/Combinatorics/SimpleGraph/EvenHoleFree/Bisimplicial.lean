/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Basic
import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Rim
import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.FivePathAttached
import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Inner
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Even-hole-free graphs have bisimplicial vertices

Every nonempty finite even-hole-free graph has a vertex whose neighbourhood is the union of two
cliques (`EvenHoleFree.exists_isBisimplicial`). The statement for graphs on a type in `Type`, with
its sources, is in `MathlibExt.GraphTheory.EvenHoleFreeBisimplicialAIMCombinatoricsProblem277`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/- `Z` is a region of `G` cut off by a vertex or an edge, without bisimplicial vertices, and no
smaller region of `G` cut off by a vertex or an edge has this property. -/
private structure IsMinimalRegion (G : SimpleGraph V) (a b : V) (Z : Set V) : Prop where
  edge : a = b ∨ G.Adj a b
  capped : G.IsCapped a b Z
  bad : ∀ z ∈ Z, ¬ G.IsBisimplicial z
  small : ∀ (a' b' : V) (Z' : Set V), (a' = b' ∨ G.Adj a' b') → G.IsCapped a' b' Z' →
    Z'.ncard < Z.ncard → ∃ z ∈ Z', G.IsBisimplicial z

namespace IsMinimalRegion

variable {a b : V} {Z : Set V}

/- If the closed neighbourhood of a vertex or an edge meets `Z`, then no component of what is left
after deleting it lies inside `Z`. -/
private theorem exists_escape [Finite V] (h : G.IsMinimalRegion a b Z) {c d z u : V}
    (hcd : c = d ∨ G.Adj c d) (hz : z ∈ Z) (hzn : G.NearPair c d z) (hun : ¬ G.NearPair c d u) :
    ∃ v ∉ Z, G.ReachIn {v | ¬ G.NearPair c d v} u v := by
  by_contra! hc
  have hsub : {w | G.ReachIn {v | ¬ G.NearPair c d v} u w} ⊆ Z := fun w hw ↦ by
    by_contra hw'
    exact hc w hw' hw
  have hcap := isCapped_component hun
  have hlt : {w | G.ReachIn {v | ¬ G.NearPair c d v} u w} ⊂ Z :=
    ⟨hsub, fun h' ↦ hcap.far z (h' hz) hzn⟩
  obtain ⟨w, hw, hb⟩ := h.small c d _ hcd hcap (Set.ncard_lt_ncard hlt (Set.toFinite _))
  exact h.bad w (hsub hw) hb

/- Some vertex with a neighbour in the region is adjacent to `a` and not to `b`. -/
private theorem exists_private [Finite V] (hG : G.EvenHoleFree) (h : G.IsMinimalRegion a b Z) :
    ∃ x, G.Adj a x ∧ ¬ G.Adj b x ∧ x ≠ b ∧ ∃ z ∈ Z, G.Adj x z := by
  by_contra! hc
  -- every attachment is a neighbour of `b`
  have hS : ∀ z ∈ Z, ∀ v, G.Adj z v → v ∉ Z → G.Adj b v := by
    intro z hz v hv hvZ
    by_contra hbv
    rcases (h.capped.boundary z hz v hv).resolve_left hvZ with rfl | rfl | h' | h'
    · exact h.capped.far z hz (.inr <| .inr <| .inl hv.symm)
    · exact h.capped.far z hz (.inr <| .inr <| .inr hv.symm)
    · exact hc v h' hbv (by rintro rfl; exact h.capped.far z hz (.inr <| .inr <| .inr hv.symm))
        z hz hv.symm
    · exact hbv h'
  -- every attachment is complete to `Z`
  have hfull : ∀ z ∈ Z, ∀ v, G.Adj z v → v ∉ Z → ∀ w ∈ Z, G.Adj v w := by
    intro z hz v hv hvZ w hw
    by_contra hvw
    have hbv := hS z hz v hv hvZ
    have hwn : ¬ G.NearPair b v w := by
      rintro (rfl | rfl | h' | h')
      · exact h.capped.far _ hw (.inr <| .inl rfl)
      · exact hvZ hw
      · exact h.capped.far _ hw (.inr <| .inr <| .inr h')
      · exact hvw h'
    obtain ⟨t, htZ, ht⟩ := h.exists_escape (.inr hbv) hz (.inr <| .inr <| .inr hv.symm) hwn
    refine htZ ?_
    clear htZ
    induction ht with
    | refl => exact hw
    | @tail p q hp hq ih =>
      by_contra hqZ
      exact hq.2 (.inr <| .inr <| .inl (hS p ih q hq.1 hqZ))
  obtain ⟨z₀, hz₀⟩ := h.capped.nonempty
  -- the attachments form a clique
  have hcl : G.IsClique {v | v ∉ Z ∧ G.Adj z₀ v} := by
    rintro x ⟨hxZ, hx⟩ y ⟨hyZ, hy⟩ hxy
    have := hG.not_square (hS z₀ hz₀ x hx hxZ) hx.symm hy (hS z₀ hz₀ y hy hyZ).symm
      (by rintro rfl; exact h.capped.far _ hz₀ (.inr <| .inl rfl)) hxy
    rcases this with h' | h'
    · exact absurd (.inr <| .inr <| .inr h') (h.capped.far _ hz₀)
    · exact h'
  by_cases hZ : G.IsClique Z
  · refine h.bad z₀ hz₀ ⟨{v | v ∉ Z ∧ G.Adj z₀ v}, {v | v ∈ Z ∧ G.Adj z₀ v}, hcl,
      hZ.subset fun v hv ↦ hv.1, ?_⟩
    ext v
    simp only [mem_neighborSet, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  · simp only [IsClique, Set.Pairwise] at hZ
    push Not at hZ
    obtain ⟨p, hp, q, hq, hpq, hn⟩ := hZ
    have hqn : ¬ G.NearPair p p q := by
      rintro (rfl | rfl | h' | h') <;> [exact hpq rfl; exact hpq rfl; exact hn h'; exact hn h']
    obtain ⟨t, htZ, ht⟩ := h.exists_escape (.inl rfl) hp (.inl rfl) hqn
    refine htZ ?_
    clear htZ
    induction ht with
    | refl => exact hq
    | @tail r s hr hs ih =>
      by_contra hsZ
      exact hs.2 (.inr <| .inr <| .inl (hfull r ih s hs.1 hsZ p hp).symm)

end IsMinimalRegion

/- If every region of a nonempty graph cut off by a vertex or an edge contains a bisimplicial
vertex, then the graph has a bisimplicial vertex. -/
private theorem exists_isBisimplicial_of_regions [Nonempty V]
    (h : ∀ (a b : V) (Z : Set V), (a = b ∨ G.Adj a b) → G.IsCapped a b Z →
      ∃ z ∈ Z, G.IsBisimplicial z) : ∃ v, G.IsBisimplicial v := by
  by_cases hc : ∃ u v, ¬ G.NearPair u u v
  · obtain ⟨u, v, huv⟩ := hc
    obtain ⟨z, -, hz⟩ := h u u _ (.inl rfl) (isCapped_component huv)
    exact ⟨z, hz⟩
  · push Not at hc
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨v, G.neighborSet v, ∅, ?_, by simp, by simp⟩
    intro x _ y _ hxy
    rcases hc x y with rfl | rfl | h' | h'
    exacts [absurd rfl hxy, absurd rfl hxy, h', h']

/- If some region cut off by a vertex or an edge has no bisimplicial vertex, then there is a
smallest one. -/
private theorem exists_isMinimalRegion
    (h : ¬ ∀ (a b : V) (Z : Set V), (a = b ∨ G.Adj a b) → G.IsCapped a b Z →
      ∃ z ∈ Z, G.IsBisimplicial z) : ∃ a b Z, G.IsMinimalRegion a b Z := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ (a b : V) (Z : Set V), (a = b ∨ G.Adj a b) ∧ G.IsCapped a b Z ∧
    (∀ z ∈ Z, ¬ G.IsBisimplicial z) ∧ Z.ncard = n
  have hP : ∃ n, P n := by
    push Not at h
    obtain ⟨a, b, Z, h1, h2, h3⟩ := h
    exact ⟨_, a, b, Z, h1, h2, h3, rfl⟩
  obtain ⟨a, b, Z, h1, h2, h3, h4⟩ := Nat.find_spec hP
  refine ⟨a, b, Z, h1, h2, h3, fun a' b' Z' h1' h2' hlt ↦ ?_⟩
  by_contra! hb
  exact Nat.find_min hP (h4 ▸ hlt) ⟨a', b', Z', h1', h2', hb, rfl⟩

/-- No hole in the neighbourhood of `z` has all its vertices attached to a connected set apart from
`z`. -/
private theorem EvenHoleFree.no_hole_in_neighborhood (hG : G.EvenHoleFree) {z u a b : V}
    {l : List V} {U : Set V} (hU : G.ConnOn U) (hzU : ∀ w ∈ U, w ≠ z ∧ ¬ G.Adj z w) (hl : l ≠ [])
    (h : G.IndList (a :: (l ++ [b]))) (ha : G.Adj u a) (hb : G.Adj u b) (hu : G.Apart [u] l)
    (hz : ∀ x ∈ u :: a :: (l ++ [b]), G.Adj z x ∧ G.Attached U x) : False := by
  have : Inhabited V := ⟨z⟩
  have hp := h.isIndPath (by simp)
  rw [show (a :: (l ++ [b])).length - 1 = l.length + 1 by simp] at hp
  have hev := Nat.even_iff.1 (hG.even_length h hl ha hb hu)
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  obtain ⟨n, hn⟩ : ∃ n, n = l.length + 3 := ⟨_, rfl⟩
  set L : ℕ → V := fun i ↦ if i = 0 then u else (a :: (l ++ [b])).getD (i - 1) default with hL
  have hmem : ∀ i < n, L i ∈ u :: a :: (l ++ [b]) := by
    intro i hi
    simp only [hL]
    split_ifs with h0
    · simp
    · rw [IndList.getD_eq (by omega)]
      split_ifs with h1 h2
      · simp
      · simp [List.getElem_mem h2]
      · simp
  have hLa : ∀ i j, i < j → j < n →
      L i ≠ L j ∧ (G.Adj (L i) (L j) ↔ j = i + 1 ∨ (i = 0 ∧ j + 1 = n)) := by
    intro i j hij hj
    simp only [hL, ite_eq_right (show ¬ j = 0 by omega)]
    split_ifs with h0
    · subst h0
      rw [IndList.getD_eq (by omega)]
      split_ifs with h1 h2
      · exact ⟨ha.ne, iff_of_true ha (.inl (by omega))⟩
      · have := hu u (by simp) _ (List.getElem_mem h2)
        refine ⟨this.1, iff_of_false this.2 ?_⟩
        rintro (h | ⟨-, h⟩) <;> omega
      · exact ⟨hb.ne, iff_of_true hb (.inr ⟨rfl, by omega⟩)⟩
    · have := hp (i - 1) (j - 1) (by omega) (by omega)
      exact ⟨this.1, by rw [this.2]; omega⟩
  have hmod : ∀ s t, s < t → t < s + n → (s % n < t % n ∧ t % n = s % n + (t - s)) ∨
      (t % n < s % n ∧ t % n + n = s % n + (t - s)) := by
    intro s t h1 h2
    have e1 := Nat.div_add_mod s n
    have e2 := Nat.div_add_mod t n
    have e3 : s / n ≤ t / n := Nat.div_le_div_right h1.le
    have e4 : t / n ≤ s / n + 1 := by
      rw [← Nat.add_div_right s (by omega)]; exact Nat.div_le_div_right h2.le
    have e6 := Nat.mod_lt s (show 0 < n by omega)
    have e7 := Nat.mod_lt t (show 0 < n by omega)
    rcases (show t / n = s / n ∨ t / n = s / n + 1 by omega) with e5 | e5
    · rw [e5] at e2; omega
    · rw [e5, Nat.mul_succ] at e2; omega
  have hR : G.IsRim z n (fun t ↦ L (t % n)) := by
    refine ⟨by omega, Nat.odd_iff.2 (by omega), fun t ↦ by simp, fun s t h1 h2 ↦ ?_,
      fun s t h1 h2 ↦ ?_, fun t ↦ (hz _ (hmem _ (Nat.mod_lt _ (by omega)))).1⟩
    · have e6 := Nat.mod_lt s (show 0 < n by omega)
      have e7 := Nat.mod_lt t (show 0 < n by omega)
      rcases hmod s t h1 h2 with h | h
      · exact (hLa _ _ h.1 e7).1
      · exact (hLa _ _ h.1 e6).1.symm
    · have e6 := Nat.mod_lt s (show 0 < n by omega)
      have e7 := Nat.mod_lt t (show 0 < n by omega)
      rcases hmod s t h1 h2 with h | h
      · simp only [(hLa _ _ h.1 e7).2]; omega
      · rw [G.adj_comm]
        simp only [(hLa _ _ h.1 e6).2]; omega
  refine hR.false_of_attached hG hU hzU fun t ↦ ?_
  obtain ⟨w, hw, h'⟩ := (hz _ (hmem _ (Nat.mod_lt t (show 0 < n by omega)))).2
  exact ⟨w, hw, h'.symm⟩

/-- Let `p₀, …, p₄` be an induced path in the neighbourhood of `z`, and `U` a connected set apart
from `z` containing neighbours of `p₁` and `p₂`. If the neighbours of `p₂` in `U` form a clique and
the rest of `U` is connected, then this rest does not contain neighbours of both `p₀` and `p₄`. -/
private theorem EvenHoleFree.no_path_five (hG : G.EvenHoleFree) {z p₀ p₁ p₂ p₃ p₄ : V} {U : Set V}
    (hU : G.ConnOn U) (hzU : ∀ w ∈ U, w ≠ z ∧ ¬ G.Adj z w)
    (hQ : G.IsClique {w | w ∈ U ∧ G.Adj w p₂}) (hU' : G.ConnOn {w | w ∈ U ∧ ¬ G.Adj w p₂})
    (h : G.IndList [p₀, p₁, p₂, p₃, p₄]) (hz : ∀ x ∈ [p₀, p₁, p₂, p₃, p₄], G.Adj z x)
    (h₁ : ∃ w ∈ U, G.Adj w p₁) (h₂ : ∃ w ∈ U, G.Adj w p₂)
    (h₀ : ∃ w ∈ U, ¬ G.Adj w p₂ ∧ G.Adj w p₀) (h₄ : ∃ w ∈ U, ¬ G.Adj w p₂ ∧ G.Adj w p₄) :
    False := by
  have : Inhabited V := ⟨z⟩
  have F : G.IsFivePath z (fun i ↦ [p₀, p₁, p₂, p₃, p₄].getD i default) :=
    ⟨h.isIndPath (by simp), fun i hi ↦ hz _ (getD_mem (by simp) (by simpa using hi))⟩
  exact F.false_of_attached hG hU hzU hQ hU' h₁ h₂ h₀ h₄

/-- Let `Z` be a minimal region cut off by `a` and `b`. What is left of the union of `Z` and the
closed neighbourhood of `{a, b}`, after deleting the closed neighbourhood of a vertex or an edge of
`Z`, is connected. -/
private theorem IsMinimalRegion.connOn [Finite V] {a b c d : V} {Z : Set V}
    (hZ : G.IsMinimalRegion a b Z) (hcd : c = d ∨ G.Adj c d) (hc : c ∈ Z) (hd : d ∈ Z) :
    G.ConnOn {v | (v ∈ Z ∨ G.NearPair a b v) ∧ ¬ G.NearPair c d v} := by
  set U := {v | (v ∈ Z ∨ G.NearPair a b v) ∧ ¬ G.NearPair c d v} with hU
  have hfar : ∀ v, G.NearPair a b v → ∀ w ∈ Z, w ≠ v := by
    rintro v hv w hw rfl; exact hZ.capped.far w hw hv
  have ha : a ∈ U := by
    refine ⟨.inr (.inl rfl), ?_⟩
    rintro (rfl | rfl | h | h)
    · exact hZ.capped.far _ hc (.inl rfl)
    · exact hZ.capped.far _ hd (.inl rfl)
    · exact hZ.capped.far _ hc (.inr (.inr (.inl h.symm)))
    · exact hZ.capped.far _ hd (.inr (.inr (.inl h.symm)))
  have hb : b ∈ U := by
    refine ⟨.inr (.inr (.inl rfl)), ?_⟩
    rintro (rfl | rfl | h | h)
    · exact hZ.capped.far _ hc (.inr (.inl rfl))
    · exact hZ.capped.far _ hd (.inr (.inl rfl))
    · exact hZ.capped.far _ hc (.inr (.inr (.inr h.symm)))
    · exact hZ.capped.far _ hd (.inr (.inr (.inr h.symm)))
  have hba : G.ReachIn U b a := by
    rcases hZ.edge with rfl | h
    · exact .refl
    · exact .single ⟨h.symm, ha⟩
  have key : ∀ v ∈ U, G.ReachIn U v a := by
    intro v hv
    have near : ∀ w ∈ U, G.NearPair a b w → G.ReachIn U w a := by
      rintro w hw (rfl | rfl | h | h)
      · exact .refl
      · exact hba
      · exact .single ⟨h.symm, ha⟩
      · exact .head ⟨h.symm, hb⟩ hba
    rcases hv.1 with hvZ | hvn
    · obtain ⟨t, htZ, ht⟩ := hZ.exists_escape hcd hc (.inl rfl) hv.2
      -- follow the walk to its first vertex outside `Z`
      have : ∀ t, G.ReachIn {v | ¬ G.NearPair c d v} v t →
          (t ∈ Z ∧ G.ReachIn U v t) ∨ G.ReachIn U v a := by
        intro t ht
        induction ht with
        | refl => exact .inl ⟨hvZ, .refl⟩
        | @tail p q hp hq ih =>
          rcases ih with ⟨hpZ, hp'⟩ | h
          · by_cases hqZ : q ∈ Z
            · exact .inl ⟨hqZ, .tail hp' ⟨hq.1, .inl hqZ, hq.2⟩⟩
            · have hqn := (hZ.capped.boundary p hpZ q hq.1).resolve_left hqZ
              have hqU : q ∈ U := ⟨.inr hqn, hq.2⟩
              exact .inr ((Relation.ReflTransGen.tail hp' ⟨hq.1, hqU⟩).trans (near q hqU hqn))
          · exact .inr h
      exact (this t ht).resolve_left fun h ↦ htZ h.1
    · exact near v hv hvn
  intro x hx y hy
  exact (key x hx).trans (ReachIn.symm (key y hy) hy)

/-- Let `Z` be a minimal region cut off by `a` and `b`, and `z x` an edge with `z ∈ Z`. From every
vertex of `Z` or of the closed neighbourhood of `{a, b}` which is outside the closed neighbourhood
of `{z, x}`, one can go within these two sets to the closed neighbourhood of `{a, b}`, avoiding that
of `{z, x}`. -/
private theorem IsMinimalRegion.exists_near [Finite V] {a b z x u : V} {Z : Set V}
    (hZ : G.IsMinimalRegion a b Z) (hz : z ∈ Z) (hzx : G.Adj z x) (hu : u ∈ Z ∨ G.NearPair a b u)
    (hun : ¬ G.NearPair z x u) :
    ∃ w, G.NearPair a b w ∧
    G.ReachIn {v | (v ∈ Z ∨ G.NearPair a b v) ∧ ¬ G.NearPair z x v} u w := by
  rcases hu with huZ | hu
  swap
  · exact ⟨u, hu, .refl⟩
  obtain ⟨t, htZ, ht⟩ := hZ.exists_escape (.inr hzx) hz (.inl rfl) hun
  have : ∀ t, G.ReachIn {v | ¬ G.NearPair z x v} u t →
      (t ∈ Z ∧ G.ReachIn {v | (v ∈ Z ∨ G.NearPair a b v) ∧ ¬ G.NearPair z x v} u t) ∨
        ∃ w, G.NearPair a b w ∧
        G.ReachIn {v | (v ∈ Z ∨ G.NearPair a b v) ∧ ¬ G.NearPair z x v} u w := by
    intro t ht
    induction ht with
    | refl => exact .inl ⟨huZ, .refl⟩
    | @tail p q _ hq ih =>
      rcases ih with ⟨hp, hr⟩ | h
      · have hq' := hZ.capped.boundary p hp q hq.1
        have hr' := Relation.ReflTransGen.tail hr ⟨hq.1, hq', hq.2⟩
        rcases hq' with h | h
        exacts [.inl ⟨h, hr'⟩, .inr ⟨q, h, hr'⟩]
      · exact .inr h
  exact (this t ht).resolve_left fun h ↦ htZ h.1

/-- **Three leaves, for a region cut off by an edge.** Let `Z` be a minimal region cut off by `a`
and `b` which contains no smaller region, and `z` a vertex of `Z` such that every vertex of `Z`
whose common neighbours with `a` and `b` are neighbours of `z` is adjacent to all common neighbours
of `z`, `a` and `b`. Of any three pairwise nonadjacent neighbours of `z` which have neighbours
outside the closed neighbourhood of `z`, one lies in `Z` and has these outside neighbours in a
clique. -/
private theorem IsMinimalRegion.three_leaves [Finite V] (hG : G.EvenHoleFree) {a b : V} {Z : Set V}
    (hZ : G.IsMinimalRegion a b Z) (hY : G.IsInclMinRegion Z) {z x₁ x₂ x₃ : V} (hz : z ∈ Z)
    (hdom : ∀ y ∈ Z, (∀ v, G.Adj y v → G.Adj a v → G.Adj b v → G.Adj z v) →
      ∀ v, G.Adj z v → G.Adj a v → G.Adj b v → G.Adj y v)
    (h₁ : G.Adj z x₁) (h₂ : G.Adj z x₂) (h₃ : G.Adj z x₃) (h₁₂ : G.Apart [x₁] [x₂])
    (h₁₃ : G.Apart [x₁] [x₃]) (h₂₃ : G.Apart [x₂] [x₃])
    (hx : ∀ x ∈ ({x₁, x₂, x₃} : Set V), ∃ w, G.Adj x w ∧ w ≠ z ∧ ¬ G.Adj z w) :
    ∃ x ∈ ({x₁, x₂, x₃} : Set V), x ∈ Z ∧ G.IsClique {v | G.Adj x v ∧ v ≠ z ∧ ¬ G.Adj z v} := by
  by_contra! hbad
  set X : Set V := {x₁, x₂, x₃} with hX
  have hadj : ∀ x ∈ X, G.Adj z x := by rintro x (rfl | rfl | rfl) <;> assumption
  have hap : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Apart [x] [y] := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
    exacts [absurd rfl hxy, h₁₂, h₁₃, h₁₂.symm, absurd rfl hxy, h₂₃, h₁₃.symm, h₂₃.symm,
      absurd rfl hxy]
  set W := {v | (v ∈ Z ∨ G.NearPair a b v) ∧ ¬ G.NearPair z z v} with hWdef
  have hnear : ∀ w, w ≠ z → ¬ G.Adj z w → ¬ G.NearPair z z w := by
    rintro w h1 h2 (h | h | h | h) <;> [exact h1 h; exact h1 h; exact h2 h; exact h2 h]
  have hzW : ∀ w ∈ W, w ≠ z ∧ ¬ G.Adj z w := fun w hw ↦
    ⟨fun h ↦ hw.2 (.inl h), fun h ↦ hw.2 (.inr (.inr (.inl h)))⟩
  have hzA : ∀ w ∈ W, G.Apart [z] [w] := fun w hw ↦
    apart_singleton.2 ⟨(hzW w hw).1.symm, (hzW w hw).2⟩
  have hfar := hZ.capped.far z hz
  have haW : a ∈ W := ⟨.inr (.inl rfl), hnear a (fun h ↦ hfar (.inl h.symm))
    fun h ↦ hfar (.inr (.inr (.inl h.symm)))⟩
  have hbW : b ∈ W := ⟨.inr (.inr (.inl rfl)), hnear b (fun h ↦ hfar (.inr (.inl h.symm)))
    fun h ↦ hfar (.inr (.inr (.inr h.symm)))⟩
  have hab : G.Adj a b := by
    rcases hZ.edge with rfl | h
    · obtain ⟨x, h, h', -⟩ := hZ.exists_private hG
      exact absurd h h'
    · exact h
  have bd : ∀ x ∈ X, x ∈ Z ∨ G.Adj a x ∨ G.Adj b x := by
    intro x hxX
    rcases hZ.capped.boundary z hz x (hadj x hxX) with h | rfl | rfl | h | h
    exacts [.inl h, absurd (hadj _ hxX) (hzW _ haW).2, absurd (hadj _ hxX) (hzW _ hbW).2,
      .inr (.inl h), .inr (.inr h)]
  have inW : ∀ x ∈ Z, ∀ v, G.Adj x v → v ≠ z → ¬ G.Adj z v → v ∈ W := fun x hx v h h1 h2 ↦
    ⟨hZ.capped.boundary x hx v h, hnear v h1 h2⟩
  have hset : ∀ x ∈ X, {w | w ∈ W ∧ ¬ G.Adj w x} =
      {v | (v ∈ Z ∨ G.NearPair a b v) ∧ ¬ G.NearPair z x v} := by
    intro x hxX
    ext w
    constructor
    · rintro ⟨hw, h⟩
      refine ⟨hw.1, ?_⟩
      rintro (h' | rfl | h' | h')
      exacts [(hzW w hw).1 h', (hzW _ hw).2 (hadj _ hxX), (hzW w hw).2 h', h h'.symm]
    · rintro ⟨hw, h⟩
      exact ⟨⟨hw, hnear w (fun h' ↦ h (.inl h')) fun h' ↦ h (.inr (.inr (.inl h')))⟩,
        fun h' ↦ h (.inr (.inr (.inr h'.symm)))⟩
  refine hG.false_of_leaves (hZ.connOn (.inl rfl) hz hz) hzW haW hbW hab h₁ h₂ h₃ h₁₂ h₂₃ h₁₃.symm
    ?_ ?_ ?_
  · intro x hxX
    rcases bd x hxX with h | h | h
    · obtain ⟨w, hw, h1, h2⟩ := hx x hxX
      exact ⟨w, inW x h w hw h1 h2, hw⟩
    · exact ⟨a, haW, h.symm⟩
    · exact ⟨b, hbW, h.symm⟩
  · -- the neighbours of two leaves are joined apart from the third one
    intro x hxX y hyX y' hyX' hxy hxy' hyy' u u' hu hu' hyu hyu'
    by_cases hxZ : x ∈ Z
    · have := hZ.connOn (c := z) (d := x) (.inr (hadj x hxX)) hz hxZ
      rw [← hset x hxX] at this
      exact this u hu u' hu'
    have common : ∀ {y y' c u u' : V}, y ∈ X → y' ∈ X → x ≠ y → x ≠ y' → y ≠ y' → c ∈ W →
        G.Adj c x → u ∈ {w | w ∈ W ∧ ¬ G.Adj w x} → u' ∈ {w | w ∈ W ∧ ¬ G.Adj w x} →
        G.Adj y u → G.Adj y' u' →
        G.Attached {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w} c →
        G.Attached {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u' w} c →
        G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u u' :=
        fun {y y' c u u'} h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      ↦ hG.reachIn_of_common hzW (hadj x hxX) (hadj y h1) (hadj y' h2) (hap x hxX y h1 h3)
        (hap x hxX y' h2 h4) (hap y h1 y' h2 h5) h6 h7 h8 h9 h10 h11
    have near : ∀ u ∈ {w | w ∈ W ∧ ¬ G.Adj w x}, ∃ w, G.NearPair a b w ∧
        G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w := by
      intro u hu
      rw [hset x hxX] at hu ⊢
      exact hZ.exists_near hz (hadj x hxX) hu.1 hu.2
    -- the case of a leaf adjacent to only one vertex of the edge
    have single : ∀ c d, c ∈ W → d ∈ W → G.Adj c d → (∀ w, G.NearPair a b w → G.NearPair c d w) →
        G.Adj c x → ¬ G.Adj d x → G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u u' := by
      intro c d hc hd hcd hn hcx hdx
      have key : ∀ u ∈ {w | w ∈ W ∧ ¬ G.Adj w x},
          G.Attached {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w} c := by
        intro u hu
        obtain ⟨w, hw, hr⟩ := near u hu
        rcases hn w hw with rfl | rfl | h | h
        · exact absurd hcx (ReachIn.mem hr hu).2
        · exact ⟨w, hr, hcd⟩
        · exact ⟨w, hr, h⟩
        · exact ⟨d, .tail hr ⟨h.symm, hd, hdx⟩, hcd⟩
      exact common hyX hyX' hxy hxy' hyy' hc hcx hu hu' hyu hyu' (key u hu) (key u' hu')
    have hx' := (bd x hxX).resolve_left hxZ
    by_cases hax : G.Adj a x
    · by_cases hbx : G.Adj b x
      · -- the leaf is adjacent to both vertices of the edge
        have key : ∀ y ∈ X, x ≠ y → ∃ v ∈ {w | w ∈ W ∧ ¬ G.Adj w x}, G.Adj y v ∧ G.Adj a v ∧
            G.Adj b v := by
          intro y hyX hxy
          have hyn : ¬ G.Adj y x := (hap x hxX y hyX hxy).symm y (by simp) x (by simp) |>.2
          have hyZ : y ∈ Z := by
            rcases bd y hyX with h | h | h
            · exact h
            · exact (hG.not_adj_two (hadj x hxX) (hadj y hyX) (hap x hxX y hyX hxy) (hzA a haW) hax
                h).elim
            · exact (hG.not_adj_two (hadj x hxX) (hadj y hyX) (hap x hxX y hyX hxy) (hzA b hbW) hbx
                h).elim
          have h := mt (hdom y hyZ) fun h ↦ hyn (h x (hadj x hxX) hax hbx)
          push Not at h
          obtain ⟨v, hyv, hav, hbv, hzv⟩ := h
          have hvW : v ∈ W := ⟨.inr (.inr (.inr (.inl hav))),
            hnear v (by rintro rfl; exact (hzW a haW).2 hav.symm) hzv⟩
          exact ⟨v, ⟨hvW, hG.not_adj_two (hadj y hyX) (hadj x hxX) (hap x hxX y hyX hxy).symm
            (hzA v hvW) hyv.symm⟩, hyv, hav, hbv⟩
        obtain ⟨v, hv, hyv, hav, hbv⟩ := key y hyX hxy
        obtain ⟨v', hv', hyv', hav', hbv'⟩ := key y' hyX' hxy'
        have touch : ∀ u ∈ {w | w ∈ W ∧ ¬ G.Adj w x}, ∃ c ∈ W, (c = a ∨ c = b) ∧ G.Adj c x ∧
            G.Attached {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} u w} c := by
          intro u hu
          obtain ⟨w, hw, hr⟩ := near u hu
          rcases hw with rfl | rfl | h | h
          · exact absurd hax (ReachIn.mem hr hu).2
          · exact absurd hbx (ReachIn.mem hr hu).2
          · exact ⟨a, haW, .inl rfl, hax, w, hr, h⟩
          · exact ⟨b, hbW, .inr rfl, hbx, w, hr, h⟩
        have both : ∀ v, G.Adj a v → G.Adj b v → ∀ c, c = a ∨ c = b →
            G.Attached {w | G.ReachIn {w | w ∈ W ∧ ¬ G.Adj w x} v w} c := by
          rintro v h1 h2 c (rfl | rfl)
          exacts [⟨v, .refl, h1⟩, ⟨v, .refl, h2⟩]
        obtain ⟨c, hc, hc', hcx, h1⟩ := touch u hu
        obtain ⟨d, hd, hd', hdx, h2⟩ := touch u' hu'
        have r1 := common hyX hyX' hxy hxy' hyy' hc hcx hu hv' hyu hyv' h1 (both v' hav' hbv' c hc')
        have r2 := common hyX hyX' hxy hxy' hyy' hd hdx hv hu' hyv hyu' (both v hav hbv d hd') h2
        have r3 :=
          common hyX hyX' hxy hxy' hyy' haW hax hv hv' hyv hyv' (both v hav hbv a (.inl rfl))
          (both v' hav' hbv' a (.inl rfl))
        exact (r1.trans (ReachIn.symm r3 hv)).trans r2
      · exact single a b haW hbW hab (fun _ h ↦ h) hax hbx
    · refine single b a hbW haW hab.symm ?_ (hx'.resolve_left hax) hax
      rintro w (h | h | h | h)
      exacts [.inr (.inl h), .inl h, .inr (.inr (.inr h)), .inr (.inr (.inl h))]
  · -- all legs reach the edge
    intro y₁ y₂ y₃ t₁ t₂ t₃ E₁ E₂ E₃ S hy C
    rcases bd y₂ hy with hyZ | h
    swap
    · exact .inr h
    have hyt := S.apart₁₂.2.2 t₁ (by simp) y₂ (by simp)
    obtain ⟨v, hv, hyv, hvt, htv⟩ := hG.exists_far (W := W) ⟨hyt.1.symm, fun h ↦ hyt.2 h.symm⟩
      fun h ↦ hbad y₂ hy hyZ (IsClique.subset (s := {v | v ∈ W ∧ G.Adj y₂ v})
        (fun v (hv : G.Adj y₂ v ∧ v ≠ z ∧ ¬ G.Adj z v) ↦ ⟨inW y₂ hyZ v hv.1 hv.2.1 hv.2.2, hv.1⟩) h)
    have hvn : ¬ G.NearPair z t₁ v := by
      rintro (h | h | h | h)
      exacts [(hzW v hv).1 h, hvt h, (hzW v hv).2 h, htv h]
    obtain ⟨w, hwZ, hr⟩ := hY.exists_escape hG hz S C
      (fun v hv h1 h2 ↦ ⟨.inl hv, hnear v h1 h2⟩) hyv hvn
    have key : ∀ w, G.ReachIn {u | ¬ G.NearPair z t₁ u} v w →
        (w ∈ Z ∧ G.ReachIn {u | u ∈ W ∧ ¬ G.NearPair z t₁ u} v w) ∨
          ∃ w, G.NearPair a b w ∧ G.ReachIn {u | u ∈ W ∧ ¬ G.NearPair z t₁ u} v w := by
      intro w hw
      induction hw with
      | refl =>
        rcases hv.1 with h | h
        exacts [.inl ⟨h, .refl⟩, .inr ⟨v, h, .refl⟩]
      | @tail p q _ hpq ih =>
        rcases ih with ⟨hp, hr⟩ | h
        · have hq := hZ.capped.boundary p hp q hpq.1
          have hqW : q ∈ W := ⟨hq, hnear q (fun h ↦ hpq.2 (.inl h))
            fun h ↦ hpq.2 (.inr (.inr (.inl h)))⟩
          have hr' := Relation.ReflTransGen.tail hr ⟨hpq.1, hqW, hpq.2⟩
          rcases hq with hq | hq
          exacts [.inl ⟨hq, hr'⟩, .inr ⟨q, hq, hr'⟩]
        · exact .inr h
    obtain ⟨w, hw, hr⟩ := (key w hr).resolve_left fun h ↦ hwZ h.1
    have hsub : ∀ u, G.ReachIn {u | u ∈ W ∧ ¬ G.NearPair z t₁ u} v u → u ∈ W ∧
        ¬ G.NearPair z t₁ u := fun u hu ↦
      ReachIn.mem hu ⟨hv, hvn⟩
    refine .inl ⟨{u | G.ReachIn {u | u ∈ W ∧ ¬ G.NearPair z t₁ u} v u}, connOn_component v,
      fun u hu ↦ (hsub u hu).1, fun u hu ↦ ⟨fun h ↦ (hsub u hu).2 (.inr (.inl h)),
        fun h ↦ (hsub u hu).2 (.inr (.inr (.inr h)))⟩, ⟨y₂, by simp, .inr ⟨v, .refl, hyv⟩⟩, ?_⟩
    rcases hw with rfl | rfl | h | h
    exacts [⟨_, .inl rfl, .inl hr⟩, ⟨_, .inr rfl, .inl hr⟩, ⟨a, .inl rfl, .inr ⟨w, hr, h⟩⟩,
      ⟨b, .inr rfl, .inr ⟨w, hr, h⟩⟩]

/-- A minimal region `Z` which contains no smaller region has a vertex `z` such that no vertex of
`Z` has a closed neighbourhood properly contained in that of `z`, and such that, of any three
pairwise nonadjacent neighbours of `z` which have neighbours outside the closed neighbourhood of
`z`, one lies in `Z` and has these outside neighbours in a clique. -/
private theorem IsMinimalRegion.exists_vertex [Finite V] (hG : G.EvenHoleFree) {a b : V} {Z : Set V}
    (hZ : G.IsMinimalRegion a b Z) (hY : G.IsInclMinRegion Z) : ∃ z ∈ Z,
      (∀ x ∈ Z, {v | v = x ∨ G.Adj x v} ⊆ {v | v = z ∨ G.Adj z v} →
        {v | v = z ∨ G.Adj z v} ⊆ {v | v = x ∨ G.Adj x v}) ∧
      ∀ x₁ x₂ x₃ : V, G.Adj z x₁ → G.Adj z x₂ → G.Adj z x₃ → G.Apart [x₁] [x₂] →
        G.Apart [x₁] [x₃] → G.Apart [x₂] [x₃] →
        (∀ x ∈ ({x₁, x₂, x₃} : Set V), ∃ w, G.Adj x w ∧ w ≠ z ∧ ¬ G.Adj z w) →
        ∃ x ∈ ({x₁, x₂, x₃} : Set V), x ∈ Z ∧
          G.IsClique {v | G.Adj x v ∧ v ≠ z ∧ ¬ G.Adj z v} := by
  set S : V → Set V := fun z ↦ {v | G.Adj z v ∧ G.Adj a v ∧ G.Adj b v} with hS
  set N : V → Set V := fun z ↦ {v | v = z ∨ G.Adj z v} with hN
  obtain ⟨z, hz, hmin⟩ :=
    Set.exists_min_image Z (fun z ↦ (S z).ncard * (Nat.card V + 1) + (N z).ncard)
    (Set.toFinite _) hZ.capped.nonempty
  have hle : ∀ z, (N z).ncard ≤ Nat.card V := fun z ↦ by
    rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  -- a smaller set of common neighbours is equal
  have key : ∀ x ∈ Z, S x ⊆ S z → S x = S z := by
    intro x hx h
    refine Set.eq_of_subset_of_ncard_le h ?_ (Set.toFinite _)
    by_contra! hlt
    have h1 := hmin x hx
    have h2 := hle x
    have h3 : ((S x).ncard + 1) * (Nat.card V + 1) ≤ (S z).ncard * (Nat.card V + 1) :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul] at h3
    omega
  refine ⟨z, hz, fun x hx h ↦ ?_, fun x₁ x₂ x₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hx ↦
    hZ.three_leaves hG hY hz (fun y hy h v h1 h2 h3 ↦ ?_) h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hx⟩
  · have hsub : S x ⊆ S z := by
      rintro v ⟨h1, h2, h3⟩
      refine ⟨(h (.inr h1)).resolve_left ?_, h2, h3⟩
      rintro rfl
      exact hZ.capped.far _ hz (.inr (.inr (.inl h2)))
    have h1 := hmin x hx
    simp only [key x hx hsub] at h1
    exact (Set.eq_of_subset_of_ncard_le h (by change (N z).ncard ≤ (N x).ncard; omega)
      (Set.toFinite _)).symm.subset
  · have : v ∈ S y := by
      rw [key y hy fun w hw ↦ ⟨h w hw.1 hw.2.1 hw.2.2, hw.2⟩]; exact ⟨h1, h2, h3⟩
    exact this.1

/-- **Dirac's lemma**, relative form. Let `H` be a set of vertices containing no hole, and `E` a
nonempty subset of `H` such that the vertices of `H` outside `E` with a neighbour in `E` form a
clique. Then some vertex of `E` is simplicial in `H`: its neighbours in `H` form a clique. -/
private theorem exists_simplicial [Finite V] {H : Set V}
    (hH : ∀ u a b : V, ∀ l : List V, l ≠ [] → G.IndList (a :: (l ++ [b])) → G.Adj u a →
      G.Adj u b → G.Apart [u] l → ¬ ∀ x ∈ u :: a :: (l ++ [b]), x ∈ H) (n : ℕ) :
    ∀ E : Set V, E.ncard = n → E ⊆ H → E.Nonempty →
      G.IsClique {v | v ∈ H ∧ v ∉ E ∧ ∃ e ∈ E, G.Adj e v} →
      ∃ x ∈ E, G.IsClique {v | v ∈ H ∧ G.Adj x v} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro E rfl hEH ⟨e₀, he₀⟩ hQ
    set Q := {v | v ∈ H ∧ v ∉ E ∧ ∃ e ∈ E, G.Adj e v} with hQdef
    by_cases hcl : G.IsClique (E ∪ Q)
    · refine ⟨e₀, he₀, hcl.subset ?_⟩
      rintro v ⟨hv, hev⟩
      by_cases hvE : v ∈ E
      · exact .inl hvE
      · exact .inr ⟨hv, hvE, e₀, he₀, hev⟩
    -- a pair `u`, `v` with `v ∈ E` and all outside neighbours of `E` adjacent to `u`
    obtain ⟨u, v, hv, huv, hnuv, hu, huQ⟩ : ∃ u v, v ∈ E ∧ u ≠ v ∧ ¬ G.Adj u v ∧ u ∈ E ∪ Q ∧
        ∀ q ∈ Q, q ≠ u → G.Adj u q := by
      by_cases h1 : ∃ q ∈ Q, ∃ v ∈ E, ¬ G.Adj q v
      · obtain ⟨q, hq, v, hv, hqv⟩ := h1
        exact ⟨q, v, hv, by rintro rfl; exact hq.2.1 hv, hqv, .inr hq,
          fun q' hq' h ↦ hQ hq hq' h.symm⟩
      · push Not at h1
        simp only [IsClique, Set.Pairwise] at hcl
        push Not at hcl
        obtain ⟨p, hp, q, hq, hpq, hnpq⟩ := hcl
        rcases hp with hp | hp <;> rcases hq with hq | hq
        · exact ⟨p, q, hq, hpq, hnpq, .inl hp, fun r hr _ ↦ (h1 r hr p hp).symm⟩
        · exact absurd (h1 q hq p hp).symm hnpq
        · exact absurd (h1 p hp q hq) hnpq
        · exact absurd (hQ hp hq hpq) hnpq
    -- the component of `v` in `E` after deleting the neighbours of `u`
    set E' := {w | G.ReachIn {w | w ∈ E ∧ w ≠ u ∧ ¬ G.Adj u w} v w} with hE'
    have hvE' : v ∈ {w | w ∈ E ∧ w ≠ u ∧ ¬ G.Adj u w} := ⟨hv, huv.symm, hnuv⟩
    have hsub : ∀ w ∈ E', w ∈ E ∧ w ≠ u ∧ ¬ G.Adj u w := fun w hw ↦ ReachIn.mem hw hvE'
    have hconn : G.ConnOn E' := fun x hx y hy ↦
      (ReachIn.symm (reachIn_component hx) (.refl : G.ReachIn _ v v)).trans (reachIn_component hy)
    have hlt : E' ⊂ E := by
      refine ⟨fun w hw ↦ (hsub w hw).1, fun h ↦ ?_⟩
      rcases hu with hu | ⟨-, -, e, he, heu⟩
      · exact (hsub u (h hu)).2.1 rfl
      · exact (hsub e (h he)).2.2 heu.symm
    have huN : ∀ w, w ∈ H → w ∉ E' → (∃ e ∈ E', G.Adj e w) → G.Adj u w := by
      rintro w hwH hwE' ⟨e, he, hew⟩
      by_contra hn
      have hwu : w ≠ u := by rintro rfl; exact (hsub e he).2.2 hew.symm
      by_cases hwE : w ∈ E
      · exact hwE' (.tail he ⟨hew, hwE, hwu, hn⟩)
      · exact hn (huQ w ⟨hwH, hwE, e, (hsub e he).1, hew⟩ hwu)
    have huH : u ∈ H := by
      rcases hu with hu | hu
      · exact hEH hu
      · exact hu.1
    obtain ⟨x, hx, hxc⟩ := ih _ (Set.ncard_lt_ncard hlt (Set.toFinite _)) E' rfl
      (hlt.1.trans hEH) ⟨v, .refl⟩ (by
        rintro s ⟨hsH, hsE, hs⟩ t ⟨htH, htE, ht⟩ hst
        by_contra hnst
        obtain ⟨l, hl, hl0, hlE⟩ := exists_indList hconn hst hnst
          (by obtain ⟨e, he, h⟩ := hs; exact ⟨e, he, h.symm⟩)
          (by obtain ⟨e, he, h⟩ := ht; exact ⟨e, he, h.symm⟩)
        refine hH u s t l hl0 hl (huN s hsH hsE hs) (huN t htH htE ht) ?_ ?_
        · intro y hy w hw
          obtain rfl := List.mem_singleton.1 hy
          have := hsub w (hlE w hw)
          exact ⟨this.2.1.symm, this.2.2⟩
        · intro w hw
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | hw | rfl
          · exact huH
          · exact hsH
          · exact hEH (hsub w (hlE w hw)).1
          · exact htH)
    exact ⟨x, hlt.1 hx, hxc⟩

/-- A vertex whose neighbours in the neighbourhood of `z` form a clique, and whose other neighbours
apart from `z` form a clique, is bisimplicial. -/
private theorem isBisimplicial_of_leaf {z x : V} (hx : G.Adj z x)
    (h₁ : G.IsClique {v | v ∈ G.neighborSet z ∧ G.Adj x v})
    (h₂ : G.IsClique {v | G.Adj x v ∧ v ≠ z ∧ ¬ G.Adj z v}) : G.IsBisimplicial x := by
  refine ⟨insert z {v | v ∈ G.neighborSet z ∧ G.Adj x v}, _, ?_, h₂, ?_⟩
  · rw [isClique_insert]
    exact ⟨h₁, fun v hv _ ↦ hv.1⟩
  · ext v
    simp only [mem_neighborSet, Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases h1 : v = z
      · exact .inl (.inl h1)
      · by_cases h2 : G.Adj z v
        · exact .inl (.inr ⟨h2, h⟩)
        · exact .inr ⟨h, h1, h2⟩
    · rintro ((rfl | h) | h)
      · exact hx.symm
      · exact h.2
      · exact h.1

/-- Let `Y` be a region cut off by `p` and `q` inside a minimal region `Z`. There is no vertex `z`
of `Y` such that no vertex of `Y` has a closed neighbourhood properly contained in that of `z`, and
such that, of any three pairwise nonadjacent neighbours of `z` which have neighbours outside the
closed neighbourhood of `z`, one lies in `Y` and has these outside neighbours in a clique. -/
private theorem IsMinimalRegion.false_of_vertex [Finite V] (hG : G.EvenHoleFree) {a b p q : V}
    {Z Y : Set V} (hZ : G.IsMinimalRegion a b Z) (hYZ : Y ⊆ Z) (hpq : G.IsCapped p q Y) {z : V}
    (hz : z ∈ Y) (hmin : ∀ x ∈ Y, {v | v = x ∨ G.Adj x v} ⊆ {v | v = z ∨ G.Adj z v} →
      {v | v = z ∨ G.Adj z v} ⊆ {v | v = x ∨ G.Adj x v})
    (three : ∀ x₁ x₂ x₃ : V, G.Adj z x₁ → G.Adj z x₂ → G.Adj z x₃ → G.Apart [x₁] [x₂] →
      G.Apart [x₁] [x₃] → G.Apart [x₂] [x₃] →
      (∀ x ∈ ({x₁, x₂, x₃} : Set V), ∃ w, G.Adj x w ∧ w ≠ z ∧ ¬ G.Adj z w) →
      ∃ x ∈ ({x₁, x₂, x₃} : Set V), x ∈ Y ∧
        G.IsClique {v | G.Adj x v ∧ v ≠ z ∧ ¬ G.Adj z v}) : False := by
  have hzZ := hYZ hz
  -- the connected set seen by `z`
  set U := {v | (v ∈ Z ∨ G.NearPair a b v) ∧ ¬ G.NearPair z z v} with hUdef
  have hU : G.ConnOn U := hZ.connOn (.inl rfl) hzZ hzZ
  have hzU : ∀ w ∈ U, w ≠ z ∧ ¬ G.Adj z w := fun w hw ↦
    ⟨fun h ↦ hw.2 (.inl h), fun h ↦ hw.2 (.inr (.inr (.inl h)))⟩
  have hnear : ∀ w, w ≠ z → ¬ G.Adj z w → ¬ G.NearPair z z w := by
    rintro w h1 h2 (h | h | h | h) <;> [exact h1 h; exact h1 h; exact h2 h; exact h2 h]
  have hfar := hZ.capped.far z hzZ
  have haz : a ≠ z ∧ ¬ G.Adj z a :=
    ⟨fun h ↦ hfar (.inl h.symm), fun h ↦ hfar (.inr (.inr (.inl h.symm)))⟩
  have hbz : b ≠ z ∧ ¬ G.Adj z b :=
    ⟨fun h ↦ hfar (.inr (.inl h.symm)), fun h ↦ hfar (.inr (.inr (.inr h.symm)))⟩
  have haU : a ∈ U := ⟨.inr (.inl rfl), hnear a haz.1 haz.2⟩
  have hbU : b ∈ U := ⟨.inr (.inr (.inl rfl)), hnear b hbz.1 hbz.2⟩
  have attach : ∀ x, G.Adj z x → (∃ w, G.Adj x w ∧ w ≠ z ∧ ¬ G.Adj z w) → G.Attached U x := by
    rintro x hx ⟨w, hxw, hw1, hw2⟩
    rcases hZ.capped.boundary z hzZ x hx with hxZ | hxn
    · exact ⟨w, ⟨hZ.capped.boundary x hxZ w hxw, hnear w hw1 hw2⟩, hxw⟩
    · rcases hxn with rfl | rfl | h | h
      · exact absurd hx haz.2
      · exact absurd hx hbz.2
      · exact ⟨a, haU, h.symm⟩
      · exact ⟨b, hbU, h.symm⟩
  -- a neighbour of `z` with a nonneighbour in the neighbourhood of `z` is attached
  have att : ∀ x y, G.Adj z x → G.Adj z y → x ≠ y → ¬ G.Adj x y → G.Attached U x := by
    intro x y hx hy hxy hnxy
    refine attach x hx ?_
    by_contra! hc
    have hsub : {v | v = x ∨ G.Adj x v} ⊆ {v | v = z ∨ G.Adj z v} := by
      rintro v (rfl | h)
      · exact .inr hx
      · by_cases h1 : v = z
        · exact .inl h1
        · exact .inr (hc v h h1)
    have hxY : x ∈ Y := by
      have hzfar := hpq.far z hz
      rcases hpq.boundary z hz x hx with h | rfl | rfl | h | h
      · exact h
      · exact absurd (.inr (.inr (.inl hx.symm))) hzfar
      · exact absurd (.inr (.inr (.inr hx.symm))) hzfar
      · rcases hsub (.inr h.symm : p ∈ {v | v = x ∨ G.Adj x v}) with h' | h'
        · exact absurd (.inl h'.symm) hzfar
        · exact absurd (.inr (.inr (.inl h'.symm))) hzfar
      · rcases hsub (.inr h.symm : q ∈ {v | v = x ∨ G.Adj x v}) with h' | h'
        · exact absurd (.inr (.inl h'.symm)) hzfar
        · exact absurd (.inr (.inr (.inr h'.symm))) hzfar
    have : y ∈ {v | v = x ∨ G.Adj x v} := hmin x hxY hsub (.inr hy)
    rcases this with h | h
    · exact hxy h.symm
    · exact hnxy h
  set H := G.neighborSet z with hHdef
  have hbad := hZ.bad z hzZ
  -- no holes in the neighbourhood of `z`
  have hH : ∀ u c d : V, ∀ l : List V, l ≠ [] → G.IndList (c :: (l ++ [d])) → G.Adj u c →
      G.Adj u d → G.Apart [u] l → ¬ ∀ x ∈ u :: c :: (l ++ [d]), x ∈ H := by
    intro u c d l hl h hc hd hu hall
    refine hG.no_hole_in_neighborhood hU hzU hl h hc hd hu fun x hx ↦ ⟨hall x hx, ?_⟩
    obtain ⟨e, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    have hcd : c ≠ d ∧ ¬ G.Adj c d := (IndList.cons_cons.1 h).2.1 c (by simp) d (by simp)
    have hzx := hall x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    have hue := hu u (by simp) e (by simp)
    rcases hx with rfl | rfl | hx | rfl
    · exact att _ e hzx (hall e (by simp)) hue.1 hue.2
    · exact att _ d hzx (hall d (by simp)) hcd.1 hcd.2
    · have := hu u (by simp) x (by simpa using hx)
      exact att _ u hzx (hall u (by simp)) this.1.symm fun h' ↦ this.2 h'.symm
    · exact att _ c hzx (hall c (by simp)) hcd.1.symm fun h' ↦ hcd.2 h'.symm
  -- a simplicial vertex of the region with a clique of other neighbours is impossible
  have good : ∀ x, G.Adj z x → x ∈ Y → G.IsClique {v | v ∈ H ∧ G.Adj x v} →
      ¬ G.IsClique {v | G.Adj x v ∧ v ≠ z ∧ ¬ G.Adj z v} := fun x hx hxY h1 h2 ↦
    hZ.bad x (hYZ hxY) (isBisimplicial_of_leaf hx h1 h2)
  obtain ⟨x₁, hx₁, hs₁⟩ := exists_simplicial hH _ H rfl subset_rfl (by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact hbad ⟨∅, ∅, by simp, by simp, by rw [← hHdef, hne]; simp⟩) (by
      rintro v ⟨h, h', -⟩; exact absurd h h')
  set H₁ := {v | v ∈ H ∧ v ≠ x₁ ∧ ¬ G.Adj x₁ v} with hH₁
  have hH₁n : ¬ G.IsClique H₁ := by
    intro hc
    refine hbad ⟨insert x₁ {v | v ∈ H ∧ G.Adj x₁ v}, H₁, ?_, hc, ?_⟩
    · rw [isClique_insert]
      exact ⟨hs₁, fun v hv _ ↦ hv.2⟩
    · ext v
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, hH₁]
      constructor
      · intro h
        by_cases h1 : v = x₁
        · exact .inl (.inl h1)
        · by_cases h2 : G.Adj x₁ v
          · exact .inl (.inr ⟨h, h2⟩)
          · exact .inr ⟨h, h1, h2⟩
      · rintro ((rfl | h) | h)
        · exact hx₁
        · exact h.1
        · exact h.1
  obtain ⟨x₂, hx₂, hs₂⟩ := exists_simplicial hH _ H₁ rfl (fun v hv ↦ hv.1) (by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact hH₁n (by rw [hne]; simp)) (by
      refine hs₁.subset ?_
      rintro v ⟨hv, hv', e, he, hev⟩
      refine ⟨hv, ?_⟩
      by_contra hn
      refine hv' ⟨hv, ?_, hn⟩
      rintro rfl
      exact he.2.2 hev.symm)
  obtain ⟨x₃, hx₃, h32, hn32⟩ : ∃ x₃ ∈ H₁, x₃ ≠ x₂ ∧ ¬ G.Adj x₂ x₃ := by
    by_contra! hc
    refine hH₁n fun v hv w hw hvw ↦ ?_
    by_cases h1 : v = x₂
    · subst h1; exact hc w hw hvw.symm
    · by_cases h2 : w = x₂
      · subst h2; exact (hc v hv hvw).symm
      · exact hs₂ ⟨hv.1, hc v hv h1⟩ ⟨hw.1, hc w hw h2⟩ hvw
  have single : ∀ x y : V, x ≠ y → ¬ G.Adj x y → G.Apart [x] [y] := by
    intro x y h1 h2 c hc d hd
    obtain rfl := List.mem_singleton.1 hc
    obtain rfl := List.mem_singleton.1 hd
    exact ⟨h1, h2⟩
  have triple : ∀ s ∈ H, s ≠ x₁ → ¬ G.Adj x₁ s → s ≠ x₂ → ¬ G.Adj x₂ s →
      s ∈ Y ∧ G.IsClique {v | G.Adj s v ∧ v ≠ z ∧ ¬ G.Adj z v} := by
    intro s hs h1 h2 h3 h4
    have ap₁₂ := single x₁ x₂ hx₂.2.1.symm hx₂.2.2
    have ap₁₃ := single x₁ s h1.symm h2
    have ap₂₃ := single x₂ s h3.symm h4
    have ne : ∀ x, G.Adj z x → G.Attached U x → ∃ w, G.Adj x w ∧ w ≠ z ∧ ¬ G.Adj z w := by
      rintro x - ⟨w, hw, hxw⟩; exact ⟨w, hxw, hzU w hw⟩
    obtain ⟨x, hx, hxY, hxc⟩ := three x₁ x₂ s hx₁ hx₂.1 hs ap₁₂ ap₁₃ ap₂₃ (by
      rintro x (rfl | rfl | rfl)
      · exact ne _ hx₁ (att _ x₂ hx₁ hx₂.1 hx₂.2.1.symm hx₂.2.2)
      · exact ne _ hx₂.1 (att _ x₁ hx₂.1 hx₁ hx₂.2.1 fun h ↦ hx₂.2.2 h.symm)
      · exact ne _ hs (att _ x₁ hs hx₁ h1 fun h ↦ h2 h.symm))
    rcases hx with rfl | rfl | rfl
    · exact absurd hxc (good _ hx₁ hxY hs₁)
    · exact absurd hxc (good _ hx₂.1 hxY hs₂)
    · exact ⟨hxY, hxc⟩
  -- the component of `x₃` among the vertices nonadjacent to `x₁` and `x₂`
  set E := {v | v ∈ H ∧ v ≠ x₁ ∧ ¬ G.Adj x₁ v ∧ v ≠ x₂ ∧ ¬ G.Adj x₂ v} with hEdef
  have hx₃E : x₃ ∈ E := ⟨hx₃.1, hx₃.2.1, hx₃.2.2, h32, hn32⟩
  set E₃ := {w | G.ReachIn E x₃ w} with hE₃
  have hsub : ∀ w ∈ E₃, w ∈ E := fun w hw ↦ ReachIn.mem hw hx₃E
  have hconn : G.ConnOn E₃ := fun x hx y hy ↦
    (ReachIn.symm (reachIn_component hx) (.refl : G.ReachIn _ x₃ x₃)).trans (reachIn_component hy)
  by_cases hQ : G.IsClique {v | v ∈ H ∧ v ∉ E₃ ∧ ∃ e ∈ E₃, G.Adj e v}
  · obtain ⟨x, hx, hxs⟩ := exists_simplicial hH _ E₃ rfl (fun w hw ↦ (hsub w hw).1) ⟨x₃, .refl⟩ hQ
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsub x hx
    obtain ⟨hxY, hxc⟩ := triple x h1 h2 h3 h4 h5
    exact good x h1 hxY hxs hxc
  · simp only [IsClique, Set.Pairwise] at hQ
    push Not at hQ
    -- two nonadjacent boundary vertices, one next to `x₁`, the other next to `x₂`
    have side : ∀ q', q' ∈ H → q' ∉ E₃ → (∃ e ∈ E₃, G.Adj e q') → G.Adj x₁ q' ∨ G.Adj x₂ q' := by
      rintro q' h1 h2 ⟨e, he, heq⟩
      by_contra! hc
      obtain ⟨-, -, h3, -, h4⟩ := hsub e he
      refine h2 (.tail he ⟨heq, h1, ?_, hc.1, ?_, hc.2⟩)
      · rintro rfl; exact h3 heq.symm
      · rintro rfl; exact h4 heq.symm
    have main : ∀ q₁ q₂ : V, q₁ ∈ H → q₂ ∈ H → q₁ ≠ q₂ → ¬ G.Adj q₁ q₂ →
        (∃ e ∈ E₃, G.Adj e q₁) → (∃ e ∈ E₃, G.Adj e q₂) → G.Adj x₁ q₁ → G.Adj x₂ q₂ → False := by
      intro q₁ q₂ hq₁ hq₂ hne hn he₁ he₂ h₁ h₂
      have h₁' : ¬ G.Adj x₂ q₁ := fun h ↦ hn (hs₂ ⟨hq₁, h⟩ ⟨hq₂, h₂⟩ hne)
      have h₂' : ¬ G.Adj x₁ q₂ := fun h ↦ hn (hs₁ ⟨hq₁, h₁⟩ ⟨hq₂, h⟩ hne)
      obtain ⟨l, hl, hl0, hlE⟩ := exists_indList hconn hne hn
        (by obtain ⟨e, he, h⟩ := he₁; exact ⟨e, he, h.symm⟩)
        (by obtain ⟨e, he, h⟩ := he₂; exact ⟨e, he, h.symm⟩)
      have hx₂q₁ : x₂ ≠ q₁ := by rintro rfl; exact hx₂.2.2 h₁
      have hx₁q₂ : x₁ ≠ q₂ := by rintro rfl; exact hx₂.2.2 h₂.symm
      -- the induced path `x₁, q₁, …, q₂, x₂`
      have hlist : G.IndList (x₁ :: q₁ :: (l ++ [q₂]) ++ [x₂]) := by
        have hL : G.PathLink (q₁ :: (l ++ [q₂])) [x₂] := by
          refine ⟨q₁ :: l, q₂, x₂, [], by simp, rfl, h₂.symm, ?_, by simp⟩
          intro c hc d hd
          obtain rfl := List.mem_singleton.1 hd
          rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨hx₂q₁.symm, fun h ↦ h₁' h.symm⟩
          · obtain ⟨-, -, -, h4, h5⟩ := hsub c (hlE c hc)
            exact ⟨h4, fun h ↦ h5 h.symm⟩
        have hL' := hL.glue hl trivial
        rw [List.cons_append]
        refine IndList.cons_cons.2 ⟨h₁, ?_, hL'⟩
        intro c hc d hd
        obtain rfl := List.mem_singleton.1 hc
        have hd : d ∈ (l ++ [q₂]) ++ [x₂] := hd
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with (hd | rfl) | rfl
        · obtain ⟨-, h2, h3, -, -⟩ := hsub d (hlE d hd)
          exact ⟨h2.symm, h3⟩
        · exact ⟨hx₁q₂, h₂'⟩
        · exact ⟨hx₂.2.1.symm, hx₂.2.2⟩
      have hmemH : ∀ c ∈ x₁ :: q₁ :: (l ++ [q₂]) ++ [x₂], c ∈ H := by
        intro c hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with (rfl | rfl | hc | rfl) | rfl
        exacts [hx₁, hq₁, (hsub c (hlE c hc)).1, hq₂, hx₂.1]
      obtain ⟨e₁, l', rfl⟩ := List.exists_cons_of_ne_nil hl0
      obtain ⟨y₁, y₂, r, hr⟩ : ∃ y₁ y₂ r, l' ++ [q₂] ++ [x₂] = y₁ :: y₂ :: r := by
        cases l' with
        | nil => exact ⟨q₂, x₂, [], rfl⟩
        | cons c l' =>
          cases l' with
          | nil => exact ⟨c, q₂, [x₂], rfl⟩
          | cons d l' => exact ⟨c, d, l' ++ [q₂] ++ [x₂], by simp⟩
      have hform : x₁ :: q₁ :: (e₁ :: l' ++ [q₂]) ++ [x₂] = [x₁, q₁, e₁, y₁, y₂] ++ r := by
        have : x₁ :: q₁ :: (e₁ :: l' ++ [q₂]) ++ [x₂] = x₁ :: q₁ :: e₁ :: (l' ++ [q₂] ++ [x₂]) := by
          simp
        rw [this, hr]; simp
      rw [hform] at hlist hmemH
      have h5 := hlist.left
      have hin : ∀ c ∈ [x₁, q₁, e₁, y₁, y₂], c ∈ H := fun c hc ↦
        hmemH c (List.mem_append_left _ hc)
      have he₁E : e₁ ∈ E₃ := hlE e₁ (by simp)
      have he₁ := hsub e₁ he₁E
      have he₁Z : e₁ ∈ Z := hYZ (triple e₁ he₁.1 he₁.2.1 he₁.2.2.1 he₁.2.2.2.1 he₁.2.2.2.2).1
      -- nonadjacencies in the path
      obtain ⟨a1, b1, c1⟩ := IndList.cons_cons.1 h5
      obtain ⟨a2, b2, c2⟩ := IndList.cons_cons.1 c1
      obtain ⟨a3, b3, c3⟩ := IndList.cons_cons.1 c2
      have n1 := b1 x₁ (by simp) e₁ (by simp)
      have n2 := b2 q₁ (by simp) y₁ (by simp)
      have n3 := b3 e₁ (by simp) y₂ (by simp)
      have H1 := hin x₁ (by simp)
      have H2 := hin q₁ (by simp)
      have H3 := hin e₁ (by simp)
      have H4 := hin y₁ (by simp)
      have H5 := hin y₂ (by simp)
      have t1 := att x₁ e₁ H1 H3 n1.1 n1.2
      have t2 := att q₁ y₁ H2 H4 n2.1 n2.2
      have t3 := att e₁ x₁ H3 H1 n1.1.symm fun h ↦ n1.2 h.symm
      have t4 := att y₁ q₁ H4 H2 n2.1.symm fun h ↦ n2.2 h.symm
      have t5 := att y₂ e₁ H5 H3 n3.1.symm fun h ↦ n3.2 h.symm
      have up : ∀ y, G.Adj z y → y ≠ e₁ → ¬ G.Adj y e₁ → G.Attached U y →
          ∃ w ∈ U, ¬ G.Adj w e₁ ∧ G.Adj w y := by
        rintro y hy h1 h2 ⟨w, hw, hyw⟩
        refine ⟨w, hw, fun h ↦ ?_, hyw.symm⟩
        rcases hG.not_square hy hyw h (show G.Adj e₁ z from H3.symm) (hzU w hw).1.symm h1
          with h' | h'
        · exact (hzU w hw).2 h'
        · exact h2 h'
      have flip : ∀ y, G.Attached U y → ∃ w ∈ U, G.Adj w y := fun y ⟨w, hw, h⟩ ↦ ⟨w, hw, h.symm⟩
      have hset : {w | w ∈ U ∧ ¬ G.Adj w e₁} =
          {v | (v ∈ Z ∨ G.NearPair a b v) ∧ ¬ G.NearPair z e₁ v} := by
        ext w
        constructor
        · rintro ⟨hw, h⟩
          refine ⟨hw.1, ?_⟩
          rintro (h' | rfl | h' | h')
          exacts [(hzU w hw).1 h', (hzU _ hw).2 H3, (hzU w hw).2 h', h h'.symm]
        · rintro ⟨hw, h⟩
          exact ⟨⟨hw, hnear w (fun h' ↦ h (.inl h')) fun h' ↦ h (.inr (.inr (.inl h')))⟩,
            fun h' ↦ h (.inr (.inr (.inr h'.symm)))⟩
      refine hG.no_path_five hU hzU (p₂ := e₁) ?_ ?_ h5 hin (flip _ t2) (flip _ t3)
        (up x₁ H1 n1.1 n1.2 t1) (up y₂ H5 n3.1.symm (fun h ↦ n3.2 h.symm) t5)
      · refine (triple e₁ he₁.1 he₁.2.1 he₁.2.2.1 he₁.2.2.2.1 he₁.2.2.2.2).2.subset ?_
        rintro w ⟨hw, h⟩
        exact ⟨h.symm, hzU w hw⟩
      · rw [hset]
        exact hZ.connOn (c := z) (d := e₁) (.inr H3) hzZ he₁Z
    obtain ⟨q₁, ⟨hq₁, hq₁', he₁⟩, q₂, ⟨hq₂, hq₂', he₂⟩, hne, hn⟩ := hQ
    rcases side q₁ hq₁ hq₁' he₁ with h1 | h1 <;> rcases side q₂ hq₂ hq₂' he₂ with h2 | h2
    · exact hn (hs₁ ⟨hq₁, h1⟩ ⟨hq₂, h2⟩ hne)
    · exact main q₁ q₂ hq₁ hq₂ hne hn he₁ he₂ h1 h2
    · exact main q₂ q₁ hq₂ hq₁ hne.symm (fun h ↦ hn h.symm) he₂ he₁ h2 h1
    · exact hn (hs₂ ⟨hq₁, h1⟩ ⟨hq₂, h2⟩ hne)

/-- A minimal region without bisimplicial vertices contains no inclusion-minimal region. -/
private theorem IsMinimalRegion.false_of_isInclMinRegion [Finite V] (hG : G.EvenHoleFree) {a b : V}
    {Z Y : Set V} (hZ : G.IsMinimalRegion a b Z) (hYZ : Y ⊆ Z) (hY : G.IsInclMinRegion Y) :
    False := by
  rcases hYZ.eq_or_ssubset with rfl | hlt
  · obtain ⟨z, hz, h1, h2⟩ := hZ.exists_vertex hG hY
    exact hZ.false_of_vertex hG subset_rfl hZ.capped hz h1 h2
  · obtain ⟨p, q, h | h⟩ := hY.1
    · -- a smaller region cut off by a vertex or an edge has a bisimplicial vertex
      obtain ⟨y, hy, hb⟩ := hZ.small p q Y h.1 h.2 (Set.ncard_lt_ncard hlt (Set.toFinite _))
      exact hZ.bad y (hYZ hy) hb
    · obtain ⟨z, hz, h1, h2⟩ := hY.exists_vertex hG h
      exact hZ.false_of_vertex hG hYZ h.1 hz h1 h2

/-- Every nonempty finite even-hole-free graph has a bisimplicial vertex. -/
theorem EvenHoleFree.exists_isBisimplicial [Finite V] [Nonempty V] (hG : G.EvenHoleFree) :
    ∃ v, G.IsBisimplicial v := by
  refine exists_isBisimplicial_of_regions ?_
  by_contra hc
  obtain ⟨a, b, Z, hZ⟩ := exists_isMinimalRegion hc
  -- an inclusion-minimal region inside `Z`
  have : ∃ Y, Y ⊆ Z ∧ G.IsInclMinRegion Y := by
    have hZr : G.IsRegion Z := ⟨a, b, .inl ⟨hZ.edge, hZ.capped⟩⟩
    have key : ∀ n, ∀ Y, Y.ncard = n → Y ⊆ Z → G.IsRegion Y → ∃ Y', Y' ⊆ Z ∧
        G.IsInclMinRegion Y' := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rintro Y rfl hYZ hY
        by_cases hm : ∃ Y', Y' ⊂ Y ∧ G.IsRegion Y'
        · obtain ⟨Y', hlt, hY'⟩ := hm
          exact ih _ (Set.ncard_lt_ncard hlt (Set.toFinite _)) Y' rfl (hlt.1.trans hYZ) hY'
        · push Not at hm
          exact ⟨Y, hYZ, hY, fun Y' h' ↦ hm Y' h'⟩
    exact key _ Z rfl subset_rfl hZr
  obtain ⟨Y, hYZ, hY⟩ := this
  exact hZ.false_of_isInclMinRegion hG hYZ hY

end SimpleGraph

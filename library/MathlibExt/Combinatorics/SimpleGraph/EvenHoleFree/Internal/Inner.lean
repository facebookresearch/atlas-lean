/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Border
public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Region
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lemmas

/-!
# A vertex of a minimal region cut off by a pyramid

An inclusion-minimal region of an even-hole-free graph cut off by a pyramid has a vertex `z`, with
an inclusion-minimal closed neighbourhood, such that, of any three pairwise nonadjacent neighbours
of `z` which have neighbours outside this closed neighbourhood, one lies in the region and has these
outside neighbours in a clique (`IsInclMinRegion.exists_vertex`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {Y : Set V} {z p q μ : V} {A B : List V}

/-- A walk leaving a region meets first a neighbour of `p` or of `q`. -/
private theorem IsCapped.walk (hY : G.IsCapped p q Y) {U : Set V} {u t : V} (hu : u ∈ Y)
    (h : G.ReachIn U u t) (ht : t ∉ Y) : ∃ w, (G.Adj w p ∨ G.Adj w q) ∧
      G.ReachIn {v | (v ∈ Y ∨ G.Attached Y v) ∧ v ∈ U} u w := by
  have key : ∀ t, G.ReachIn U u t →
      (t ∈ Y ∧ G.ReachIn {v | (v ∈ Y ∨ G.Attached Y v) ∧ v ∈ U} u t) ∨
        ∃ w, (G.Adj w p ∨ G.Adj w q) ∧ G.ReachIn {v | (v ∈ Y ∨ G.Attached Y v) ∧ v ∈ U} u w := by
    intro t ht
    induction ht with
    | refl => exact .inl ⟨hu, .refl⟩
    | @tail a b _ hab ih =>
      rcases ih with ⟨ha, hr⟩ | h
      swap
      · exact .inr h
      by_cases hb : b ∈ Y
      · exact .inl ⟨hb, .tail hr ⟨hab.1, .inl hb, hab.2⟩⟩
      have hr' := Relation.ReflTransGen.tail hr ⟨hab.1, .inr ⟨a, ha, hab.1.symm⟩, hab.2⟩
      rcases (hY.boundary a ha b hab.1).resolve_left hb with rfl | rfl | h | h
      · exact absurd (.inr (.inr (.inl hab.1.symm))) (hY.far a ha)
      · exact absurd (.inr (.inr (.inr hab.1.symm))) (hY.far a ha)
      · exact .inr ⟨b, .inl h.symm, hr'⟩
      · exact .inr ⟨b, .inr h.symm, hr'⟩
  exact (key t h).resolve_left fun h ↦ ht h.1

private theorem IsCapped.attached (hY : G.IsCapped p q Y) {w : V} (hw : G.Attached Y w) :
    w ∈ Y ∨ G.Adj w p ∨ G.Adj w q := by
  obtain ⟨a, ha, h⟩ := hw
  rcases hY.boundary a ha w h.symm with h' | rfl | rfl | h' | h'
  · exact .inl h'
  · exact absurd (.inr (.inr (.inl h))) (hY.far a ha)
  · exact absurd (.inr (.inr (.inr h))) (hY.far a ha)
  · exact .inr (.inl h'.symm)
  · exact .inr (.inr h'.symm)

/-- Let `z` be a vertex of an inclusion-minimal region and `x` equal or adjacent to `z`. From every
vertex outside the closed neighbourhood of `{z, x}` one can go out of the region avoiding this
closed neighbourhood. -/
private theorem IsInclMinRegion.exists_exit (hY : G.IsInclMinRegion Y) {x u : V} (hz : z ∈ Y)
    (hzx : z = x ∨ G.Adj z x) (hun : ¬ G.NearPair z x u) :
    ∃ t ∉ Y, G.ReachIn {v | ¬ G.NearPair z x v} u t := by
  by_contra! hc
  have hcap := isCapped_component hun
  refine hY.2 {w | G.ReachIn {v | ¬ G.NearPair z x v} u w} ⟨fun w hw ↦ ?_, fun h ↦ ?_⟩
    ⟨z, x, .inl ⟨hzx, hcap⟩⟩
  · by_contra hwY; exact hc w hwY hw
  · exact hcap.far z (h hz) (.inl rfl)

/-- A region `Y` cut off by `p` and `q` and a hole through `p` and `q`, such that the only vertex of
the hole which may have neighbours in `Y` is a neighbour `μ` of `p`. -/
private structure IsRimmed (G : SimpleGraph V) (Y : Set V) (p q : V) (A : List V) (μ : V)
    (B : List V) :
    Prop where
  cap : G.IsCapped p q Y
  loop : G.IsArcPair p q A (μ :: B)
  far : ∀ y ∈ Y, G.Apart [y] (p :: q :: (A ++ B))
  notin : μ ∉ Y

/-- The vertices of `Y`, its boundary and the hole outside the closed neighbourhood of `z`. -/
private def regionOutside (G : SimpleGraph V) (Y : Set V) (L : List V) (z : V) : Set V :=
  {v | (v ∈ Y ∨ G.Attached Y v ∨ v ∈ L) ∧ v ≠ z ∧ ¬ G.Adj z v}

/-- A region cut off by a pyramid is as in `IsRimmed` for a hole of this pyramid, and one of its
vertices is not adjacent to `μ`. -/
private theorem IsPyramidRegion.exists_isRimmed (hG : G.EvenHoleFree)
    (h : G.IsPyramidRegion p q Y) :
    ∃ A μ B, G.IsRimmed Y p q A μ B ∧ ∃ v ∈ Y, ¬ G.Adj v μ := by
  obtain ⟨hc, x₁, x₂, x₃, t₂, t₃, E₁, E₂, E₃, hP, ⟨v, hv, hxv⟩, h₁, h₃⟩ := h
  have pq : G.Apart [p] [q] := (hP.z₁.left_part (by simp)).2
  have l₃ : G.PathLink (x₃ :: E₃ ++ [t₃]) [q] := by
    simpa using (hP.l₁₃.right_part (A := x₁ :: E₁) (B := [q]) (by simp)).1.reverse
  have a₃ : G.Apart (x₁ :: E₁) (x₃ :: E₃ ++ [t₃]) :=
    Apart.reverse_right.1 (hP.l₁₃.right_part (A := x₁ :: E₁) (B := [q]) (by simp)).2
  have px₁ : G.Adj p x₁ :=
    (PathLink.singleton_iff.1 (show G.PathLink [p] (x₁ :: (E₁ ++ [q])) from hP.z₁)).1
  have px₂ : G.Adj p x₂ :=
    (PathLink.singleton_iff.1 (show G.PathLink [p] (x₂ :: (E₂ ++ [t₂])) from hP.z₂)).1
  have hμ : x₁ ∉ Y := fun h ↦ hc.far x₁ h (.inr (.inr (.inl px₁)))
  refine ⟨x₃ :: E₃ ++ [t₃], x₁, E₁,
    ⟨hc, ⟨pq, ?_, ?_, a₃.symm, by simp, by simp⟩, fun y hy ↦ ?_, hμ⟩,
    v, hv, fun h ↦ ?_⟩
  · exact (hP.z₃.append_right pq).glue trivial (l₃.glue hP.i₃ trivial)
  · exact hP.z₁.glue trivial hP.i₁
  · refine Apart.cons_right.2
      ⟨apart_singleton.2 ⟨?_, fun h ↦ hc.far y hy (.inr (.inr (.inl h.symm)))⟩,
      Apart.cons_right.2 ⟨apart_singleton.2 ⟨?_, fun h ↦ hc.far y hy (.inr (.inr (.inr h.symm)))⟩,
        Apart.append_right.2 ⟨h₃ y hy, h₁ y hy⟩⟩⟩
    · rintro rfl; exact hc.far y hy (.inl rfl)
    · rintro rfl; exact hc.far y hy (.inr (.inl rfl))
  · -- the vertices `p`, `x₁`, `v`, `x₂` would form a hole
    have x₁₂ := (hP.l₁₂.right_part (A := x₁ :: E₁) (B := [q]) (by simp)).2 x₁ (by simp) x₂ (by simp)
    rcases hG.not_square px₁ h.symm hxv.symm px₂.symm
      (by rintro rfl; exact hc.far p hv (.inl rfl)) x₁₂.1 with h' | h'
    · exact hc.far v hv (.inr (.inr (.inl h')))
    · exact x₁₂.2 h'

namespace IsRimmed

private theorem touch (K : G.IsRimmed Y p q A μ B) {y v : V} (hy : y ∈ Y)
    (hv : v ∈ p :: q :: (A ++ μ :: B)) (h : G.Adj y v) : v = μ := by
  by_contra hne
  refine (K.far y hy y (by simp) v ?_).2 h
  simp only [List.mem_cons, List.mem_append] at hv ⊢; tauto

private theorem ring_notin (K : G.IsRimmed Y p q A μ B) {v : V} (hv : v ∈ p :: q :: (A ++ μ :: B)) :
    v ∉ Y := by
  intro h
  by_cases hne : v = μ
  · exact K.notin (hne ▸ h)
  refine (K.far v h v (by simp) v ?_).1 rfl
  simp only [List.mem_cons, List.mem_append] at hv ⊢; tauto

private theorem ringW (K : G.IsRimmed Y p q A μ B) (hz : z ∈ Y) (hzμ : ¬ G.Adj z μ) :
    ∀ v ∈ p :: q :: (A ++ μ :: B), v ∈ G.regionOutside Y (p :: q :: (A ++ μ :: B)) z := fun _ hv ↦
  ⟨.inr (.inr hv), fun h ↦ K.ring_notin hv (h ▸ hz), fun h ↦ hzμ (K.touch hz hv h ▸ h)⟩

private theorem μp (K : G.IsRimmed Y p q A μ B) : G.Adj μ p := by
  have : G.IndList (p :: μ :: (B ++ [q])) := by simpa using K.loop.iB
  exact this.1.symm

/-- Let `z` be a vertex of an inclusion-minimal region and `x` equal or adjacent to `z`. From every
vertex of `regionOutside` off the hole and outside the closed neighbourhood of `{z, x}`, one can go
in `regionOutside` to a neighbour of `p` or `q`, avoiding this closed neighbourhood. -/
private theorem exit (K : G.IsRimmed Y p q A μ B) (hY : G.IsInclMinRegion Y) (hz : z ∈ Y) {x u : V}
    (hzx : z = x ∨ G.Adj z x) (hu : u ∈ G.regionOutside Y (p :: q :: (A ++ μ :: B)) z)
    (hun : ¬ G.NearPair z x u) (hur : u ∉ p :: q :: (A ++ μ :: B)) :
    ∃ w, (G.Adj w p ∨ G.Adj w q) ∧
      G.ReachIn {w | w ∈ G.regionOutside Y (p :: q :: (A ++ μ :: B)) z ∧
      ¬ G.NearPair z x w} u w := by
  have huY : u ∈ Y ∨ G.Adj u p ∨ G.Adj u q := by
    rcases hu.1 with h | h | h
    exacts [.inl h, K.cap.attached h, absurd h hur]
  rcases huY with huY | h
  swap
  · exact ⟨u, h, .refl⟩
  obtain ⟨t, ht, hr⟩ := hY.exists_exit hz hzx hun
  obtain ⟨w, hw, h⟩ := K.cap.walk huY hr ht
  refine ⟨w, hw, h.mono ?_⟩
  rintro v ⟨h1, h2⟩
  exact ⟨⟨h1.imp id .inl, fun h ↦ h2 (.inl h), fun h ↦ h2 (.inr (.inr (.inl h)))⟩, h2⟩

/-- Let `z` be a vertex of an inclusion-minimal region, not adjacent to `μ`, and `x` a vertex of the
region equal or adjacent to `z`. What is left of `regionOutside` after deleting the closed
neighbourhood of `{z, x}` is connected. -/
private theorem connOn (K : G.IsRimmed Y p q A μ B) (hY : G.IsInclMinRegion Y) (hz : z ∈ Y)
    (hzμ : ¬ G.Adj z μ) {x : V} (hx : x ∈ Y) (hzx : z = x ∨ G.Adj z x) :
    G.ConnOn {w | w ∈ G.regionOutside Y (p :: q :: (A ++ μ :: B)) z ∧ ¬ G.NearPair z x w} := by
  set N := {w | w ∈ G.regionOutside Y (p :: q :: (A ++ μ :: B)) z ∧ ¬ G.NearPair z x w} with hN
  have ringN : ∀ v ∈ p :: q :: (A ++ μ :: B), v ≠ μ → v ∈ N := by
    intro v hv hne
    have hW := K.ringW hz hzμ v hv
    refine ⟨hW, ?_⟩
    rintro (h | h | h | h)
    exacts [hW.2.1 h, K.ring_notin hv (h ▸ hx), hW.2.2 h, hne (K.touch hx hv h)]
  have ne : ∀ v ∈ p :: q :: (A ++ B), v ≠ μ := by
    have i : G.IndList (p :: μ :: (B ++ [q])) := by simpa using K.loop.iB
    intro v hv
    simp only [List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | rfl | hv | hv
    · exact K.μp.symm.ne
    · rintro rfl; exact IndList.head_notMem i.tail (by simp)
    · exact (K.loop.AB v hv μ (by simp)).1
    · rintro rfl; exact IndList.head_notMem i.tail (by simp [hv])
  have hp : p ∈ N := ringN p (by simp) (ne p (by simp))
  have hq : q ∈ N := ringN q (by simp) (ne q (by simp))
  have cA : ∀ v ∈ p :: (A ++ [q]), G.ReachIn N v p := by
    intro v hv
    refine (K.loop.iA.connOn v hv p (by simp)).mono fun a ha ↦ ?_
    have ha : a ∈ p :: (A ++ [q]) := ha
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
    refine ringN a ?_ (ne a ?_) <;> simp only [List.mem_cons, List.mem_append] <;> tauto
  have qp : G.ReachIn N q p := cA q (by simp)
  have fin : ∀ u w, G.ReachIn N u w → G.Adj w p ∨ G.Adj w q → G.ReachIn N u p := by
    rintro u w h (h' | h')
    exacts [.tail h ⟨h', hp⟩, (Relation.ReflTransGen.tail h ⟨h', hq⟩).trans qp]
  have key : ∀ u ∈ N, G.ReachIn N u p := by
    intro u hu
    by_cases hur : u ∈ p :: q :: (A ++ μ :: B)
    swap
    · obtain ⟨w, hw, hr⟩ := K.exit hY hz hzx hu.1 hu.2 hur
      exact fin u w hr hw
    simp only [List.mem_cons, List.mem_append] at hur
    rcases hur with rfl | rfl | h | rfl | h
    · exact .refl
    · exact qp
    · exact cA u (by simp [h])
    · exact .single ⟨K.μp, hp⟩
    · have i : G.IndList (B ++ [q]) := by
        have : G.IndList (p :: μ :: (B ++ [q])) := by simpa using K.loop.iB
        exact this.tail.tail
      refine ((i.connOn u (by simp [h]) q (by simp)).mono fun a ha ↦ ?_).trans qp
      have ha : a ∈ B ++ [q] := ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      refine ringN a ?_ (ne a ?_) <;> simp only [List.mem_cons, List.mem_append] <;> tauto
  intro u hu v hv
  exact (key u hu).trans (ReachIn.symm (key v hv) hv)

/-- The hole as seen from a vertex `z` of the region not adjacent to `μ`. -/
private theorem isField (K : G.IsRimmed Y p q A μ B) (hY : G.IsInclMinRegion Y) (hz : z ∈ Y)
    (hzμ : ¬ G.Adj z μ) :
    G.IsHoleField (G.regionOutside Y (p :: q :: (A ++ μ :: B)) z) Y z p q A (μ :: B) where
  loop := K.loop
  hzW w hw := hw.2
  ringW := K.ringW hz hzμ
  near x hx u hu hux hur := by
    obtain ⟨w, hw, hr⟩ := K.exit hY hz (.inr hx) hu (by
      rintro (h | h | h | h)
      exacts [hu.2.1 h, hu.2.2 (h ▸ hx), hu.2.2 h, hux h.symm]) hur
    refine ⟨w, hw, hr.mono ?_⟩
    rintro v ⟨h1, h2⟩
    exact ⟨h1, fun h ↦ h2 (.inr (.inr (.inr h.symm)))⟩
  touch y hy _ v hv h := .inl (K.touch hy hv h ▸ K.μp)

private theorem isRing (K : G.IsRimmed Y p q A μ B) (hz : z ∈ Y) (hzμ : ¬ G.Adj z μ) :
    G.IsHoleRing (G.regionOutside Y (p :: q :: (A ++ μ :: B)) z) Y z p q A μ B where
  hpq := K.loop.hpq
  iA := K.loop.iA
  iB := K.loop.iB
  AB := K.loop.AB
  hA := K.loop.hA
  ringW := K.ringW hz hzμ
  cover w hw := by
    rcases hw.1 with h | h | h
    · exact .inl h
    · rcases K.cap.attached h with h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))]
    · exact .inr (.inr (.inr h))
  nbd v hv := K.cap.attached ⟨z, hz, hv.symm⟩
  far := K.far

/-- Let `z` be a vertex of the region not adjacent to `μ`, and `x` a neighbour of `z` as in
`BlocksArcs`. A neighbour of `z` in the region not adjacent to `x` is adjacent to no vertex of the
hole. -/
private theorem no_touch (hG : G.EvenHoleFree) (K : G.IsRimmed Y p q A μ B) (hz : z ∈ Y)
    (hzμ : ¬ G.Adj z μ) {x w : V} (zx : G.Adj z x) (hw : w ∈ Y) (zw : G.Adj z w) (wx : ¬ G.Adj w x)
    (hB : G.BlocksArcs p q A (μ :: B) x) : ∀ v ∈ p :: q :: (A ++ μ :: B), ¬ G.Adj w v := by
  intro v hv hwv
  obtain rfl := K.touch hw hv hwv
  have hzr : G.Apart [z] (p :: q :: (A ++ v :: B)) :=
    apart_of_subset (W := G.regionOutside Y (p :: q :: (A ++ v :: B)) z)
    (fun _ hu ↦ hu.2) (K.ringW hz hzμ)
  have ne : ∀ x, G.Adj z x → ∀ u ∈ p :: q :: (A ++ v :: B), u ≠ x := by
    rintro x hx u hu rfl; exact (K.ringW hz hzμ u hu).2.2 hx
  have hxw : x ≠ w := by
    rintro rfl
    rcases hB with ⟨h, -⟩ | ⟨h | h, -⟩
    · exact K.cap.far x hw (.inr (.inr (.inl h.symm)))
    · exact K.cap.far x hw (.inr (.inr (.inl h.symm)))
    · exact K.cap.far x hw (.inr (.inr (.inr h.symm)))
  have xw : G.Apart [x] [w] := apart_singleton.2 ⟨hxw, fun h ↦ wx h.symm⟩
  have xv : ¬ G.Adj x v := fun h ↦
    hG.not_adj_two zx zw xw (hzr.mono (fun _ h ↦ h) (by simp)) h.symm hwv.symm
  have m₁ : ∀ u, u ∈ p :: q :: (v :: B ++ A) → u ∈ p :: q :: (A ++ v :: B) := by
    intro u hu; simp only [List.mem_cons, List.mem_append] at hu ⊢; tauto
  have m₂ : ∀ u, u ∈ q :: p :: (B.reverse ++ [v] ++ A.reverse) → u ∈ p :: q :: (A ++ v :: B) := by
    intro u hu
    simp only [List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false] at hu ⊢
    tauto
  have near : G.Adj x p → (∃ u ∈ B ++ [q], G.Adj x u) → False := fun xp h ↦
    K.loop.swap.no_touch_near hG zx zw xw (hzr.mono (fun _ h ↦ h) m₁)
    (fun u hu ↦ ne x zx u (m₁ u hu))
      (fun u hu ↦ ne w zw u (m₁ u hu)) hwv (fun u hu h ↦ K.touch hw (m₁ u hu) h) xp h
  rcases hB with ⟨xp, xq⟩ | ⟨h, hA, u, hu, hxu⟩
  · exact near xp ⟨q, by simp, xq⟩
  have hB' : ∃ u ∈ B, G.Adj x u := by
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [absurd hxu xv, ⟨u, hu, hxu⟩]
  by_cases xp : G.Adj x p
  · obtain ⟨u, hu, h⟩ := hB'
    exact near xp ⟨u, by simp [hu], h⟩
  · have L : G.IsArcPair q p (B.reverse ++ [v]) A.reverse := by simpa using K.loop.swap.symm
    exact L.no_touch_far hG zx zw xw (hzr.mono (fun _ h ↦ h) m₂) (fun u hu ↦ ne x zx u (m₂ u hu))
      (fun u hu ↦ ne w zw u (m₂ u hu)) hwv (fun u hu h ↦ K.touch hw (m₂ u hu) h)
      xp (by simpa using hB')
      (by simpa using hA)

end IsRimmed

/-- If the sum of the powers `(|α| + 1) ^ r s` over `s ∈ S` is at most the sum over `s ∈ T`, then
for every `x ∈ S` outside `T` there is an element `s` of `T` outside `S` with `r x ≤ r s`. -/
private theorem exists_le_of_sum_pow_le {α : Type*} [Fintype α] (r : α → ℕ) {S T : Finset α}
    {x : α} (hx : x ∈ S) (hxT : x ∉ T)
    (h : ∑ s ∈ S, (Fintype.card α + 1) ^ r s ≤ ∑ s ∈ T, (Fintype.card α + 1) ^ r s) :
    ∃ s ∈ T, s ∉ S ∧ r x ≤ r s := by
  classical
  by_contra! hc
  set M := Fintype.card α + 1 with hM
  have h1 : ∑ s ∈ T, M ^ r s = ∑ s ∈ T ∩ S, M ^ r s + ∑ s ∈ T \ S, M ^ r s :=
    (Finset.sum_inter_add_sum_sdiff T S _).symm
  have h2 : ∑ s ∈ T ∩ S, M ^ r s + M ^ r x ≤ ∑ s ∈ S, M ^ r s := by
    rw [← Finset.sum_erase_add S _ hx]
    refine Nat.add_le_add_right (Finset.sum_le_sum_of_subset fun s hs ↦ ?_) _
    rw [Finset.mem_inter] at hs
    exact Finset.mem_erase.2 ⟨by rintro rfl; exact hxT hs.1, hs.2⟩
  have h3 : (∑ s ∈ T \ S, M ^ r s) * M ≤ Fintype.card α * M ^ r x := by
    rw [Finset.sum_mul]
    calc ∑ s ∈ T \ S, M ^ r s * M ≤ ∑ _s ∈ T \ S, M ^ r x := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [Finset.mem_sdiff] at hs
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by omega) (hc s hs.1 hs.2)
      _ = (T \ S).card * M ^ r x := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  have h4 : 0 < M ^ r x := Nat.pow_pos (by omega)
  have h5 : M ^ r x ≤ ∑ s ∈ T \ S, M ^ r s := by omega
  have h6 := Nat.mul_le_mul_right M h5
  have h7 : M ^ r x * M = Fintype.card α * M ^ r x + M ^ r x := by
    rw [Nat.mul_comm, ← Nat.succ_mul]
  omega

/-- The choice of `z`, a vertex of the region not adjacent to `μ`. No vertex of the region has a
closed neighbourhood properly contained in that of `z`. If a neighbour `x` of `z` is as in
`BlocksArcs`, then every vertex of the region adjacent neither to `μ` nor to `x` has a neighbour,
not adjacent to `z`, which is as in `BlocksArcs` and has at least the rank of `x`. -/
private theorem IsRimmed.exists_vertex [Finite V] (K : G.IsRimmed Y p q A μ B)
    (hY : ∃ v ∈ Y, ¬ G.Adj v μ) : ∃ z ∈ Y, ¬ G.Adj z μ ∧
      (∀ x ∈ Y, {v | v = x ∨ G.Adj x v} ⊆ {v | v = z ∨ G.Adj z v} →
        {v | v = z ∨ G.Adj z v} ⊆ {v | v = x ∨ G.Adj x v}) ∧
      ∀ x, G.Adj z x → G.BlocksArcs p q A (μ :: B) x → ∀ w ∈ Y, ¬ G.Adj w μ → ¬ G.Adj w x →
        ∃ s, G.Adj w s ∧ ¬ G.Adj z s ∧ G.BlocksArcs p q A (μ :: B) s ∧
          G.contactRank p q A (μ :: B) x ≤ G.contactRank p q A (μ :: B) s := by
  classical
  have := Fintype.ofFinite V
  set r := G.contactRank p q A (μ :: B) with hr
  set M := Fintype.card V + 1 with hM
  set N : V → Finset V := fun z ↦ Finset.univ.filter fun s ↦ G.Adj z s ∧
    G.BlocksArcs p q A (μ :: B) s
    with hN
  set D : V → Finset V := fun z ↦ Finset.univ.filter fun s ↦ s = z ∨ G.Adj z s with hD
  have memN : ∀ z s, s ∈ N z ↔ G.Adj z s ∧ G.BlocksArcs p q A (μ :: B) s := fun z s ↦ by simp [hN]
  have memD : ∀ z s, s ∈ D z ↔ s = z ∨ G.Adj z s := fun z s ↦ by simp [hD]
  obtain ⟨z, ⟨hz, hzμ⟩, hmin⟩ := Set.exists_min_image {v | v ∈ Y ∧ ¬ G.Adj v μ}
    (fun z ↦ (∑ s ∈ N z, M ^ r s) * M + (D z).card) (Set.toFinite _) hY
  have hle : ∀ z, (D z).card < M := fun z ↦ Nat.lt_succ_of_le (Finset.card_le_univ _)
  refine ⟨z, hz, hzμ, fun x hx h ↦ ?_, fun x zx hB w hw hwμ hwx ↦ ?_⟩
  · have hxμ : ¬ G.Adj x μ := by
      intro h'
      rcases h (.inr h' : μ ∈ {v | v = x ∨ G.Adj x v}) with h' | h'
      exacts [K.notin (h' ▸ hz), hzμ h']
    have hsub : N x ⊆ N z := by
      intro s hs
      rw [memN] at hs ⊢
      refine ⟨(h (.inr hs.1 : s ∈ {v | v = x ∨ G.Adj x v})).resolve_left ?_, hs.2⟩
      rintro rfl
      rcases hs.2 with ⟨h, -⟩ | ⟨h | h, -⟩
      exacts [K.cap.far s hz (.inr (.inr (.inl h.symm))),
        K.cap.far s hz (.inr (.inr (.inl h.symm))),
        K.cap.far s hz (.inr (.inr (.inr h.symm)))]
    have h1 : _ * M + (D z).card ≤ _ * M + (D x).card := hmin x ⟨hx, hxμ⟩
    have h2 : ∑ s ∈ N x, M ^ r s ≤ ∑ s ∈ N z, M ^ r s := Finset.sum_le_sum_of_subset hsub
    have h3 := Nat.mul_le_mul_right M h2
    have h4 : D x = D z := by
      refine Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) (by omega)
      rw [memD] at hs ⊢; exact h hs
    intro v hv
    exact (memD x v).1 (h4 ▸ (memD z v).2 hv)
  · have h1 : _ * M + (D z).card ≤ _ * M + (D w).card := hmin w ⟨hw, hwμ⟩
    have h2 : ∑ s ∈ N z, M ^ r s ≤ ∑ s ∈ N w, M ^ r s := by
      by_contra! hlt
      have h3 := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hlt)
      have h4 := hle w
      rw [Nat.succ_mul] at h3
      omega
    obtain ⟨s, hs, hs', h3⟩ := exists_le_of_sum_pow_le r ((memN z x).2 ⟨zx, hB⟩)
      (fun h ↦ hwx ((memN w x).1 h).1) h2
    rw [memN] at hs hs'
    exact ⟨s, hs.1, fun h ↦ hs' ⟨h, hs.2⟩, hs.2, h3⟩

/- **Regions cut off by a pyramid.** An inclusion-minimal region `Y` cut off by a pyramid has a
vertex `z` such that no vertex of `Y` has a closed neighbourhood properly contained in that of `z`,
and such that, of any three pairwise nonadjacent neighbours of `z` which have neighbours outside the
closed neighbourhood of `z`, one lies in `Y` and has these outside neighbours in a clique. -/
theorem IsInclMinRegion.exists_vertex [Finite V] (hG : G.EvenHoleFree) (hY : G.IsInclMinRegion Y)
    (hpq : G.IsPyramidRegion p q Y) : ∃ z ∈ Y,
      (∀ x ∈ Y, {v | v = x ∨ G.Adj x v} ⊆ {v | v = z ∨ G.Adj z v} →
        {v | v = z ∨ G.Adj z v} ⊆ {v | v = x ∨ G.Adj x v}) ∧
      ∀ x₁ x₂ x₃ : V, G.Adj z x₁ → G.Adj z x₂ → G.Adj z x₃ → G.Apart [x₁] [x₂] →
        G.Apart [x₁] [x₃] → G.Apart [x₂] [x₃] →
        (∀ x ∈ ({x₁, x₂, x₃} : Set V), ∃ w, G.Adj x w ∧ w ≠ z ∧ ¬ G.Adj z w) →
        ∃ x ∈ ({x₁, x₂, x₃} : Set V), x ∈ Y ∧
          G.IsClique {v | G.Adj x v ∧ v ≠ z ∧ ¬ G.Adj z v} := by
  obtain ⟨A, μ, B, K, hv⟩ := hpq.exists_isRimmed hG
  obtain ⟨z, hz, hzμ, hdeg, hpot⟩ := K.exists_vertex hv
  refine ⟨z, hz, hdeg, fun x₁ x₂ x₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hx ↦ ?_⟩
  by_contra! hbad
  set X : Set V := {x₁, x₂, x₃} with hX
  have hadj : ∀ x ∈ X, G.Adj z x := by rintro x (rfl | rfl | rfl) <;> assumption
  have hap : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Apart [x] [y] := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
    exacts [absurd rfl hxy, h₁₂, h₁₃, h₁₂.symm, absurd rfl hxy, h₂₃, h₁₃.symm, h₂₃.symm,
      absurd rfl hxy]
  set W := G.regionOutside Y (p :: q :: (A ++ μ :: B)) z with hW
  have F := K.isField hY hz hzμ
  have R := K.isRing hz hzμ
  have hpW : p ∈ W := F.ringW p (by simp)
  have hqW : q ∈ W := F.ringW q (by simp)
  have bd : ∀ x ∈ X, x ∈ Y ∨ G.Adj x p ∨ G.Adj x q := fun x hx ↦
    K.cap.attached ⟨z, hz, (hadj x hx).symm⟩
  have inW : ∀ x ∈ Y, ∀ v, G.Adj x v → v ≠ z → ¬ G.Adj z v → v ∈ W := fun x hx v h h1 h2 ↦
    ⟨.inr (.inl ⟨x, hx, h.symm⟩), h1, h2⟩
  have hWz : {w | w ∈ W ∧ ¬ G.NearPair z z w} = W := by
    ext w
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rintro (h' | h' | h' | h')
    exacts [h.2.1 h', h.2.1 h', h.2.2 h', h.2.2 h']
  have hWx : ∀ x, G.Adj z x → {w | w ∈ W ∧ ¬ G.NearPair z x w} = {w | w ∈ W ∧ ¬ G.Adj w x} := by
    intro x hx
    ext w
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h, fun h ↦ h' (.inr (.inr (.inr h.symm)))⟩
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      rintro (h1 | h1 | h1 | h1)
      exacts [h.2.1 h1, h.2.2 (h1 ▸ hx), h.2.2 h1, h' h1.symm]
  have cW : G.ConnOn W := by
    have := K.connOn hY hz hzμ hz (.inl rfl)
    rwa [hWz] at this
  refine LeavesJoined.false hG cW F.hzW h₁ h₂ h₃ h₁₂ h₂₃ h₁₃.symm ?_ ?_ ?_
  · intro x hxX
    rcases bd x hxX with h | h | h
    · obtain ⟨w, hw, h1, h2⟩ := hx x hxX
      exact ⟨w, inW x h w hw h1 h2, hw⟩
    · exact ⟨p, hpW, h⟩
    · exact ⟨q, hqW, h⟩
  · -- the neighbours of two leaves are joined apart from the third one
    intro x hxX y hyX y' hyX' hxy hxy' hyy' u u' hu hu' hyu hyu'
    by_cases hxY : x ∈ Y
    · have := K.connOn hY hz hzμ hxY (.inr (hadj x hxX))
      rw [← hW, hWx x (hadj x hxX)] at this
      exact this u hu u' hu'
    refine F.join hG (hadj x hxX) (hadj y hyX) (hadj y' hyX') (hap x hxX y hyX hxy)
      (hap x hxX y' hyX' hxy') (hap y hyX y' hyX' hyy') ((bd x hxX).resolve_left hxY) (bd y hyX)
      (bd y' hyX') (fun w hw zw wx hB ↦ K.no_touch hG hz hzμ (hadj x hxX) hw zw wx hB)
      (fun hB w hw zw wx ↦ ?_) hu hu' hyu hyu'
    have hno := K.no_touch hG hz hzμ (hadj x hxX) hw zw wx hB
    obtain ⟨s, h1, h2, h3, h4⟩ := hpot x (hadj x hxX) hB w hw (hno μ (by simp)) wx
    refine ⟨s, inW w hw s h1 ?_ h2, h1, h3, fun h ↦ hno s h h1, h4⟩
    rintro rfl
    rcases h3 with ⟨h, -⟩ | ⟨h | h, -⟩
    exacts [K.cap.far s hz (.inr (.inr (.inl h.symm))), K.cap.far s hz (.inr (.inr (.inl h.symm))),
      K.cap.far s hz (.inr (.inr (.inr h.symm)))]
  · -- no pyramid reaches the hole
    intro y₁ y₂ y₃ t₁ t₂ t₃ E₁ E₂ E₃ m₁ m₂ m₃ S
    refine S.false_of_ring hG R (X := X) ?_ m₁ m₂ m₃
    intro y₁ y₂ y₃ t₁ t₂ t₃ E₁ E₂ E₃ S _ hy _ C
    rcases bd y₂ hy with hyY | h
    swap
    · exact .inr (h.imp (fun h ↦ h.symm) fun h ↦ h.symm)
    have hyt := S.apart₁₂.2.2 t₁ (by simp) y₂ (by simp)
    obtain ⟨v, hv, hyv, hvt, htv⟩ := hG.exists_far (W := W) ⟨hyt.1.symm, fun h ↦ hyt.2 h.symm⟩
      fun h ↦ hbad y₂ hy hyY (IsClique.subset (s := {v | v ∈ W ∧ G.Adj y₂ v})
        (fun v (hv : G.Adj y₂ v ∧ v ≠ z ∧ ¬ G.Adj z v) ↦ ⟨inW y₂ hyY v hv.1 hv.2.1 hv.2.2, hv.1⟩) h)
    have hvn : ¬ G.NearPair z t₁ v := by
      rintro (h | h | h | h)
      exacts [hv.2.1 h, hvt h, hv.2.2 h, htv h]
    -- a neighbour of `p` or `q` reached from `v`
    obtain ⟨w, hw, hr⟩ : ∃ w, (G.Adj w p ∨ G.Adj w q) ∧
        G.ReachIn {u | u ∈ W ∧ ¬ G.NearPair z t₁ u} v w := by
      rcases K.cap.attached (w := v) ⟨y₂, hyY, hyv.symm⟩ with hvY | h
      swap
      · exact ⟨v, h, .refl⟩
      obtain ⟨t, ht, hr⟩ := hY.exists_escape hG hz S C (fun v hv h1 h2 ↦ ⟨.inl hv, h1, h2⟩) hyv hvn
      obtain ⟨w, hw, hr⟩ := K.cap.walk hvY hr ht
      refine ⟨w, hw, hr.mono ?_⟩
      rintro u ⟨h1, h2⟩
      exact ⟨⟨h1.imp id .inl, fun h ↦ h2 (.inl h), fun h ↦ h2 (.inr (.inr (.inl h)))⟩, h2⟩
    have hsub : ∀ u, G.ReachIn {u | u ∈ W ∧ ¬ G.NearPair z t₁ u} v u → u ∈ W ∧
        ¬ G.NearPair z t₁ u := fun u hu ↦
      ReachIn.mem hu ⟨hv, hvn⟩
    refine .inl ⟨{u | G.ReachIn {u | u ∈ W ∧ ¬ G.NearPair z t₁ u} v u}, connOn_component v,
      fun u hu ↦ (hsub u hu).1, fun u hu ↦ ⟨fun h ↦ (hsub u hu).2 (.inr (.inl h)),
        fun h ↦ (hsub u hu).2 (.inr (.inr (.inr h)))⟩, ⟨y₂, by simp, .inr ⟨v, .refl, hyv⟩⟩, ?_⟩
    rcases hw with h | h
    exacts [⟨p, .inl rfl, .inr ⟨w, hr, h.symm⟩⟩, ⟨q, .inr rfl, .inr ⟨w, hr, h.symm⟩⟩]

end SimpleGraph

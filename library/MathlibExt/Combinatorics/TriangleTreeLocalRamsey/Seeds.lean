/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleTreeLocalRamsey.Rings

/-!
# Growing triangles over a seed edge

The construction records both the current support and the unordered edges. Replaying it
inside a larger graph is possible if the extra support avoids the inserted vertices.
Rerooting at a new edge inserts the third vertex of the last triangle first, then replays
the earlier construction, starting at the old edge of that triangle.
-/

open Finset

namespace MathlibExt.Combinatorics.TriangleTreeLocalRamsey

variable {V : Type} [DecidableEq V]

/-- Starting with `A,E`, grow the vertex and edge sets by adjoining one fresh vertex at a
time and joining it to the two distinct endpoints of an existing edge in the support. -/
public inductive Run (A : Finset V) (E : Finset (Sym2 V)) :
    Finset V → Finset (Sym2 V) → Prop where
  | seed : Run A E A E
  | step {B F} {x y z : V} : Run A E B F → s(x, y) ∈ F → x ∈ B → y ∈ B → x ≠ y → z ∉ B →
      Run A E (insert z B) (insert s(x,z) (insert s(y,z) F))

/-- A construction on support `A` with edge set `E` grown from a single non-loop edge.
The construction with no extra vertices is allowed. -/
@[expose] public def Seeded (A : Finset V) (E : Finset (Sym2 V)) : Prop :=
  ∃ x y : V, x ≠ y ∧ Run {x,y} {s(x, y)} A E

variable {A B C : Finset V} {E F G : Finset (Sym2 V)} {x y z : V}

private theorem Run.trans (p : Run A E B F) (q : Run B F C G) : Run A E C G := by
  induction q with
  | seed => exact p
  | step _ e x y ne hz ih => exact .step ih e x y ne hz

private theorem Run.under (p : Run A E B F) (X : Finset V) (Y : Finset (Sym2 V))
    (hx : B ∩ X ⊆ A) : Run (A ∪ X) (E ∪ Y) (B ∪ X) (F ∪ Y) := by
  induction p with
  | seed => exact .seed
  | @step B F x y z r e xB yB hne hz ih =>
    have le : A ⊆ B := by
      clear ih hx e xB yB hz
      induction r with
      | seed => exact subset_rfl
      | step _ _ _ _ _ _ hp => exact hp.trans (subset_insert _ _)
    rw [insert_union, insert_union, insert_union]
    refine .step (ih ((inter_subset_inter (subset_insert _ _) subset_rfl).trans hx))
      (mem_union_left _ e) (mem_union_left _ xB) (mem_union_left _ yB) hne ?_
    intro h
    have hx' := (mem_union.mp h).resolve_left hz
    exact hz (le (hx (mem_inter.mpr ⟨mem_insert_self _ _, hx'⟩)))

private theorem flip (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hz : z ∉ B) (p : Run {x,y} {s(x, y)} B F) :
    Run {x,z} {s(x,z)} (insert z B) (insert s(x,z) (insert s(y,z) F)) := by
  have first : Run {x,z} {s(x,z)} (insert y {x,z}) (insert s(x, y) (insert s(z,y) {s(x,z)})) :=
    .step .seed (by simp) (by simp) (by simp) xz (by simp [Ne.symm xy, yz])
  have lift := p.under {z} {s(x,z), s(y,z)} (by
    intro t ht
    obtain ⟨ht, he⟩ := mem_inter.mp ht
    exact (hz (mem_singleton.mp he ▸ ht)).elim)
  rw [union_singleton, union_singleton,
    show ({s(x, y)} : Finset (Sym2 V)) ∪ {s(x,z),s(y,z)} =
      insert s(x, y) (insert s(z,y) {s(x,z)}) by
        rw [Sym2.eq_swap (a := z) (b := y)]
        ext; simp [or_comm, or_left_comm],
    show insert z ({x,y} : Finset V) = insert y {x,z} by ext; simp [or_comm, or_left_comm],
    show F ∪ {s(x,z),s(y,z)} = insert s(x,z) (insert s(y,z) F) by
      ext; simp [or_comm, or_left_comm]] at lift
  exact first.trans lift

private theorem seed_swap (p : Run {x,y} {s(x, y)} B F) : Run {y,x} {s(y,x)} B F := by
  rw [pair_comm, Sym2.eq_swap]
  exact p

private theorem rooted (h : Seeded A E) (he : s(x, y) ∈ E) : Run {x,y} {s(x, y)} A E := by
  obtain ⟨u, v, _, p⟩ := h
  induction p generalizing x y with
  | seed =>
    rcases Sym2.eq_iff.mp (mem_singleton.mp he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .seed
    · exact seed_swap .seed
  | @step B F a b z _ e ha hb ne hz ih =>
    have az : a ≠ z := fun h => hz (h ▸ ha)
    have bz : b ≠ z := fun h => hz (h ▸ hb)
    have h₁ := flip ne az bz hz (ih e)
    have h₂ := flip ne.symm bz az hz (seed_swap (ih e))
    rw [insert_comm (s(b,z)) (s(a,z))] at h₂
    simp only [mem_insert, Sym2.eq_iff] at he
    rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hold
    · exact h₁
    · exact seed_swap h₁
    · exact h₂
    · exact seed_swap h₂
    · exact .step (ih hold) e ha hb ne hz

/-- The edges of a seeded construction have distinct endpoints in its support, and every
vertex of the support lies on an edge. -/
public theorem Seeded.facts (h : Seeded A E) :
    (∀ x y, s(x, y) ∈ E → x ∈ A ∧ y ∈ A ∧ x ≠ y) ∧ (∀ x ∈ A, ∃ y, s(x, y) ∈ E) := by
  obtain ⟨a, b, hab, p⟩ := h
  induction p with
  | seed =>
    constructor
    · simp only [mem_singleton, Sym2.eq_iff, mem_insert]
      grind
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨_, mem_singleton_self _⟩
      · exact ⟨a, by rw [mem_singleton.mp hx, Sym2.eq_swap]; simp⟩
  | @step B F x y z _ _ hx hy _ hz ih =>
    constructor
    · intro u v he
      simp only [mem_insert, Sym2.eq_iff] at he
      rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | he
      all_goals simp only [mem_insert]; grind
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨x, by rw [Sym2.eq_swap]; simp⟩
      obtain ⟨v, hv⟩ := ih.2 u hu
      exact ⟨v, mem_insert_of_mem (mem_insert_of_mem hv)⟩

/-- A seeded construction remains seeded after growing a triangle over an edge at a fresh
vertex. -/
public theorem Seeded.add (h : Seeded A E) (he : s(x, y) ∈ E) (hz : z ∉ A) :
    Seeded (insert z A) (insert s(x,z) (insert s(y,z) E)) := by
  obtain ⟨hx, hy, hne⟩ := h.facts.1 x y he
  obtain ⟨a, b, hab, r⟩ := h
  exact ⟨a, b, hab, .step r he hx hy hne hz⟩

private theorem on_edge (ha : Seeded A E) (hb : Seeded B F) (he : s(x, y) ∈ E)
    (hf : s(x, y) ∈ F) (hx : B ∩ A ⊆ {x,y}) : Seeded (B ∪ A) (F ∪ E) := by
  have lift := (rooted hb hf).under A E hx
  obtain ⟨hx, hy, _⟩ := ha.facts.1 x y he
  rw [union_eq_right.mpr (insert_subset hx (singleton_subset_iff.mpr hy)),
    union_eq_right.mpr (singleton_subset_iff.mpr he)] at lift
  obtain ⟨u, v, huv, p⟩ := ha
  exact ⟨u, v, huv, p.trans lift⟩

private theorem on_vertex (ha : Seeded A E) (hb : Seeded B F) (hx : x ∈ A) (hy : x ∈ B)
    (hi : B ∩ A ⊆ {x}) : ∃ G, Seeded (B ∪ A) G ∧ F ∪ E ⊆ G := by
  obtain ⟨y, hf⟩ := hb.facts.2 x hy
  obtain ⟨z, he⟩ := ha.facts.2 x hx
  obtain ⟨_, hyB, ne⟩ := hb.facts.1 _ _ hf
  have hyA : y ∉ A := fun h => ne.symm (mem_singleton.mp (hi (mem_inter.mpr ⟨hyB, h⟩)))
  have hj := on_edge (ha.add he hyA) hb (mem_insert_self _ _) hf (by
    intro u hu
    obtain ⟨hub, hua⟩ := mem_inter.mp hu
    rcases mem_insert.mp hua with rfl | ha
    · simp
    exact mem_insert.mpr (.inl (mem_singleton.mp (hi (mem_inter.mpr ⟨hub, ha⟩)))))
  rw [union_insert, insert_eq_of_mem (mem_union_left _ hyB)] at hj
  exact ⟨_, hj, union_subset_union subset_rfl ((subset_insert _ _).trans (subset_insert _ _))⟩

/-- Two seeded constructions can be joined, allowing extra edges but no extra vertices,
if they share at most one vertex or meet only at the endpoints of a common edge. -/
public theorem Seeded.glue (ha : Seeded A E) (hb : Seeded B F)
    (hi : (B ∩ A).card ≤ 1 ∨ ∃ e ∈ F, e ∈ E ∧ B ∩ A ⊆ e.toFinset) :
    ∃ G, Seeded (B ∪ A) G ∧ F ∪ E ⊆ G := by
  rcases hi with hs | ⟨e, hf, he, h⟩
  · by_cases hn : (B ∩ A).Nonempty
    · obtain ⟨x, hx⟩ := hn
      exact on_vertex ha hb (mem_inter.mp hx).2 (mem_inter.mp hx).1
        (fun _ hy => mem_singleton.mpr (card_le_one_iff.mp hs hy hx))
    obtain ⟨x, hx⟩ : B.Nonempty := by
      obtain ⟨u, v, _, p⟩ := hb
      induction p with
      | seed => simp
      | step => exact insert_nonempty _ _
    obtain ⟨u, v, he⟩ : ∃ u v, s(u,v) ∈ E := by
      obtain ⟨u, v, _, p⟩ := ha
      induction p with
      | seed => exact ⟨_, _, mem_singleton_self _⟩
      | step => exact ⟨_, _, mem_insert_self _ _⟩
    have hxa : x ∉ A := fun h => hn ⟨x, mem_inter.mpr ⟨hx, h⟩⟩
    obtain ⟨G, hg, hsub⟩ := on_vertex (ha.add he hxa) hb (mem_insert_self x A) hx (by
      intro y hy
      obtain ⟨hy, hy'⟩ := mem_inter.mp hy
      exact mem_singleton.mpr ((mem_insert.mp hy').resolve_right fun h =>
        hn ⟨y, mem_inter.mpr ⟨hy, h⟩⟩))
    rw [union_insert, insert_eq_of_mem (mem_union_left _ hx)] at hg
    exact ⟨G, hg,
      (union_subset_union subset_rfl ((subset_insert _ _).trans (subset_insert _ _))).trans hsub⟩
  · induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.toFinset_mk_eq] at h
      exact ⟨_, on_edge ha hb he hf h, subset_rfl⟩

end MathlibExt.Combinatorics.TriangleTreeLocalRamsey

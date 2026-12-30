/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CPGRecognitionDefs
import MathlibExt.Combinatorics.SimpleGraph.Lattice.PieceRedraw

/-!
# A polynomial grid for contact representations

Mark all path endpoints, cut each path at all the marks it visits, and label each
unit step by its piece. All meetings are marked. The ordered port construction
redraws the labels in a small rectangle; the pieces then reassemble into paths
preserving precisely the original meetings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CPGRecognition

open StatMech.Lattice
open SimpleGraph (Walk)

variable {V : Type*} {N : ℕ} {G : SimpleGraph V} {a b : V → Fin N × Fin N}
  {P : ∀ v, (grid N).Walk (a v) (b v)}

private def toLattice (N : ℕ) : grid N →g hypercubicLattice 2 where
  toFun p := ![(p.1.val : ℤ), (p.2.val : ℤ)]
  map_rel' := by
    intro p q h
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at h
    rw [hypercubicLattice_adj, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

private lemma toLattice_injective : Function.Injective (toLattice N) := by
  intro p q he
  have h₀ : (p.1.val : ℤ) = q.1.val := congrFun he 0
  have h₁ : (p.2.val : ℤ) = q.2.val := congrFun he 1
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma ends_ne {x y : Fin N × Fin N} {p : (grid N).Walk x y}
    (h : p.IsPath ∧ 0 < p.length) : x ≠ y := by
  rintro rfl
  exact Walk.not_nil_iff_lt_length.mpr h.2 (Walk.isPath_iff_nil.mp h.1)

/-- Side of a square sufficient for any CPG representation on at most `k` vertices. -/
def gridSide (k : ℕ) : ℕ := 12 * k + 4 + (5 * (12 * k + 4) + 4) * (12 * k)

/-- Every finite CPG representation can be redrawn in a square of side quadratic in
an upper bound on the number of vertices. There is no restriction on the bends of
the original paths. -/
theorem IsCPGRepresentation.small [Fintype V] (rep : IsCPGRepresentation G N a b P)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    ∃ (a' b' : V → Fin (gridSide k) × Fin (gridSide k))
      (P' : ∀ v, (grid (gridSide k)).Walk (a' v) (b' v)),
      IsCPGRepresentation G (gridSide k) a' b' P' := by
  classical
  let f := toLattice N
  have hf : Function.Injective f := toLattice_injective
  let Q := fun v => (P v).map f
  have hp (v : V) : (Q v).IsPath := Walk.IsPath.map hf (rep.1 v).1
  have hn (v : V) : f (a v) ≠ f (b v) := hf.ne (ends_ne (rep.1 v))
  have he (u v : V) (huv : u ≠ v) (e) (heu : e ∈ (Q u).edges) (hev : e ∈ (Q v).edges) :
      False := by
    simp only [Q, Walk.edges_map, List.mem_map] at heu hev
    obtain ⟨i, hi, rfl⟩ := heu
    obtain ⟨j, hj, hij⟩ := hev
    exact (rep.2.1 u v huv).1 i hi (Sym2.map.injective hf hij ▸ hj)
  have meet (u v : V) (huv : u ≠ v) (x) (hu : x ∈ (Q u).support) (hv : x ∈ (Q v).support) :
      G.Adj u v ∧ (x = f (a u) ∨ x = f (b u) ∨ x = f (a v) ∨ x = f (b v)) := by
    simp only [Q, Walk.support_map, List.mem_map] at hu hv
    obtain ⟨y, hy, rfl⟩ := hu
    obtain ⟨z, hz, hzy⟩ := hv
    obtain rfl := hf hzy
    refine ⟨(rep.2.2 u v huv).mpr ⟨_, hy, hz⟩, ?_⟩
    simpa only [hf.eq_iff] using (rep.2.1 u v huv).2 _ hy hz
  let M := Finset.univ.image (fun v => f (a v)) ∪ Finset.univ.image (fun v => f (b v))
  have ha (v : V) : f (a v) ∈ M := Finset.mem_union_left _ (Finset.mem_image_of_mem _
    (Finset.mem_univ v))
  have hb (v : V) : f (b v) ∈ M := Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_univ v))
  have marked (u v : V) (huv : u ≠ v) (x) (hu : x ∈ (Q u).support) (hv : x ∈ (Q v).support) :
      x ∈ M := by
    rcases (meet u v huv x hu hv).2 with rfl | rfl | rfl | rfl
    · exact ha _
    · exact hb _
    · exact ha _
    · exact hb _
  choose A cut using fun v => exists_pieceCut (hp v) (ha v) (hb v) (hn v)
  have disj (u v : V) (huv : u ≠ v) : Disjoint (A u) (A v) := by
    refine Set.disjoint_left.mpr fun s hu hv => ?_
    obtain ⟨e, h₁, _⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
      (Walk.not_nil_of_ne s.ne)).mp s.walk.start_mem_support
    exact he u v huv e ((cut u).subset s hu |>.2 h₁) ((cut v).subset s hv |>.2 h₁)
  let D := ⋃ v, A v
  have hD : PieceCut.Separated D := by
    intro s hs t ht hne
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hs
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp ht
    by_cases huv : u = v
    · subst v; exact (cut u).separated (hp u) _ hu _ hv hne
    obtain ⟨h₁, h₂⟩ := (cut u).subset _ hu
    obtain ⟨h₃, h₄⟩ := (cut v).subset _ hv
    exact ⟨fun e he' he'' => he _ _ huv e (h₂ he') (h₄ he''),
      fun x hx hx' => marked _ _ huv x (h₁ hx) (h₃ hx')⟩
  let U := Finset.univ.image f
  have hM : M ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx <;>
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ (a v))
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ (b v))
  have hs (e : StatMech.Lattice.Dart) (he : PieceCut.color D e ≠ none) : e.tail ∈ U := by
    cases hc : PieceCut.color D e with
    | none => exact (he hc).elim
    | some s =>
      obtain ⟨hm, he'⟩ := hD.label_eq.mp hc
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hm
      have hh := ((cut v).subset _ hv).1 (s.walk.fst_mem_support_of_mem_edges he')
      rw [show (Q v).support = _ from Walk.support_map _ _, List.mem_map] at hh
      obtain ⟨x, _, hx⟩ := hh
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩
  obtain ⟨g, hg⟩ := exists_portGrid U hM (PieceCut.color_rev D) hs hD.unmarked
  have hmk : 6 * M.card ≤ 12 * k := by
    have hcard : M.card ≤ Fintype.card V + Fintype.card V := by
      simpa only [Finset.card_univ] using (Finset.card_union_le
        (Finset.univ.image (fun v => f (a v))) (Finset.univ.image (fun v => f (b v)))).trans
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    omega
  have hw : 6 * M.card + 4 ≤ gridSide k := by unfold gridSide; omega
  have hh : (5 * (6 * M.card + 4) + 4) * (6 * M.card) ≤ gridSide k :=
    (Nat.mul_le_mul (show 5 * (6 * M.card + 4) + 4 ≤ 5 * (12 * k + 4) + 4 by omega) hmk).trans
      (Nat.le_add_left _ _)
  choose a' ha' using fun v => hg.has_point hw hh (ha v)
  choose b' hb' using fun v => hg.has_point hw hh (hb v)
  choose P' hr using fun v => hg.redraw hw hh hD (cut v) (Set.subset_iUnion A v) (hp v)
    (ha' v) (hb' v)
  refine ⟨a', b', P', fun v => ⟨(hr v).path, Walk.not_nil_iff_lt_length.mp
    (Walk.not_nil_of_ne ?_)⟩, ?_, ?_⟩
  · intro h
    have ha₁ := ha' v
    rw [h] at ha₁
    exact hn v (Option.some.inj (ha₁.symm.trans (hb' v)))
  · intro u v huv
    refine ⟨(hr u).no_common_edge (hr v) (disj u v huv), ?_⟩
    intro z hu hv
    obtain ⟨x, h₁, h₂, hx⟩ := (hr u).common (hr v) (disj u v huv) hu hv
    rcases (meet u v huv x h₁ h₂).2 with rfl | rfl | rfl | rfl
    · exact .inl (hg.point_eq hx (ha' u))
    · exact .inr (.inl (hg.point_eq hx (hb' u)))
    · exact .inr (.inr (.inl (hg.point_eq hx (ha' v))))
    · exact .inr (.inr (.inr (hg.point_eq hx (hb' v))))
  · intro u v huv
    constructor
    · intro hadj
      obtain ⟨x, hu, hv⟩ := (rep.2.2 u v huv).mp hadj
      have h₁ : f x ∈ (Q u).support := by
        rw [show (Q u).support = _ from Walk.support_map _ _]; exact List.mem_map_of_mem hu
      have h₂ : f x ∈ (Q v).support := by
        rw [show (Q v).support = _ from Walk.support_map _ _]; exact List.mem_map_of_mem hv
      have hm := marked u v huv _ h₁ h₂
      obtain ⟨z, hz, he⟩ := (hr u).new _ h₁ hm
      obtain ⟨z', hz', he'⟩ := (hr v).new _ h₂ hm
      exact ⟨z, hz, hg.point_eq he' he ▸ hz'⟩
    · rintro ⟨z, hu, hv⟩
      obtain ⟨x, h₁, h₂, _⟩ := (hr u).common (hr v) (disj u v huv) hu hv
      exact (meet u v huv x h₁ h₂).1

end MetaMathlibExt.Complexity.NPComplete.CPGRecognition

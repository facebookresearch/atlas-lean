/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Edges

/-!
# Descent preserving protected edges

As in `Internal.Diameter.exists_walk_to_reflexFree`, a strict downward flip permanently
places the old diagonal above the surface at an interior point. We retain the stronger
invariant that every prescribed edge stays in every triangulation of this walk.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry Internal.Diameter

variable {I : Instance} {R G H : Graph I} {h : Fin I.1 → ℝ} {a b c d : Fin I.1}

/-- The height linearly interpolated along an ordered segment. -/
noncomputable def chord {n : ℕ} (z : Fin n → ℝ) (u v : Fin n) (t : ℝ) :=
  (1-t) * z u + t * z v

/-- The interpolation on each prescribed edge lies below or on any segment crossing it. -/
def Protected (I : Instance) (h : Fin I.1 → ℝ) (R : Graph I) :=
  ∀ a b c d, R.Adj a b → Crosses (pts I) a b c d →
    chord h a b (crossParam (pts I a) (pts I b) (pts I c) (pts I d)) ≤
    chord h c d (crossParam (pts I c) (pts I d) (pts I a) (pts I b))

private theorem strict_drop (ha : 0 < Orient (pts I) a b c)
    (hc : Crosses (pts I) a b c d) (hr : h d < planeHeight (pts I) h a b c (pts I d)) :
    chord h c d (crossParam (pts I c) (pts I d) (pts I a) (pts I b)) <
    chord h a b (crossParam (pts I a) (pts I b) (pts I c) (pts I d)) := by
  obtain ⟨_, _, hs, _, he⟩ := crossParam_spec hc.1 hc.2
  unfold chord
  rw [← planeHeight_on_edge (h := h) ha.ne', he, planeHeight_affine (by ring),
    planeHeight_right ha.ne']
  exact add_lt_add_right (mul_lt_mul_of_pos_left hr hs) _

private noncomputable def above (I : Instance) (h : Fin I.1 → ℝ) (G : Graph I) :
    Finset (Sym2 (Fin I.1)) := by
  classical
  exact Finset.univ.filter fun e => ¬ e.IsDiag ∧ ∃ u v t, e = s(u,v) ∧ 0 < t ∧ t < 1 ∧
    triHeight (pts I) h G ((1-t) • pts I u + t • pts I v) < chord h u v t

private theorem improve (gp : GeneralPosition (pts I)) (hn : 3 ≤ I.1) (hg : IsTriangulation I G)
    (ha : EmptyTri (pts I) G a b c) (hb : EmptyTri (pts I) G b a d)
    (hc : Crosses (pts I) a b c d) (hr : h d < planeHeight (pts I) h a b c (pts I d)) :
    above I h G ⊂ above I h (flipEdge G a b c d) := by
  classical
  let K := flipEdge G a b c d
  have hk : IsTriangulation I K := flip_isTriangulation gp hg ha hb hc
  have hcd : K.Adj c d := ⟨hc.distinct.2.1, .inr rfl⟩
  constructor
  · intro e he
    obtain ⟨hm,hnd,u,v,t,rfl,h₀,h₁,ht⟩ := Finset.mem_filter.mp he
    have hu (x) : pts I x ∈ convexHull ℝ (Set.range (pts I)) :=
      subset_convexHull ℝ _ ⟨x, rfl⟩
    have hx := (convex_convexHull ℝ _) (hu u) (hu v) (sub_nonneg.mpr h₁.le) h₀.le
      (sub_add_cancel 1 t)
    exact Finset.mem_filter.mpr ⟨hm, hnd, u, v, t, rfl, h₀, h₁,
      (triHeight_flip_le gp hn hg ha hb hc hr hx).trans_lt ht⟩
  · intro hsub
    obtain ⟨ht, ht', hs, hs', he⟩ := crossParam_spec hc.1 hc.2
    have he' : s(a,b) ∈ above I h K := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.not_isDiag_of_mem_edgeSet ha.2.1,
        a, b, _, rfl, ht, ht', ?_⟩
      rw [he, triHeight_on_edge gp hn hk hcd hs.le hs'.le]
      exact strict_drop ha.1 hc hr
    obtain ⟨_, _, u, v, t, huv, h₀, h₁, hlt⟩ := Finset.mem_filter.mp (hsub he')
    have hadj : G.Adj u v := (G.mem_edgeSet).mp (huv ▸ (G.mem_edgeSet).mpr ha.2.1)
    rw [triHeight_on_edge gp hn hg hadj h₀.le h₁.le] at hlt
    exact (lt_irrefl _ hlt)

/-- In general position on at least three points, a generic strictly convex lifting gives
an at-most-`n.choose 2` flip walk to a reflex-free triangulation, retaining every edge
of an initially present protected graph throughout the walk. -/
theorem descend (gp : GeneralPosition (pts I)) (hn : 3 ≤ I.1)
    (gen : GenericHeight (pts I) h) (sc : StrictlyConvexHeight (pts I) h)
    (pr : Protected I h R) (hg : IsTriangulation I G) (rg : R ≤ G) :
    ∃ H, IsTriangulation I H ∧ ReflexFree (pts I) h H ∧
      ∃ w : (flipGraph I).Walk G H, w.length ≤ I.1.choose 2 ∧
        ∀ T ∈ w.support, IsTriangulation I T ∧ R ≤ T := by
  classical
  have limit (T : Graph I) : (above I h T).card ≤ I.1.choose 2 := by
    have he := Sym2.card_subtype_not_diag (α := Fin I.1)
    rw [Fintype.card_subtype, Fintype.card_fin] at he
    rw [← he]
    exact Finset.card_le_card fun e he => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩
  suffices ∀ k, I.1.choose 2 ≤ (above I h G).card + k →
      ∃ H, IsTriangulation I H ∧ ReflexFree (pts I) h H ∧
        ∃ w : (flipGraph I).Walk G H, w.length ≤ k ∧
          ∀ T ∈ w.support, IsTriangulation I T ∧ R ≤ T from this _ (Nat.le_add_left _ _)
  intro k
  induction k using Nat.strong_induction_on generalizing G with
  | ind k ih =>
    intro hk
    by_cases hf : ReflexFree (pts I) h G
    · exact ⟨G, hg, hf, .nil, Nat.zero_le _, fun T ht => by
        obtain rfl := List.mem_singleton.mp ht
        exact ⟨hg, rg⟩⟩
    unfold ReflexFree at hf
    push Not at hf
    obtain ⟨a,b,c,d,h₁,h₂,hle⟩ := hf
    have hdc : d ≠ c := by
      rintro rfl
      have := h₂.1
      rw [orient_swap_ab] at this
      exact h₁.1.not_ge (neg_pos.mp this).le
    have hlt := hle.lt_of_ne (gen a b c d h₁.distinct.1 h₁.distinct.2.1 h₁.distinct.2.2
      h₂.distinct.2.1.symm h₂.distinct.2.2.symm hdc).symm
    have hcr := crosses_of_reflex gp sc h₁.1 h₂.1 hlt
    have hstep := Finset.card_lt_card (improve gp hn hg h₁ h₂ hcr hlt)
    have hlim := limit (flipEdge G a b c d)
    have hk' : 0 < k := by omega
    have hnab : ¬ R.Adj a b := fun he => (strict_drop h₁.1 hcr hlt).not_ge (pr _ _ _ _ he hcr)
    have hkeep : R ≤ flipEdge G a b c d := by
      intro u v huv
      refine ⟨huv.ne, .inl ⟨rg huv, ?_⟩⟩
      intro he
      exact hnab ((R.mem_edgeSet).mp (he ▸ (R.mem_edgeSet).mpr huv))
    obtain ⟨T, hT, hrf, w, hw, hs⟩ := ih (k-1) (by omega)
      (flip_isTriangulation gp hg h₁ h₂ hcr) hkeep (by omega)
    refine ⟨T, hT, hrf, .cons (flip_adj_flipGraph gp hg h₁ h₂ hcr) w,
      by rw [SimpleGraph.Walk.length_cons]; omega, fun S hS => ?_⟩
    rcases List.mem_cons.mp hS with rfl | hS
    · exact ⟨hg, rg⟩
    · exact hs _ hS

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

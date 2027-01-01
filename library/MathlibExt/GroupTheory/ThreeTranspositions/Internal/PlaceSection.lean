/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.SectionEmpty
public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.SectionTests
import Mathlib.Algebra.Group.End

/-!
# Placing a section extension at an ordered pair

A common commuting point of the first two labels can be reached by a path of
noncommuting pairs, using the distinguishing witness. Once the first label has
been placed, two chart reflections make the second label commute with the desired
second point. Reversing the resulting three-point path places the second point.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Section

variable {G : Type} [Group G] {D : Set G} {p : Nat → G} {e x y z : G}

private abbrev R (x y : G) := x * y * x⁻¹

private lemma comp (g h x : G) : R (g * h) x = R g (R h x) := by simp [R, mul_assoc]

private lemma shift (g x y : G) : Commute (R g x) (R g y) ↔ Commute x y := by
  change Commute (MulAut.conj g x) (MulAut.conj g y) ↔ _
  simp only [Commute, SemiconjBy, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

private lemma fixed (c : Commute x y) : R x y = y := mul_inv_eq_iff_eq_mul.mpr c.eq

private lemma twice (s : Reduced G D) (hx : x ∈ D) (y : G) : R x (R x y) = y := by
  rw [← comp, ← pow_two, s.sq _ hx]; simp [R]

private lemma braid (s : Reduced G D) (hx : x ∈ D) (hy : y ∈ D) (n : ¬ Commute x y) :
    R x y = R y x := s.cross _ hx _ hy n

/- On a noncommuting line the third reflection interchanges the endpoints. -/
public lemma exchange (s : Reduced G D) (hx : x ∈ D) (hy : y ∈ D) (n : ¬ Commute x y) :
    (x * y * x⁻¹) * y * (x * y * x⁻¹)⁻¹ = x := by
  have m : ¬ Commute y (R x y) := by
    rw [braid s hx hy n]
    have eq := shift y y x
    rw [fixed (Commute.refl _)] at eq
    exact fun c => n (eq.mp c).symm
  change R (R x y) y = x
  have member : R x y ∈ D := s.stable _ _ hy
  rw [← braid s hy member m, braid s hx hy n, twice s hy]

private lemma changeFrame (s : Reduced G D) (h : Realized D p 165 sectionChart.op) (g : G) :
    Realized D (R g ∘ p) 165 sectionChart.op := by
  refine ⟨fun _ => s.stable _ _ (h.1 _), ?_⟩
  intro i hi j hj
  obtain ⟨a, b, c⟩ := h.2 i hi j hj
  refine ⟨a, (shift _ _ _).trans b, ?_⟩
  simp only [Function.comp_apply, ← c, R, mul_inv_rev, inv_inv, mul_assoc]
  simp

private lemma reach (s : Reduced G D) (hx : x ∈ D) (hy : y ∈ D) (n : ¬ Commute x y)
    (he : e ∈ D) : ∃ g, R g x = e := by
  by_cases ex : Commute e x
  · have q : ∃ g, R g y = e := by
      by_cases ey : Commute e y
      · obtain ⟨u, hu, _, a, b⟩ := s.separatingWitness hx hy n he ex.symm ey.symm
        refine ⟨R e u * R u y, ?_⟩
        rw [comp]
        have f : R (R u y) y = u := exchange s hu hy a
        rw [f]
        exact exchange s he hu (fun c => b c.symm)
      exact ⟨R e y, exchange s he hy ey⟩
    obtain ⟨g, m⟩ := q
    have f : R (R y x) x = y := exchange s hy hx (fun c => n c.symm)
    exact ⟨g * R y x, by rw [comp, f, m]⟩
  exact ⟨R e x, exchange s he hx ex⟩

private lemma reversePath (s : Reduced G D) (hx : x ∈ D) (he : e ∈ D) (hy : y ∈ D)
    (a : ¬ Commute e x) (b : ¬ Commute e y) (c : Commute x y) :
    ∃ g, R g e = e ∧ R g y = x := by
  let u := R e y
  have hu : u ∈ D := s.stable _ _ hy
  have n : ¬ Commute x u := by
    have f := shift y x e
    rw [fixed c.symm, ← braid s he hy b] at f
    exact fun m => a (f.mp m).symm
  have m : Commute (R x u) e := by
    have w := (shift e y x).mpr c.symm
    rw [braid s he hx a] at w
    have q := (shift x u (R x e)).mpr w
    rwa [twice s hx] at q
  refine ⟨R x u * e, by rw [comp, fixed (Commute.refl _), fixed m], ?_⟩
  rw [comp]
  exact exchange s hx hu n

private lemma placeSecond (s : Reduced G D) (inf : D.Infinite)
    (h : Realized D p 165 sectionChart.op) (hx : x ∈ D) (n : ¬ Commute (p 0) x) :
    ∃ g, R g (p 0) = p 0 ∧ R g (p 1) = x := by
  obtain ⟨k, hk, low, q⟩ := catalogue s inf h hx
  let a := placement k / 256
  let b := placement k % 256
  have test := checkAll_sound place (k - 165) (by omega)
  dsimp only at test
  rw [Nat.sub_add_cancel low, decide_eq_true_eq] at test
  obtain ⟨ha, hb, c, d, f⟩ := test (by simpa using mt (q 0 (by decide)).mpr n)
  let g := p a * p b
  have fixed₀ : R g (p 0) = p 0 := by
    rw [show g = _ from rfl, comp, fixed ((h.2 _ hb 0 (by decide)).2.1.mpr d),
      fixed ((h.2 _ ha 0 (by decide)).2.1.mpr c)]
  have m : Commute (R g (p 1)) x := by
    obtain ⟨lt, _, v⟩ := h.2 b hb 1 (by decide)
    obtain ⟨lt', _, w⟩ := h.2 a ha _ lt
    have eq : R g (p 1) = p (sectionChart.op a (sectionChart.op b 1)) := by
      unfold g; rw [comp]; unfold R; rw [v, w]
    rw [eq]; exact (q _ lt').mpr f
  have adj : ¬ Commute (p 0) (R g (p 1)) := by
    have v := shift g (p 0) (p 1)
    rw [fixed₀, (h.2 0 (by decide) 1 (by decide)).2.1] at v
    exact mt v.mp (by decide +kernel)
  obtain ⟨u, e₀, e₁⟩ := reversePath s hx (h.1 0) (s.stable _ _ (h.1 1)) n adj m.symm
  exact ⟨u * g, by rw [comp, fixed₀, e₀], by rw [comp, e₁]⟩

/- The section chart can be placed with its first two labels at any ordered adjacent pair. -/
public theorem placed (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 sectionChart.op)
    (he : e ∈ D) (hx : x ∈ D) (n : ¬ Commute e x) :
    ∃ q, Realized D q 165 sectionChart.op ∧ q 0 = e ∧ q 1 = x := by
  have adj : ¬ Commute (p 0) (p 1) := by
    rw [(h.2 0 (by decide) 1 (by decide)).2.1]; decide +kernel
  obtain ⟨g, v⟩ := reach s (h.1 0) (h.1 1) adj he
  obtain ⟨u, a, b⟩ := placeSecond s inf (changeFrame s h g) hx (by
    rw [Function.comp_apply, v]; exact n)
  exact ⟨_, changeFrame s (changeFrame s h g) u, a.trans v, b⟩

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Section

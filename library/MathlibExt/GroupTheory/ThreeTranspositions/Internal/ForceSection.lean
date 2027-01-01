/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.ExcludeDouble
public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.OddPlane
import Mathlib.Data.Fintype.Prod

/-!
# Forcing a section of the base chart

The distinguished extra point differs from the origin of the plane. Separate
them by an ambient point and use a second separator in the opposite direction.
One of these two points or their third marks one member of a commuting fibre
but misses two others. Such a trace forces a section somewhere.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence

open Bounds

variable {G : Type} [Group G] {D : Set G} {p : Nat → G} {P : Nat → Prop}

private def coord (i : Nat) : ZMod 3 × ZMod 3 := (↑(i % 3), ↑(i / 3))

private lemma plane_test : ∀ i j : Fin 9, affineNine i j < 9 ∧
    coord (affineNine i j) = -coord i - coord j ∧
    (coord (affineNine i j) = coord j ↔ affineNine i j = j) ∧
    (coord i = 0 ↔ (1 : Nat).testBit i = true) := by decide +kernel

private lemma baseExists (s : Reduced G D) (plane : SingletonPlane D) :
    ∃ p : Nat → G, Realized D p 36 baseChart.op ∧ p 0 ≠ p 9 := by
  obtain ⟨t, ht, r, mem, act, fix, ne, lone⟩ := plane
  have inj : Function.Injective r := by
    intro i j e
    have q : r 0 = r (i - j) := by
      have eq := congrArg (fun x => r (-i) * x * (r (-i))⁻¹) e
      rwa [act, act, neg_neg, sub_self] at eq
    by_contra d
    exact lone _ (sub_ne_zero.mpr d) (q ▸ fix)
  have a : Realized D (r ∘ coord) 9 affineNine := by
    refine ⟨fun _ => mem _, ?_⟩
    intro i hi j hj
    obtain ⟨lt, eq, c, _⟩ := plane_test ⟨i, hi⟩ ⟨j, hj⟩
    have f : r (coord i) * r (coord j) * (r (coord i))⁻¹ = r (coord (affineNine i j)) :=
      (act _ _).trans (congrArg r eq.symm)
    refine ⟨lt, ?_, f⟩
    change r (coord i) * r (coord j) = r (coord j) * r (coord i) ↔ _
    rw [← mul_inv_eq_iff_eq_mul, f, inj.eq_iff]; exact c
  have m : Profile (r ∘ coord) 9 1 t := by
    intro i hi
    have c : coord i = 0 ↔ (1 : Nat).testBit i = true :=
      (plane_test ⟨i, hi⟩ 0).2.2.2
    rw [← c, Function.comp_apply]
    exact ⟨fun e => by_contra fun h => lone _ h e, fun e => by rw [e]; exact fix⟩
  obtain ⟨q, h, old, new⟩ := baseChartExtension s a ht m
  refine ⟨q, h, ?_⟩
  rw [old 0 (by decide), new]
  exact ne

private abbrev op := baseChart.op

private def defect (P : Nat → Prop) : Prop := ∃ i < 36, ∃ j < 36, ∃ k < 36,
  op i j = j ∧ op i k = k ∧ j ≠ k ∧ P i ∧ ¬ P j ∧ ¬ P k

private def inv (g i : Nat) := if g < 36 then op g i else
  Book.field 0x8c95d039928c45e55a62158f2cd4dc81475f49b886102203047140 i 6

private lemma permutes : checkAll 37 6 (fun g => checkAll 36 6 (fun i =>
    decide (inv g i < 36 ∧ baseMove g (inv g i) = i) && checkAll 36 6 (fun j =>
      decide (op i j = j → op (inv g i) (inv g j) = inv g j)))) = true := by decide +kernel

private lemma transform (h : defect P) (g : Nat) : defect (P ∘ baseMove g) := by
  have aux (u : Nat) (hu : u < 37) : defect (P ∘ baseMove u) := by
    obtain ⟨i, hi, j, hj, k, hk, x, y, d, a, b, c⟩ := h
    have f (v : Nat) (l : v < 36) := checkAll_sound (checkAll_sound permutes u hu) v l
    simp only [Bool.and_eq_true, decide_eq_true_eq] at f
    have keep (v : Nat) (l : v < 36) := of_decide_eq_true (checkAll_sound (f i hi).2 v l)
    refine ⟨_, (f i hi).1.1, _, (f j hj).1.1, _, (f k hk).1.1, keep j hj x, keep k hk y,
      ?_, ?_⟩
    · intro e
      have q := congrArg (baseMove u) e
      rw [(f j hj).1.2, (f k hk).1.2] at q
      exact d q
    simp only [Function.comp_apply, (f i hi).1.2, (f j hj).1.2, (f k hk).1.2]
    exact ⟨a, b, c⟩
  by_cases hg : g < 37
  · exact aux g hg
  have e : baseMove g = baseMove 36 := by
    funext j
    simp [baseMove, show ¬g < 36 by omega]
  rw [e]; exact aux 36 (by decide)

private def possible (m : Nat) :=
  m = 268435456 ∨ m = 268443648 ∨ m = 272646144 ∨ m = 34635832 ∨ m = 511

private def clear (m : Nat) := checkAll 36 6 fun i =>
  if m.testBit i then checkAll 36 6 (fun j =>
    if op i j = j ∧ m.testBit j = false then checkAll 36 6 (fun k =>
      decide (op i k = k → m.testBit k = false → j = k)) else true) else true

private lemma classify (m : Nat) (hm : m ∈ baseMasks) : possible m ∨ clear m = true := by
  have test : baseMasks.all (fun u => decide (u = 268435456 ∨ u = 268443648 ∨
      u = 272646144 ∨ u = 34635832 ∨ u = 511) || clear u) = true := by decide +kernel
  have v := List.all_eq_true.mp test m hm
  rw [Bool.or_eq_true, decide_eq_true_eq] at v
  exact v

private lemma force (s : Reduced G D) (inf : D.Infinite) (p : traces D P) (h : defect P) :
    Occurs D 511 := by
  let F (T : Nat → Prop) := traces D T ∧ defect T
  have a : Family 36 op baseMove F :=
    ⟨fun _ e g => ⟨(invariant s).move _ e.1 g, transform e.2 g⟩,
      fun _ e => (invariant s).third _ e.1⟩
  obtain ⟨T, ⟨⟨q, r, x, hx, u⟩, d⟩, m, hm, eq⟩ := baseCases a ⟨_, p, h⟩
  have v : Occurs D m := ⟨q, r, x, hx, u.profile eq⟩
  rcases classify m hm with e | e
  · rcases e with rfl | rfl | rfl | rfl | rfl
    · exact (notSingle s v).elim
    · exact (pairTrace s r hx (u.profile eq)).elim
    · exact (noDouble s inf (doubleOfLine s v)).elim
    · exact (noDouble s inf v).elim
    exact v
  obtain ⟨i, hi, j, hj, k, hk, a, b, c, m₁, m₂, m₃⟩ := d
  have e₁ := checkAll_sound e i hi
  rw [ite_eq_left ((eq i hi).mp m₁)] at e₁
  have e₂ := checkAll_sound e₁ j hj
  have z : m.testBit j = false := by simpa using mt (eq j hj).mpr m₂
  rw [ite_eq_left (And.intro a z)] at e₂
  apply False.elim
  apply c
  exact of_decide_eq_true (checkAll_sound e₂ k hk) b (by simpa using mt (eq k hk).mpr m₃)

private lemma third_miss {i x y : G} (s : Reduced G D) (hx : x ∈ D)
    (m : Commute i x) (c : ¬ Commute i y) : ¬ Commute i (x * y * x⁻¹) := by
  intro e
  have q := (m.mul_right e).mul_right m.inv_right
  have sq : x * x = 1 := by rw [← pow_two, s.sq _ hx]
  rw [← mul_assoc, ← mul_assoc, sq, one_mul, mul_assoc, ← mul_inv_rev, sq, inv_one, mul_one] at q
  exact c q

private lemma distinguish (s : Reduced G D) (inf : D.Infinite) (r : Realized D p 36 op)
    {i j : Nat} (hi : i < 36) (hj : j < 36) (d : i ≠ j) (ij : op i j = j) (ji : op j i = i)
    (ik : op i 34 = 34) (jk : op j 34 = 34) (ki : op 34 i = i) (kj : op 34 j = j)
    (a : i ≠ 34) (b : j ≠ 34) {x : G} (hx : x ∈ D) (m : Commute (p i) x)
    (neg : ¬ Commute (p j) x) : Occurs D 511 := by
  have get (z : G) (hz : z ∈ D) : traces D (fun l => Commute (p l) z) :=
    ⟨p, r, z, hz, ownTrace _ _ _⟩
  obtain ⟨y, hy, cy, n, ny⟩ := s.separatingWitness (r.1 j) hx neg (r.1 i)
    ((r.2 j hj i hi).2.1.mpr ji) m.symm
  by_cases z : Commute (p 34) x
  case neg => exact force s inf (get x hx) ⟨i, hi, j, hj, 34, by decide, ij, ik, b, m, neg, z⟩
  by_cases w : Commute (p 34) y
  case neg =>
    exact force s inf (get y hy)
      ⟨j, hj, i, hi, 34, by decide, ji, jk, a, cy.symm, fun c => ny c.symm, w⟩
  apply force s inf (get _ (s.stable x y hy))
  refine ⟨34, by decide, i, hi, j, hj, ki, kj, d, (z.mul_right w).mul_right z.inv_right,
    third_miss s hx m (fun c => ny c.symm), ?_⟩
  rw [s.cross _ hx _ hy (fun c => n c.symm)]
  exact third_miss s hy cy.symm neg

/- An odd-plane witness in an infinite reduced space forces the section extension. -/
public theorem sectionExists (s : Reduced G D) (inf : D.Infinite) (plane : SingletonPlane D) :
    ∃ p, Realized D p 165 sectionChart.op := by
  obtain ⟨p, h, ne⟩ := baseExists s plane
  obtain ⟨x, hx, m⟩ := (s.infiniteDifference inf (h.1 0) (h.1 9) ne).nonempty
  have e : Occurs D 511 := by
    by_cases c : Commute (p 0) x
    · exact distinguish s inf h (i := 0) (j := 9) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) hx c
        (fun q => m (iff_of_true c q))
    have y : Commute (p 9) x := by by_contra q; exact m (iff_of_false c q)
    exact distinguish s inf h (i := 9) (j := 0) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) hx y c
  obtain ⟨q, a, t, ht, v⟩ := e
  obtain ⟨u, hu, _⟩ := sectionChartExtension s a ht v
  exact ⟨u, hu⟩

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence

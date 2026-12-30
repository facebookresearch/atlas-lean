/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Order
public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import Mathlib.Topology.Instances.Real.Lemmas
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expanding a contracted fan

The rays of the transferred link all lie in one vertical half-plane. Positivity on its
consecutive pairs gives strict separation of the two end rays. Move the contracted vertex
a short distance along their sum to give both restored triangles positive determinants.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

open Filter Topology

open Cslib.Algorithms.Lean.Geometry

local notation "turn" => planarTurn

/-- Cartesian expansion of `planarTurn`, by `Matrix.det_fin_two`. -/
theorem turn_eq (x y z : ℝ × ℝ) : turn x y z =
    (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1) := by
  simp [planarTurn, Matrix.det_fin_two, mul_comm]

open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry in
/-- Cycling the vertices preserves twice the oriented area, by `orient_cyclic`. -/
theorem turn_rot (x y z : ℝ × ℝ) : turn x y z = turn y z x := by
  rw [turn_eq, turn_eq, mul_comm (y.2 - x.2), mul_comm (z.2 - y.2)]
  exact (orient_cyclic ![x, y, z] 0 1 2).symm

open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry in
/-- Reversing the last two vertices negates twice the oriented area, by `orient_swap_bc`. -/
theorem turn_rev (x y z : ℝ × ℝ) : turn x z y = -turn x y z := by
  rw [turn_eq, turn_eq, mul_comm (z.2 - x.2), mul_comm (y.2 - x.2)]
  exact orient_swap_bc ![x, y, z] 0 1 2

variable {V : Type*} [LinearOrder V] {F : V → V → V → Prop}
  {o p r a b c s v x y z : V} {f g : V → ℝ × ℝ}

/-- The three assigned positions have negative orientation and their heights increase
with the vertex order. -/
structure Frame (o p r : V) (g : V → ℝ × ℝ) : Prop where
  neg : turn (g o) (g p) (g r) < 0
  rises : ∀ ⦃x y⦄, Corner o p r x → Corner o p r y → x < y → (g x).2 < (g y).2

/-- The positions agree with `g` on the outer triangle, rise along increasing edges and
orient every triangle other than the outer face positively. -/
structure Realizes (F : V → V → V → Prop) (o p r : V) (g f : V → ℝ × ℝ) : Prop where
  fixed : ∀ ⦃x⦄, Corner o p r x → f x = g x
  up : ∀ ⦃x y⦄, Edge F x y → x < y → (f x).2 < (f y).2
  pos : ∀ ⦃x y z⦄, F x y z → ¬ Cyc o p r x y z → 0 < turn (f x) (f y) (f z)

private theorem fanTurn {A B C O : ℝ × ℝ}
    (h : (O.2 < A.2 ∧ O.2 < B.2 ∧ O.2 < C.2) ∨ (A.2 < O.2 ∧ B.2 < O.2 ∧ C.2 < O.2))
    (u : 0 ≤ turn O A B) (w : 0 < turn O B C) : 0 < turn O A C := by
  have eq : (B.2 - O.2) * turn O A C =
      (C.2 - O.2) * turn O A B + (A.2 - O.2) * turn O B C := by simp only [turn_eq]; ring
  by_contra hn
  have n := le_of_not_gt hn
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b.le) n).not_gt (eq.symm ▸
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr c.le) u) (mul_pos (sub_pos.mpr a) w))
  · exact (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr b.le) n).not_gt (eq.symm ▸
      add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr c.le) u)
        (mul_neg_of_neg_of_pos (sub_neg.mpr a) w))

private theorem preserved (H : Ordered F o p r) (e : F x y z) (n : ¬ Cyc o p r x y z) :
    ¬ Cyc o p r (drop s v x) (drop s v y) (drop s v z) := by
  intro cyc
  have S := H.toSphere
  have g : F (drop s v x) (drop s v y) (drop s v z) := by
    have h₀ := H.outer
    have h₁ := S.rot h₀
    have h₂ := S.rot h₁
    grind only [Cyc]
  have xy := S.ne e
  have yz := S.ne (S.rot e)
  have zx := S.ne (S.rot (S.rot e))
  have key {i j k : V} (f : F i j k) (f' : F (drop s v i) (drop s v j) (drop s v k))
      (hi : i ≠ v) (hj : j ≠ v) : drop s v k = k := by
    rw [show drop s v i = i by simp [drop, hi], show drop s v j = j by simp [drop, hj]] at f'
    exact S.unique f' f
  have k₁ := key e g
  have k₂ := key (S.rot e) (S.rot g)
  have k₃ := key (S.rot (S.rot e)) (S.rot (S.rot g))
  unfold drop at *
  grind

private theorem fanEnds (H : Ordered F o p r) (T : Tip F o p r s v)
    (C : Collapse F (drop s v) s v a b) (D : Realizes (ImageFaces F (drop s v)) o p r g f) :
    0 < turn (f s) (f b) (f a) ∧
    (if s < v then (f s).2 < (f a).2 ∧ (f s).2 < (f b).2
     else (f a).2 < (f s).2 ∧ (f b).2 < (f s).2) := by
  have S := H.toSphere
  have n := T.inner
  have sv := S.ne C.left
  have va : Edge F v a := ⟨s, S.rot C.left⟩
  have vb := S.rev (show Edge F b v from ⟨s, S.rot (S.rot C.right)⟩)
  have na := S.ne (S.rot (S.rot C.left))
  have nb := (S.ne (S.rot C.right)).symm
  have high (i : V) (e : Edge F v i) (ni : i ≠ s) :
      if s < v then (f s).2 < (f i).2 else (f i).2 < (f s).2 := by
    have nv := S.ne e.choose_spec
    have ne : drop s v v ≠ drop s v i := by simp [drop, nv.symm, ni.symm]
    have E := C.edge e ne
    have lt := T.beyond e ni
    split
    · simpa [drop, nv.symm] using D.up E (T.lt S e (by grind) ne)
    · simpa [drop, nv.symm] using D.up (C.imageSphere.rev E)
        (T.lt S (S.rev e) (by grind) ne.symm)
  have ua := high a va na
  have ub := high b vb nb
  refine ⟨?_, by split at * <;> grind⟩
  let P (i : V) := i ≠ s → i = b ∨ 0 < turn (f s) (f b) (f i)
  have step (i j : V) (e : F v i j) (nj : j ≠ b) (ih : P i) : P j := by
    intro js
    have vi := S.ne e
    have vj := S.ne (S.rot (S.rot e))
    have ij := S.ne (S.rot e)
    have is : i ≠ s := by rintro rfl; exact nj (S.unique e C.right)
    have ui := high i ⟨j, e⟩ is
    have uj := high j (S.rev ⟨i, S.rot (S.rot e)⟩) js
    have out : ¬ Cyc o p r v i j := by grind only [Corner, Cyc]
    have im : ImageFaces F (drop s v) (drop s v v) (drop s v i) (drop s v j) := by
      refine ⟨?_, ?_, ?_, v, i, j, e, rfl, rfl, rfl⟩ <;> simp [drop, vi.symm, vj, ij, is.symm, js]
    have w : 0 < turn (f s) (f i) (f j) := by
      simpa [drop, vi.symm, vj] using D.pos im (preserved H e out)
    right
    rcases ih is with rfl | pos
    · exact w
    · exact fanTurn (by grind) pos.le w
  exact (S.spread (P := P) vb va (fun _ => .inl rfl) step na).resolve_left C.diff

/-- In a finite ordered map, a tip contraction satisfying `Collapse` can be reversed
while preserving realizability with the same prescribed boundary positions. -/
theorem Tip.expand [Finite V] (T : Tip F o p r s v) (H : Ordered F o p r)
    (C : Collapse F (drop s v) s v a b) (D : Realizes (ImageFaces F (drop s v)) o p r g f) :
    ∃ u, Realizes F o p r g u := by
  obtain ⟨fab, h⟩ := fanEnds H T C D
  have S := H.toSphere
  have n := T.inner
  have sv := S.ne C.left
  have av := (S.ne (S.rot C.left)).symm
  have bv := S.ne (S.rot (S.rot C.right))
  let move (t : ℝ) : ℝ × ℝ :=
    ((f s).1 + t * ((f a).1 - (f s).1 + ((f b).1 - (f s).1)),
     (f s).2 + t * ((f a).2 - (f s).2 + ((f b).2 - (f s).2)))
  let u (t : ℝ) (x : V) := if x = v then move t else f x
  have start (x : V) : u 0 x = f (drop s v x) := by simp [u, move, drop, apply_ite f]
  have cont (x : V) : Continuous (fun t => u t x) := by
    unfold u
    by_cases hx : x = v
    · simp only [hx, ite_true, move]; fun_prop
    · simp only [ite_eq_right hx]; fun_prop
  have gt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have up : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x y, Edge F x y → x < y → (u t x).2 < (u t y).2 := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases e : Edge F x y ∧ x < y
    · by_cases ne : drop s v x = drop s v y
      · refine gt.mono fun t ht _ _ => ?_
        rcases (C.ker x y).mp ne with eq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (e.2.ne eq).elim
        · rw [ite_eq_left e.2] at h
          simpa only [u, ite_eq_right sv, ite_true, move, lt_add_iff_pos_right] using
            mul_pos ht (add_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2))
        · rw [ite_eq_right e.2.not_gt] at h
          simp only [u, ite_eq_right sv, ite_true, move]
          linarith only [mul_neg_of_pos_of_neg ht (add_neg (sub_neg.mpr h.1) (sub_neg.mpr h.2))]
      · have h₀ : (u 0 x).2 < (u 0 y).2 := by
          rw [start, start]
          exact D.up (C.edge e.1 ne) (T.lt S e.1 e.2 ne)
        exact (tendsto_nhdsWithin_of_tendsto_nhds
          ((cont x).snd.continuousAt.tendsto)).eventually_lt
            ((cont y).snd.continuousWithinAt.tendsto) h₀ |>.mono fun _ he _ _ => he
    · exact Eventually.of_forall fun _ g hxy => (e ⟨g, hxy⟩).elim
  have flat {x y z : V} (e : F x y z) (he : drop s v x = drop s v y)
      (t : ℝ) (ht : 0 < t) : 0 < turn (u t x) (u t y) (u t z) := by
    have mul := mul_pos ht fab
    suffices turn (u t x) (u t y) (u t z) = t * turn (f s) (f b) (f a) from this.symm ▸ mul
    rcases (C.ker x y).mp he with eq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (S.ne e eq).elim
    · rw [S.unique e C.left]
      simp only [u, ite_eq_right sv, ite_eq_right av, ite_true, move, turn_eq]
      ring
    · rw [S.unique e C.right]
      simp only [u, ite_eq_right sv, ite_eq_right bv, ite_true, move, turn_eq]
      ring
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x y z, F x y z → ¬ Cyc o p r x y z →
      0 < turn (u t x) (u t y) (u t z) := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr fun z => ?_
    by_cases hface : F x y z ∧ ¬ Cyc o p r x y z
    · obtain ⟨e, hn⟩ := hface
      by_cases hxy : drop s v x = drop s v y
      · exact gt.mono fun t ht _ _ => flat e hxy t ht
      by_cases hyz : drop s v y = drop s v z
      · exact gt.mono fun t ht _ _ => by rw [turn_rot]; exact flat (S.rot e) hyz t ht
      by_cases hzx : drop s v z = drop s v x
      · exact gt.mono fun t ht _ _ => by
          rw [turn_rot, turn_rot (u t y)]
          exact flat (S.rot (S.rot e)) hzx t ht
      have h₀ : 0 < turn (u 0 x) (u 0 y) (u 0 z) := by
        rw [start, start, start]
        exact D.pos ⟨hxy, hyz, hzx, x, y, z, e, rfl, rfl, rfl⟩ (preserved H e hn)
      have hc : Continuous (fun t => turn (u t x) (u t y) (u t z)) := by
        simp only [turn_eq]
        fun_prop
      exact (hc.continuousWithinAt.eventually (lt_mem_nhds h₀)).mono fun _ he _ _ => he
    · exact Eventually.of_forall fun _ e hn => (hface ⟨e, hn⟩).elim
  obtain ⟨t, hu, hp⟩ := (up.and pos).exists
  refine ⟨u t, ?_, fun x y => hu x y, fun x y z => hp x y z⟩
  intro x hx
  have ne : x ≠ v := by rintro rfl; contradiction
  simpa [u, ne] using D.fixed hx

end SimpleGraph.UpwardFaces

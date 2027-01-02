/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition.Separation
import MathlibExt.Analysis.RealNumbers.GridInterpolantModulus
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Drawing the two copies

For a finite directed graph with a split, we construct an interval filament
representation of its two-copy graph. The intervals have integer endpoints. If one
filament lies strictly below another at every common integer knot, linear interpolation
keeps that order throughout the overlap.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition

open Set Node

noncomputable section

private structure Trace where
  l : ℤ
  r : ℤ
  height : ℤ → ℕ

private def Trace.val (u : Trace) (k : ℤ) : ℕ :=
  if k = u.l ∨ k = u.r then 0 else u.height k

private def Trace.base (u : Trace) := Icc u.l u.r

private def Trace.curve (u : Trace) := Real.gridInterpolant fun k => (u.val k : ℝ)

private def Meet (u v : Trace) : Prop :=
  ∃ t ∈ Icc (u.l : ℝ) u.r ∩ Icc (v.l : ℝ) v.r, u.curve t = v.curve t

private theorem contact {u v : Trace} {k : ℤ} (hu : k ∈ u.base) (hv : k ∈ v.base)
    (h : u.val k = v.val k) : Meet u v := by
  refine ⟨k, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨Int.cast_le.mpr hu.1, Int.cast_le.mpr hu.2⟩
  · exact ⟨Int.cast_le.mpr hv.1, Int.cast_le.mpr hv.2⟩
  · simp [Trace.curve, Real.gridInterpolant, h]

private theorem miss {u v : Trace} (h : ∀ k ∈ u.base, k ∈ v.base → u.val k < v.val k) :
    ¬Meet u v := by
  rintro ⟨t, ⟨hu, hv⟩, he⟩
  have hk := h ⌊t⌋ ⟨Int.le_floor.mpr hu.1, Int.cast_le.mp ((Int.floor_le t).trans hu.2)⟩
    ⟨Int.le_floor.mpr hv.1, Int.cast_le.mp ((Int.floor_le t).trans hv.2)⟩
  rcases (Int.floor_le t).eq_or_lt with ht | ht
  · have gap : u.curve ⌊t⌋ < v.curve ⌊t⌋ := by simp [Trace.curve, Real.gridInterpolant, hk]
    rw [ht] at gap
    exact gap.ne he
  have hk' := h (⌊t⌋ + 1) ⟨(Int.le_floor.mpr hu.1).trans (by omega),
      Int.add_one_le_iff.mpr (Int.cast_lt.mp (ht.trans_le hu.2))⟩
    ⟨(Int.le_floor.mpr hv.1).trans (by omega),
      Int.add_one_le_iff.mpr (Int.cast_lt.mp (ht.trans_le hv.2))⟩
  apply ne_of_lt _ he
  simp only [Trace.curve, Real.gridInterpolant, AffineMap.lineMap_apply_ring]
  exact add_lt_add (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hk)
    (sub_pos.mpr (Int.fract_lt_one t)))
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hk') (sub_pos.mpr ht))

variable {X : Type} {D : X → X → Prop}

private structure Layout (D : X → X → Prop) where
  center : Bool → Option X → ℤ
  test : Bool → X → ℤ
  R : ℤ
  K : ℤ
  rad : 2 < R
  room : ∀ i y, -K < center i y - R ∧ center i y + R < K
  halves : ∀ y z, center false y + R < center true z - R
  spaced : ∀ i y z, y ≠ z → center i y + R + 2 < center i z ∨ center i z + R + 2 < center i y
  slots : ∀ i x, center i none + 1 < test i x ∧ test i x < center i none + R
  unique : ∀ i, Function.Injective (test i)
  outside : ∀ i x y, D x y →
    center i (some y) < min (center i none) (center i (some x)) - R ∨
    max (center i none) (center i (some x)) + R < center i (some y)

private theorem layout [Finite X] (hs : Split D) : Nonempty (Layout D) := by
  classical
  let _ := Fintype.ofFinite X
  obtain ⟨s, r, hr⟩ := hs
  -- Use a second coordinate only to break ties. The order isomorphism gives
  -- integer ranks without requiring the given ranks to be distinct.
  let idx := Fintype.equivFin X
  let pair (x : X) := toLex (r x, idx x)
  let S := Finset.univ.image pair
  let inS (x : X) : S := ⟨pair x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let e := (S.orderIsoOfFin rfl).symm
  let R : ℤ := Fintype.card X + 4
  have hR : 2 < R := by unfold R; omega
  let z (x : X) : ℤ := (R + 3) * ((e (inS x)).val + 1)
  have gap {a b : ℕ} (h : a < b) :
      (R + 3) * (a + 1 : ℤ) + R + 2 < (R + 3) * (b + 1 : ℤ) := by
    have := mul_le_mul_of_nonneg_left (show (a : ℤ) + 1 + 1 ≤ b + 1 by omega)
      (show (0 : ℤ) ≤ R + 3 by omega)
    rw [mul_add _ _ 1, mul_one] at this
    omega
  have hz (x : X) : R + 2 < z x := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ (e (inS x)).val + 1 by omega)
      (show (0 : ℤ) ≤ R + 3 by omega)
    rw [mul_one] at this
    exact lt_of_lt_of_le (by omega) this
  have sep {x y : X} (h : x ≠ y) : z x + R + 2 < z y ∨ z y + R + 2 < z x := by
    have hn : e (inS x) ≠ e (inS y) := by
      intro he
      have hp : pair x = pair y := congrArg Subtype.val (e.injective he)
      exact h (idx.injective (congrArg (fun t => (ofLex t).2) hp))
    exact (lt_or_gt_of_ne hn).imp (fun h => gap h) (fun h => gap h)
  let p : Option X → ℤ := fun y => y.elim 0 fun x => if s x then z x else -z x
  obtain ⟨w, -, hw⟩ := Finset.exists_max_image (Finset.univ : Finset (Option X))
    (fun y => |p y| + R) Finset.univ_nonempty
  let H := |p w| + R + 1
  have room (y : Option X) : -H < p y - R ∧ p y + R < H := by
    have hy := hw y (Finset.mem_univ _)
    have := abs_le.mp (le_refl |p y|)
    unfold H
    omega
  let B (i : Bool) := if i then H else -H
  refine ⟨⟨fun i y => B i + p y, fun i x => B i + 2 + (idx x).val, R, 2 * H,
    hR, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i y
    have := room y
    cases i <;> simp only [B, Bool.false_eq_true, ↓reduceIte] <;> omega
  · intro y u
    have := room y
    have := room u
    simp only [B, Bool.false_eq_true, ↓reduceIte]
    omega
  · rintro i (_ | x) (_ | y) hn
    · exact (hn rfl).elim
    · have := hz y
      simp only [p, Option.elim]
      split <;> omega
    · have := hz x
      simp only [p, Option.elim]
      split <;> omega
    · have := sep (show x ≠ y from fun h => hn (congrArg some h))
      have := hz x
      have := hz y
      simp only [p, Option.elim]
      split <;> split <;> omega
  · intro i x
    have := (idx x).isLt
    simp only [p, Option.elim, R]
    omega
  · intro i x y h
    dsimp only at h
    apply idx.injective
    exact Fin.ext (by omega)
  · intro i x y hxy
    have h (he : s x = s y) : z x + R + 2 < z y := by
      have hlt : inS x < inS y := Prod.Lex.lt_iff.mpr (Or.inl (hr x y hxy he))
      exact gap (e.strictMono hlt)
    have := hz x
    have := hz y
    simp only [p, Option.elim, add_zero]
    cases hx : s x <;> cases hy : s y <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | (have := h (hx.trans hy.symm); omega) | omega

namespace Layout

variable (A : Layout D)

open scoped Classical in
private abbrev draw : Node X → Trace
  | mark i y => ⟨A.center i y - 1, A.center i y + 1, fun _ => 1⟩
  | path i x => ⟨min (A.center i none) (A.center i (some x)) - A.R,
      max (A.center i none) (A.center i (some x)) + A.R, fun k =>
        if k = A.center i none ∨ k = A.center i (some x) then 1
        else if k = A.test i x then 3 else 2⟩
  | exit i y => ⟨-A.K, A.K, fun k =>
      if k = A.center i y ∨ ∃ z, k = A.center (!i) z then 1
      else if ∃ x, k = A.test i x ∧ ∀ z, y = some z → ¬D x z then 3 else 4⟩

private theorem good (u : Node X) : (A.draw u).l < (A.draw u).r := by
  have := A.rad
  have := A.room false none
  cases u <;> dsimp only <;> omega

private theorem apart (i j : Bool) (h : i ≠ j) (x y : Option X) :
    A.center i x + A.R < A.center j y - A.R ∨ A.center j y + A.R < A.center i x - A.R := by
  cases i <;> cases j
  · contradiction
  · exact Or.inl (A.halves x y)
  · exact Or.inr (A.halves y x)
  · contradiction

private theorem different (i j : Bool) (h : i ≠ j) (x : X) (y : Option X) :
    A.center j y + A.R < min (A.center i none) (A.center i (some x)) - A.R ∨
    max (A.center i none) (A.center i (some x)) + A.R < A.center j y - A.R := by
  cases i <;> cases j
  · contradiction
  · have := A.halves none y
    have := A.halves (some x) y
    omega
  · have := A.halves y none
    have := A.halves y (some x)
    omega
  · contradiction

private theorem marks (i j : Bool) (y z : Option X) (hne : mark i y ≠ mark j z) :
    ¬Meet (A.draw (mark i y)) (A.draw (mark j z)) := by
  apply miss
  intro k h k'
  simp only [Trace.base, mem_Icc] at h k'
  have := A.rad
  by_cases hij : i = j
  · subst j
    have := A.spaced i y z (by rintro rfl; contradiction)
    omega
  · have := A.apart i j hij y z
    omega

private theorem path_mark (i j : Bool) (x : X) (y : Option X) :
    Meet (A.draw (path i x)) (A.draw (mark j y)) ↔ i = j ∧ (y = none ∨ y = some x) := by
  have := A.rad
  constructor
  · intro h
    by_contra! hn
    refine miss (u := A.draw (mark j y)) (v := A.draw (path i x)) ?_
      (by obtain ⟨t, ⟨hp, hm⟩, he⟩ := h; exact ⟨t, ⟨hm, hp⟩, he.symm⟩)
    intro k hm hp
    simp only [Trace.base, mem_Icc] at hm hp
    by_cases hij : i = j
    · subst j
      have h₁ := A.spaced i y none (hn rfl).1
      have h₂ := A.spaced i y (some x) (hn rfl).2
      simp only [Trace.val]
      rw [ite_eq_right (show ¬(k = min (A.center i none) (A.center i (some x)) - A.R ∨
        k = max (A.center i none) (A.center i (some x)) + A.R) by omega),
        ite_eq_right (show ¬(k = A.center i none ∨ k = A.center i (some x)) by omega)]
      split <;> split <;> decide
    · have := A.different i j hij x y
      omega
  · rintro ⟨rfl, hy⟩
    apply contact (k := A.center i y)
    · rcases hy with rfl | rfl <;> simp only [Trace.base, mem_Icc] <;> omega
    · simp only [Trace.base, mem_Icc]; omega
    · rcases hy with rfl | rfl <;> simp [Trace.val] <;> split_ifs <;> omega

private theorem paths (i j : Bool) (x y : X) :
    Meet (A.draw (path i x)) (A.draw (path j y)) ↔ i = j := by
  have := A.rad
  constructor
  · intro h
    by_contra hn
    refine miss (u := A.draw (path i x)) (v := A.draw (path j y)) ?_ h
    intro k hi hj
    simp only [Trace.base, mem_Icc] at hi hj
    cases i <;> cases j
    · contradiction
    · have := A.halves none none
      have := A.halves (some x) none
      have := A.halves none (some y)
      have := A.halves (some x) (some y)
      omega
    · have := A.halves none none
      have := A.halves (some y) none
      have := A.halves none (some x)
      have := A.halves (some y) (some x)
      omega
    · contradiction
  · rintro rfl
    apply contact (k := A.center i none)
    · simp only [Trace.base, mem_Icc]; omega
    · simp only [Trace.base, mem_Icc]; omega
    · simp [Trace.val]
      split_ifs <;> omega

private theorem meet_symm {u v : Trace} : Meet u v ↔ Meet v u := by
  constructor <;> rintro ⟨t, ⟨hx, hy⟩, he⟩ <;> exact ⟨t, ⟨hy, hx⟩, he.symm⟩

private theorem exit_mark (i j : Bool) (y z : Option X) :
    Meet (A.draw (exit i y)) (A.draw (mark j z)) ↔ i ≠ j ∨ y = z := by
  have := A.room j z
  have := A.rad
  constructor
  · intro h
    by_contra! hn
    obtain ⟨rfl, hn⟩ := hn
    refine miss (u := A.draw (mark i z)) (v := A.draw (exit i y)) ?_ (meet_symm.mp h)
    intro k hm _
    simp only [Trace.base, mem_Icc] at hm
    have h₁ := A.spaced i y z hn
    have hd : ¬(k = A.center i y ∨ ∃ u, k = A.center (!i) u) := by
      rintro (he | ⟨u, he⟩)
      · omega
      · have := A.apart i (!i) (by simp) z u
        omega
    simp only [Trace.val, ite_eq_right hd,
      ite_eq_right (show ¬(k = -A.K ∨ k = A.K) by omega)]
    split <;> split <;> decide
  · intro h
    have hd : A.center j z = A.center i y ∨ ∃ u, A.center j z = A.center (!i) u := by
      rcases h with hn | rfl
      · exact Or.inr ⟨z, by cases i <;> cases j <;> simp_all⟩
      · by_cases e : i = j
        · exact Or.inl (by rw [e])
        · exact Or.inr ⟨y, by cases i <;> cases j <;> simp_all⟩
    apply contact (k := A.center j z)
    · simp only [Trace.base, mem_Icc]; omega
    · simp only [Trace.base, mem_Icc]; omega
    · simp only [Trace.val, ite_eq_left hd]
      split_ifs <;> omega

private theorem exit_path (i j : Bool) (y : Option X) (x : X) :
    Meet (A.draw (exit i y)) (A.draw (path j x)) ↔ i ≠ j ∨ ∀ z, y = some z → ¬D x z := by
  have := A.rad
  have := A.room j none
  have := A.room j (some x)
  constructor
  · intro h
    by_contra! hn
    obtain ⟨rfl, z, rfl, hd⟩ := hn
    refine miss (u := A.draw (path i x)) (v := A.draw (exit i (some z))) ?_ (meet_symm.mp h)
    intro k hp _
    simp only [Trace.base, mem_Icc] at hp
    have hn : ¬(k = A.center i (some z) ∨ ∃ u, k = A.center (!i) u) := by
      rintro (he | ⟨u, he⟩)
      · have := A.outside i x z hd
        omega
      · have := A.different i (!i) (by simp) x u
        omega
    have spike (w : X) (he : k = A.test i w) (hw : ∀ t, some z = some t → ¬D w t) :
        k ≠ A.test i x := by
      intro hx
      have := A.unique i (he.symm.trans hx)
      subst w
      exact hw z rfl hd
    simp only [Trace.val, ite_eq_right hn,
      ite_eq_right (show ¬(k = -A.K ∨ k = A.K) by omega)]
    split_ifs <;> first | decide | grind
  · intro h
    by_cases hne : i ≠ j
    · have hij : j = !i := by cases i <;> cases j <;> simp_all
      have hd : A.center j none = A.center i y ∨ ∃ z, A.center j none = A.center (!i) z :=
        Or.inr ⟨none, by rw [hij]⟩
      apply contact (k := A.center j none)
      · simp only [Trace.base, mem_Icc]; omega
      · simp only [Trace.base, mem_Icc]; omega
      · simp only [Trace.val, ite_eq_left hd, true_or, ↓reduceIte]
        split_ifs <;> omega
    · have hok := h.resolve_left hne
      have hij := not_not.mp hne
      subst j
      have ht := A.slots i x
      have ht' (u : Option X) : A.test i x ≠ A.center i u := by
        by_cases hu : u = none
        · subst u; omega
        · have := A.spaced i u none hu
          omega
      have hn : ¬(A.test i x = A.center i y ∨ ∃ u, A.test i x = A.center (!i) u) := by
        rintro (he | ⟨u, he⟩)
        · exact ht' _ he
        · have := A.apart i (!i) (by simp) none u
          omega
      have ha : ∃ w, A.test i x = A.test i w ∧ ∀ z, y = some z → ¬D w z := ⟨x, rfl, hok⟩
      apply contact (k := A.test i x)
      · simp only [Trace.base, mem_Icc]; omega
      · simp only [Trace.base, mem_Icc]; omega
      · simp only [Trace.val, ite_eq_right hn, ite_eq_left ha, ht', or_self, ↓reduceIte]
        split_ifs <;> omega

private theorem meet_iff (u v : Node X) (h : u ≠ v) :
    Meet (A.draw u) (A.draw v) ↔ Link D u v := by
  cases u <;> cases v
  · exact iff_of_false (A.marks _ _ _ _ h) id
  · exact meet_symm.trans (A.path_mark ..)
  · exact meet_symm.trans (A.exit_mark ..)
  · exact A.path_mark ..
  · exact A.paths ..
  · exact meet_symm.trans (A.exit_path ..)
  · exact A.exit_mark ..
  · exact A.exit_path ..
  · have := A.room false none
    have := A.rad
    exact iff_true_intro (contact (k := -A.K)
      (by simp only [Trace.base, mem_Icc]; omega)
      (by simp only [Trace.base, mem_Icc]; omega) (by simp [Trace.val]))

end Layout

/-- If `X` is finite and `D` admits a split, there exist endpoints `a, b` and functions
`f` giving an interval filament representation of `net D`. -/
public theorem net_of_split [Finite X] (hs : Split D) :
    ∃ a b f, IsIntervalFilamentRepresentation (net D) a b f := by
  obtain ⟨A⟩ := layout hs
  refine ⟨fun u => (A.draw u).l, fun u => (A.draw u).r, fun u => (A.draw u).curve, ?_, ?_⟩
  · intro u
    refine ⟨Int.cast_lt.mpr (A.good u), (Real.continuous_gridInterpolant _).continuousOn,
      fun t _ => ?_, ?_, ?_⟩
    · simp only [Trace.curve, Real.gridInterpolant, AffineMap.lineMap_apply_ring]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Int.fract_lt_one t).le) (Nat.cast_nonneg _))
        (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _))
    · simp [Trace.curve, Real.gridInterpolant, Trace.val]
    · simp [Trace.curve, Real.gridInterpolant, Trace.val]
  · intro u v h
    exact (and_iff_right h).trans (A.meet_iff u v h).symm

end

end MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition

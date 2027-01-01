/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeClassesNoReal.Chain
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.Ring

/-!
# The affine seed for three conjugacy classes

Over a countable subfield of the reals closed under exponential and logarithm, consider the
affine transformations `x ↦ b + exp(u) * x`. Dilations form a malnormal subgroup isomorphic
to the translations. Identifying the two subgroups in an HNN extension puts every old
element into the class of the identity, translation by one, or translation by minus one.
-/

namespace MathlibExt.GroupTheory.ThreeClassesNoReal

open HNNExtension

noncomputable section

-- The range of evaluation is countable and closed under all the required operations.
private inductive Term where
  | zero | one
  | neg (x : Term) | inv (x : Term) | exp (x : Term) | log (x : Term)
  | add (x y : Term) | mul (x y : Term)
  deriving Countable

private def eval : Term → ℝ
  | .zero => 0
  | .one => 1
  | .neg x => -eval x
  | .inv x => (eval x)⁻¹
  | .exp x => Real.exp (eval x)
  | .log x => Real.log (eval x)
  | .add x y => eval x + eval y
  | .mul x y => eval x * eval y

private def K : Subfield ℝ where
  carrier := Set.range eval
  zero_mem' := ⟨.zero, rfl⟩
  one_mem' := ⟨.one, rfl⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨.neg x, rfl⟩
  inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨.inv x, rfl⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨.add x y, rfl⟩
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨.mul x y, rfl⟩

private instance countableK : Countable K := (Set.countable_range eval).to_subtype

private def scale (u : K) : K := ⟨Real.exp u, by
  obtain ⟨x, hx⟩ := u.property
  exact ⟨.exp x, by change Real.exp (eval x) = _; rw [hx]⟩⟩

private lemma scale_pos (u : K) : 0 < scale u := Real.exp_pos _

private lemma scale_add (u v : K) : scale (u + v) = scale u * scale v :=
  Subtype.ext (Real.exp_add _ _)

private lemma scale_one (u : K) : scale u = 1 ↔ u = 0 := by
  rw [Subtype.ext_iff, Subtype.ext_iff (a1 := u)]
  exact Real.exp_eq_one_iff _

private lemma scale_zero : scale 0 = 1 := (scale_one _).mpr rfl

private lemma exists_scale (b : K) (hb : 0 < b) : ∃ u, scale u = b := by
  have h : Real.log b ∈ K := by
    obtain ⟨x, hx⟩ := b.property
    exact ⟨.log x, by change Real.log (eval x) = _; rw [hx]⟩
  exact ⟨⟨_, h⟩, Subtype.ext (Real.exp_log hb)⟩

@[ext] private structure Aff where
  b : K
  u : K

private instance countableAff : Countable Aff :=
  (show Function.Injective (fun x : Aff ↦ (x.b, x.u)) from
    fun _ _ h ↦ Aff.ext (congrArg Prod.fst h) (congrArg Prod.snd h)).countable

private instance groupAff : Group Aff where
  one := ⟨0, 0⟩
  mul x y := ⟨x.b + scale x.u * y.b, x.u + y.u⟩
  inv x := ⟨-(scale (-x.u) * x.b), -x.u⟩
  mul_assoc x y z := by
    refine Aff.ext ?_ (add_assoc ..)
    change x.b + scale x.u * y.b + scale (x.u + y.u) * z.b =
      x.b + scale x.u * (y.b + scale y.u * z.b)
    rw [scale_add, mul_add, mul_assoc, add_assoc]
  one_mul x := Aff.ext (by change 0 + scale 0 * x.b = _; simp [scale_zero]) (zero_add _)
  mul_one x := Aff.ext (by change x.b + scale x.u * 0 = _; simp) (add_zero _)
  inv_mul_cancel x := Aff.ext (neg_add_cancel _) (neg_add_cancel _)

private def trans (b : K) : Aff := ⟨b, 0⟩
private def dil (u : K) : Aff := ⟨0, u⟩

private lemma trans_mul (b c : K) : trans b * trans c = trans (b + c) := by
  refine Aff.ext ?_ (zero_add _)
  change b + scale 0 * c = _
  rw [scale_zero, one_mul]; rfl

private lemma trans_inv (b : K) : (trans b)⁻¹ = trans (-b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [trans_mul, add_neg_cancel]; rfl

private lemma trans_pow (n : ℕ) : trans 1 ^ n = trans n := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero]; rfl
  | succ n ih => rw [pow_succ, ih, trans_mul, Nat.cast_succ]

private def shifts : Multiplicative K →* Aff where
  toFun x := trans x.toAdd
  map_one' := rfl
  map_mul' _ _ := (trans_mul _ _).symm

private def dilations : Multiplicative K →* Aff where
  toFun x := dil x.toAdd
  map_one' := rfl
  map_mul' x y := by
    refine Aff.ext ?_ rfl
    change 0 = 0 + scale x.toAdd * 0
    simp

private def slope : Aff →* Multiplicative K where
  toFun x := Multiplicative.ofAdd x.u
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma torsion (x : Aff) (h : IsOfFinOrder x) : x = 1 := by
  have hu : x.u = 0 := (slope.isOfFinOrder h).eq_one'
  have he : x = shifts (Multiplicative.ofAdd x.b) := Aff.ext rfl hu
  have hi : Function.Injective shifts := fun _ _ e ↦ congrArg Aff.b e
  have hf := hi.isOfFinOrder_iff.mp (he ▸ h : IsOfFinOrder (shifts (Multiplicative.ofAdd x.b)))
  exact he.trans (by rw [hf.eq_one', map_one])

-- Conjugating a translation scales its displacement by a positive number.
private lemma conj_shift (g : Aff) (b : K) : g * trans b * g⁻¹ = trans (scale g.u * b) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Aff.ext ?_ (by change g.u + 0 = 0 + g.u; simp)
  change g.b + scale g.u * b = scale g.u * b + scale 0 * g.b
  rw [scale_zero, one_mul, add_comm]

private lemma distinct : ¬ IsConj (trans 1) (trans 1)⁻¹ := by
  intro h
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  rw [conj_shift, mul_one, trans_inv] at hg
  have he : scale g.u = -1 := congrArg Aff.b hg
  exact (scale_pos _).not_ge (he.le.trans (neg_nonpos.mpr zero_le_one))

private lemma positive (b : K) (h : 0 < b) : IsConj (trans b) (trans 1) := by
  obtain ⟨u, rfl⟩ := exists_scale b h
  exact (isConj_iff.mpr ⟨dil u, by rw [conj_shift, mul_one]; rfl⟩).symm

private lemma shift_covered (b : K) : Covered (trans 1) (trans b) := by
  rcases lt_trichotomy b 0 with h | rfl | h
  · have he := inverse_conj (positive (-b) (neg_pos.mpr h))
    rw [trans_inv (-b), neg_neg] at he
    exact .inr (.inr he)
  · exact .inl rfl
  · exact .inr (.inl (positive _ h))

-- Compare the two coordinates of g * dil u = x * g.
private lemma malnormal : Malnormal dilations.range := by
  rintro _ ⟨u, rfl⟩ hn g ⟨v, he⟩
  have hu : u.toAdd ≠ 0 := fun e ↦ hn (by change dil u.toAdd = _; rw [e]; rfl)
  have he' : g * dil u.toAdd = dil v.toAdd * g := mul_inv_eq_iff_eq_mul.mp he.symm
  have hv : g.u + u.toAdd = v.toAdd + g.u := congrArg Aff.u he'
  rw [add_comm] at hv
  have hb : g.b + scale g.u * 0 = 0 + scale v.toAdd * g.b := congrArg Aff.b he'
  rw [mul_zero, add_zero, zero_add, ← add_right_cancel hv] at hb
  have hgb : g.b = 0 := by
    by_contra h
    exact hu ((scale_one _).mp (mul_right_cancel₀ h (hb.symm.trans (one_mul _).symm)))
  exact ⟨Multiplicative.ofAdd g.u, Aff.ext hgb.symm rfl⟩

private lemma separated : Separated dilations.range shifts.range := by
  rintro _ ⟨u, rfl⟩ hn g ⟨v, he⟩
  have he' : g * dil u.toAdd = trans v.toAdd * g := mul_inv_eq_iff_eq_mul.mp he.symm
  have hu : g.u + u.toAdd = 0 + g.u := congrArg Aff.u he'
  rw [add_comm] at hu
  apply hn
  change dil u.toAdd = _
  rw [add_right_cancel hu]; rfl

private lemma reduce (x : Aff) (hu : x.u ≠ 0) : IsConj x (dil x.u) := by
  let b := x.b / (1 - scale x.u)
  have he : b * (1 - scale x.u) = x.b := div_mul_cancel₀ _ (sub_ne_zero.mpr
    (Ne.symm (fun h ↦ hu ((scale_one _).mp h))))
  symm
  refine isConj_iff.mpr ⟨trans b, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  refine Aff.ext ?_ (by change 0 + x.u = x.u + 0; simp)
  change b + scale 0 * 0 = x.b + scale x.u * b
  rw [mul_zero, add_zero, ← he]
  ring

private def identify : dilations.range ≃* shifts.range :=
  (MonoidHom.ofInjective (f := dilations) (fun _ _ h ↦ congrArg Aff.u h)).symm.trans
    (MonoidHom.ofInjective (f := shifts) (fun _ _ h ↦ congrArg Aff.b h))

private lemma old (x : Aff) : ∃ y : Aff,
    IsConj (of x : HNNExtension Aff _ _ identify) (of y) ∧ Covered (trans 1) y := by
  by_cases h : x.u = 0
  · have he : x = trans x.b := Aff.ext rfl h
    exact ⟨x, IsConj.refl _, he.symm ▸ shift_covered x.b⟩
  let z : dilations.range := ⟨dil x.u, Multiplicative.ofAdd x.u, rfl⟩
  obtain ⟨v, hv⟩ := (identify z).property
  refine ⟨trans v.toAdd, (of.map_isConj (reduce x h)).trans ?_, shift_covered _⟩
  change IsConj (of (z : Aff) : HNNExtension Aff _ _ identify) (of (shifts v))
  rw [hv]
  exact isConj_iff.mpr ⟨t, (equiv_eq_conj (φ := identify) z).symm⟩

/-- The chain starting from the affine group yields a torsion-free group in which every
element is conjugate to `1`, `a`, or `a⁻¹`, and `a` is not conjugate to `a⁻¹`. -/
public theorem exists_inverse_classes :
    ∃ (G : Type) (_ : Group G) (a : G), (∀ x : G, IsOfFinOrder x → x = 1) ∧
      ¬ IsConj a a⁻¹ ∧ ∀ x, Covered a x := by
  refine complete identify malnormal separated torsion
    (show trans 1 ∈ shifts.range from ⟨Multiplicative.ofAdd 1, rfl⟩) distinct ?_ old
  intro n
  rw [trans_pow]
  exact positive _ (Nat.cast_pos.mpr (Nat.succ_pos _))

end
end MathlibExt.GroupTheory.ThreeClassesNoReal

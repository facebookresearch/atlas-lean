/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-!
# Nonsingular points of a nodal cubic at an odd prime

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 24, §24.7.
-/

namespace WeierstrassCurve.Affine
private abbrev nodal {p : ℕ} (a : ZMod p) : Affine (ZMod p) := ⟨0,a,0,0,0⟩

private lemma nodal_ns {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a x y : ZMod p) :
    (nodal a).Nonsingular x y ↔ y^2=x^3+a*x^2 ∧ x≠0 := by
  rw [nonsingular_iff',equation_iff]
  simp only [zero_mul,add_zero,zero_sub,neg_ne_zero]
  have ht : (2 : ZMod p) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero p 2 hp
  constructor
  · rintro ⟨eqn,cond⟩; refine ⟨eqn,?_⟩; rintro rfl; simp at eqn; simp [eqn] at cond
  · rintro ⟨eqn,hx⟩; refine ⟨eqn,?_⟩; by_cases hy : y=0
    · subst y; left
      have he : x^2*(x+a)=0 := by linear_combination -eqn
      have hh := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx)
      have ha : a = -x := by linear_combination hh
      rw [ha]; convert pow_ne_zero 2 hx using 1; ring
    · exact Or.inr (mul_ne_zero ht hy)

private noncomputable def slopeEquiv {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ZMod p) :
    {xy : ZMod p × ZMod p // (nodal a).Nonsingular xy.1 xy.2} ≃ {t : ZMod p // t^2 ≠ a} where
  toFun := fun ⟨⟨x,y⟩,h⟩ => by
    obtain ⟨he,hx⟩ := (nodal_ns hp ..).mp h
    refine ⟨y/x,?_⟩
    have eqn : (y/x)^2 = x+a := by field_simp; linear_combination he
    rw [eqn]; exact fun e => hx (add_right_cancel (show x+a=0+a by simpa using e))
  invFun := fun ⟨t,ht⟩ => ⟨(t^2-a,t*(t^2-a)),(nodal_ns hp ..).mpr
    ⟨by ring,sub_ne_zero.mpr ht⟩⟩
  left_inv := by
    rintro ⟨⟨x,y⟩,h⟩; obtain ⟨he,hx⟩ := (nodal_ns hp ..).mp h
    apply Subtype.ext; apply Prod.ext
    · change (y/x)^2-a=x; field_simp; linear_combination he
    · change y/x*((y/x)^2-a)=y
      have H : (y/x)^2-a=x := by field_simp; linear_combination he
      rw [H]; field_simp
  right_inv := by
    rintro ⟨t,ht⟩; apply Subtype.ext; change t*(t^2-a)/(t^2-a)=t
    exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr ht)

/-- **Number of nonsingular rational points of a nodal cubic at an odd prime.**
Let $p$ be odd and prime and let $a\ne0$ in $\mathbb F_p$. On $y^2=x^3+ax^2$, the group of
nonsingular rational points, including infinity, has cardinality $p-\chi(a)$, where $\chi$
is the quadratic character of $\mathbb F_p$. Thus the split and nonsplit counts are $p-1$
and $p+1$, respectively.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 24](https://math.mit.edu/classes/18.783/2025/LectureNotes24.pdf), Fall 2025, §24.7, Case 2, pp. 11–12, uses the slope parameter $t=y/x$ and gives the nonsingular point count for the split and nonsplit cases. -/
public theorem nodal_cubic_nonsingular_point_count {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (a : ZMod p) (ha : a ≠ 0) :
    let W : Affine (ZMod p) := ⟨0,a,0,0,0⟩
    (Nat.card W.Point : ℤ) = p - quadraticChar (ZMod p) a ∧
      (Nat.card W.Point : ℤ) = if IsSquare a then (p : ℤ)-1 else (p : ℤ)+1 := by
  intro W
  classical
  have hcard := Nat.card_congr (W.nonsingularPointEquiv.trans (slopeEquiv hp a).optionCongr)
  have sqc := quadraticChar_card_sqrts ((ZMod.ringChar_zmod_n p).substr hp) a
  have comp := Fintype.card_subtype_compl (fun t : ZMod p => t^2=a)
  rw [Nat.card_eq_fintype_card (α := Option _),Fintype.card_option] at hcard
  rw [Set.toFinset_card] at sqc
  have he : (Nat.card W.Point : ℤ) = p-quadraticChar (ZMod p) a := by
    simp only [ZMod.card] at comp
    have H : Fintype.card {t : ZMod p // t^2=a} ≤ p := by
      simpa using Fintype.card_subtype_le (fun t : ZMod p => t^2=a)
    change (Fintype.card {t : ZMod p // t^2=a} : ℤ) = _ at sqc
    change Fintype.card {t : ZMod p // t^2≠a} = p-Fintype.card {t : ZMod p // t^2=a} at comp
    omega
  refine ⟨he,?_⟩; rw [he]; split_ifs with h
  · rw [quadraticChar_one_iff_isSquare ha |>.mpr h]
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr h]; ring

end WeierstrassCurve.Affine

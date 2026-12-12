/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-!
# Pointed isomorphisms between quadratic twists of short models

## References

* J. S. Milne, *Elliptic Curves*, second edition, II, Theorem 2.1 and Remark 2.2.
-/
namespace WeierstrassCurve
variable {K : Type*} [Field K]
private abbrev twistModel (a b z : K) : WeierstrassCurve K :=
  ⟨0, 0, 0, a * z ^ 2, b * z ^ 3⟩

private lemma deltaTwist (a b z : K) :
    (twistModel a b z).Δ = -16 * z ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [Δ, b₂, b₄, b₆, b₈]; ring

private lemma fourTwist (a b z : K) : (twistModel a b z).c₄ = -48 * a * z ^ 2 := by
  simp [c₄, b₂, b₄]; ring

variable [NeZero (2 : K)]

private lemma ellTwist {a b z : K} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hz : z ≠ 0) :
    (twistModel a b z).IsElliptic := by
  apply (isElliptic_iff _).mpr; rw [deltaTwist]; apply isUnit_iff_ne_zero.mpr
  have n : (16 : K) ≠ 0 := by
    rw [show (16 : K) = 2 ^ 4 by norm_num]
    exact pow_ne_zero _ (NeZero.ne _)
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr n) (pow_ne_zero _ hz)) hd

variable [NeZero (3 : K)]

private lemma scalings (a b c d : K) (v : VariableChange K) :
    v • twistModel a b c = twistModel a b d ↔
      v.s = 0 ∧
        v.r = 0 ∧
          v.t = 0 ∧
            a * c ^ 2 = a * d ^ 2 * (v.u.val) ^ 4 ∧
              b * c ^ 3 = b * d ^ 3 * (v.u.val) ^ 6 := by
  constructor
  · intro e; have h1 := congrArg a₁ e; have h2 := congrArg a₂ e; have h3 := congrArg a₃ e
    have h4 := congrArg a₄ e; have h6 := congrArg a₆ e
    simp only [variableChange_def, twistModel, zero_add, add_zero, mul_zero, sub_zero,
      Units.val_inv_eq_inv_val] at h1 h2 h3 h4 h6
    have hs : v.s = 0 :=
      (mul_eq_zero.mp
            ((mul_eq_zero.mp h1).resolve_left (inv_ne_zero v.u.ne_zero))).resolve_left
        (NeZero.ne _)
    have hr : v.r = 0 := by
      rw [hs] at h2
      simp only [zero_pow two_ne_zero, sub_zero] at h2
      exact
        (mul_eq_zero.mp
              ((mul_eq_zero.mp h2).resolve_left
                (pow_ne_zero _ (inv_ne_zero v.u.ne_zero)))).resolve_left
          (NeZero.ne _)
    have ht : v.t = 0 :=
      (mul_eq_zero.mp
            ((mul_eq_zero.mp h3).resolve_left
              (pow_ne_zero _ (inv_ne_zero v.u.ne_zero)))).resolve_left
        (NeZero.ne _)
    refine ⟨hs, hr, ht, ?_, ?_⟩ <;> simp [hr, hs, ht] at h4 h6 <;> field_simp at h4 h6 <;>
      first
      | linear_combination h4
      | linear_combination h6
  · rintro ⟨s, r, t, ea, eb⟩; rw [variableChange_def]
    ext <;> simp [r, s, t] <;> field_simp <;>
      first
      | linear_combination ea
      | linear_combination eb

private lemma criterion {a b c d : K} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hc : c ≠ 0)
    (hn : d ≠ 0) :
    (∃ v : VariableChange K, v • twistModel a b c = twistModel a b d) ↔
      IsSquare (c / d) ∨ (b = 0 ∧ IsSquare (-(c / d))) := by
  constructor
  · rintro ⟨v, hv⟩; obtain ⟨_, _, _, ea, eb⟩ := (scalings a b c d v).mp hv
    by_cases bz : b = 0
    · have az : a ≠ 0 := fun az => hd (by simp [az, bz])
      have e : (c / d) ^ 2 = (v.u.val ^ 2) ^ 2 := by
        field_simp
        apply mul_left_cancel₀ az; linear_combination ea
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
      · exact Or.inl ⟨v.u.val, by rw [h, pow_two]⟩
      · exact Or.inr ⟨bz, v.u.val, by rw [h, neg_neg, pow_two]⟩
    · left; refine ⟨v.u.val ^ 3 / (c / d), ?_⟩; field_simp; apply mul_left_cancel₀ bz
      linear_combination eb
  · intro h
    have mk (z : K) (nz : z ≠ 0) (e4 : a * c ^ 2 = a * d ^ 2 * z ^ 4)
      (e6 : b * c ^ 3 = b * d ^ 3 * z ^ 6) :
      ∃ v : VariableChange K, v • twistModel a b c = twistModel a b d :=
      ⟨⟨Units.mk0 z nz, 0, 0, 0⟩, (scalings ..).mpr ⟨rfl, rfl, rfl, e4, e6⟩⟩
    rcases h with ⟨w, hw⟩ | ⟨bz, w, hw⟩
    · have e : c = w * w * d := (div_eq_iff hn).mp hw
      have nw : w ≠ 0 := fun h => hc (by simpa [h] using e)
      apply mk w nw <;> rw [e] <;> ring
    · have e : c = -(w * w) * d := (div_eq_iff hn).mp (neg_eq_iff_eq_neg.mp hw)
      have nw : w ≠ 0 := fun h => hc (by simpa [h] using e); subst b
      apply mk w nw <;> rw [e] <;> ring

private lemma finiteCrit [Fintype K] {a : K} (az : a ≠ 0) :
    (∀ c : K, c ≠ 0 → ∃ v : VariableChange K, v • twistModel a 0 c = twistModel a 0 1) ↔
      Fintype.card K % 4 = 3 := by
  classical
  have ac : 4 * a ^ 3 + 27 * (0 : K) ^ 2 ≠ 0 := by
    have h : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 ^ 2 by norm_num]
      exact pow_ne_zero _ (NeZero.ne _)
    simpa using mul_ne_zero h (pow_ne_zero 3 az)
  have char : ringChar K ≠ 2 := by
    intro e; have q := ringChar.Nat.cast_ringChar (R := K)
    rw [e] at q; exact (NeZero.ne (2 : K)) q
  have key (c : K) (nc : c ≠ 0) := criterion (c := c) (d := 1) ac nc one_ne_zero
  constructor
  · intro h; by_contra bad; have s := (FiniteField.isSquare_neg_one_iff (F := K)).mpr bad
    obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare char
    have nx : x ≠ 0 := fun e => hx (e ▸ IsSquare.zero)
    rcases (key x nx).mp (h x nx) with h | ⟨_, h⟩
    · exact hx (by simpa using h)
    · exact hx (by simpa using s.mul h)
  · intro h c nc; apply (key c nc).mpr; simp only [div_one, true_and]
    by_cases sc : IsSquare c
    · exact Or.inl sc
    · right
      have s :=
        quadraticChar_neg_one_iff_not_isSquare.mpr
          (show ¬IsSquare (-1 : K) from fun sq =>
            (FiniteField.isSquare_neg_one_iff.mp sq) h)
      have t := quadraticChar_neg_one_iff_not_isSquare.mpr sc
      apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr nc)).mp
      rw [← neg_one_mul c, map_mul, s, t]; decide

/-- **Pointed isomorphisms of quadratic twists of a short elliptic curve.**
In characteristic different from two and three, all quadratic twists of a fixed nonsingular
short model have the same $j$-invariant. When the constant coefficient is nonzero, two nonzero twist
parameters c and d give isomorphic pointed curves exactly when their ratio is a square. When the
constant coefficient is zero, the curves are isomorphic exactly when the ratio or its
negative is a square. Thus over a finite field of this characteristic all quadratic twists
of a fixed model with invariant 1728 are isomorphic exactly when the field size is three
modulo four.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, II, Theorem 2.1(b) and Remark 2.2, pp. 50–51. The square-class criteria and the
finite-field consequence are derived from the admissible changes of variables.
-/
public theorem short_quadratic_twist_isomorphism_at_exceptional_j (a b : K)
    (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    let E (c : K) : WeierstrassCurve K := ⟨0, 0, 0, a * c ^ 2, b * c ^ 3⟩
    (∀ (c d : K),
        c ≠ 0 →
          d ≠ 0 →
            ∃ (_ : (E c).IsElliptic) (_ : (E d).IsElliptic),
              (E c).j = (E d).j ∧
                ((∃ v : VariableChange K, v • E c = E d) ↔
                  IsSquare (c / d) ∨ (b = 0 ∧ IsSquare (-(c / d))))) ∧
      (∀ [Fintype K],
        b = 0 →
          ((∀ c : K, c ≠ 0 → ∃ v : VariableChange K, v • E c = E 1) ↔
            Fintype.card K % 4 = 3)) := by
  intro E; constructor
  · intro c d hc hn; refine ⟨ellTwist hd hc, ellTwist hd hn, ?_, criterion hd hc hn⟩
    rw [j_eq, j_eq]
    change
      (twistModel a b c).Δ⁻¹ * (twistModel a b c).c₄ ^ 3 =
        (twistModel a b d).Δ⁻¹ * (twistModel a b d).c₄ ^ 3
    rw [fourTwist, fourTwist, deltaTwist, deltaTwist]; field_simp
  · intro _ hb; subst b; exact finiteCrit (fun e => hd (by simp [e]))


end WeierstrassCurve

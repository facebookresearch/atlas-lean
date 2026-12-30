/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A free monoid in a semidirect product by scaling

The cyclic coordinate records word length. After dividing the translation coordinate by the
nonzero translation, prepending a letter multiplies that coordinate by the scale and adds a
binary digit. For equal-length words we bound the separation of the resulting coordinates.
-/

open Multiplicative FreeMonoid

/-- For an additive subgroup $H$ of the reals and a nonzero real $r$ with $rH = H$, this is
the action of the infinite cyclic group on $H$ whose generator multiplies by $r$.

Source: The action in [J. Sánchez, *Free group algebras in Malcev-Neumann skew fields of
fractions*, arXiv:1107.2429v1 (§3.2, Lemma 12, p. 12)][sanchez2011free], defined here for
any such scale. -/
@[expose] public noncomputable def AddSubgroup.zpowersScaling (H : AddSubgroup ℝ) (r : ℝ)
    (hr : r ≠ 0) (hH : H.map (AddMonoidHom.mulLeft r) = H) :
    Multiplicative ℤ →* MulAut (Multiplicative H) :=
  zpowersHom _ (AddEquiv.toMultiplicative
    ((H.equivMapOfInjective (AddMonoidHom.mulLeft r) (mul_right_injective₀ hr)).trans
      (AddEquiv.addSubgroupCongr hH)))

namespace SemidirectProduct

-- In the expanding case a nonzero gap is at least one. In the contracting case it is
-- strictly less than two, so the scaled gap cannot cancel a change of the leading digit.
private theorem binary_separation (r : ℝ) (f : FreeMonoid Bool → ℝ)
    (step : ∀ b w, f (of b * w) = (if b then 1 else 0) + r * f w)
    (u v : FreeMonoid Bool) (hlen : u.toList.length = v.toList.length) (hne : u ≠ v) :
    (2 ≤ r → 1 ≤ |f u - f v|) ∧ (0 < r → r ≤ 1 / 2 → 0 < |f u - f v| ∧ |f u - f v| < 2) := by
  induction u using FreeMonoid.inductionOn' generalizing v with
  | one =>
    cases v <;> simp_all
  | of_mul b u ih =>
    cases v with
    | one => simp at hlen
    | of_mul c v =>
      have htail : u.toList.length = v.toList.length := Nat.succ.inj hlen
      rw [step, step, add_sub_add_comm, ← mul_sub]
      let d : ℝ := (if b then 1 else 0) - (if c then 1 else 0)
      have hd : |d| = if b = c then 0 else 1 := by cases b <;> cases c <;> norm_num [d]
      by_cases huv : u = v
      · subst v
        have hbc : b ≠ c := fun h => hne (by rw [h])
        rw [sub_self, mul_zero, add_zero, hd, ite_eq_right hbc]
        norm_num
      obtain ⟨large, small⟩ := ih v htail huv
      have hd' : |d| ≤ 1 := by rw [hd]; split <;> norm_num
      constructor
      · intro hr
        have hgap : 2 ≤ |r * (f u - f v)| := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ r)]
          simpa using mul_le_mul hr (large hr) zero_le_one (by linarith : 0 ≤ r)
        have h := abs_sub_abs_le_abs_sub (r * (f u - f v)) (-d)
        rw [abs_neg, sub_neg_eq_add, add_comm] at h
        linarith
      · intro hr hr'
        obtain ⟨hp, hl⟩ := small hr hr'
        have hg : 0 < |r * (f u - f v)| ∧ |r * (f u - f v)| < 1 := by
          rw [abs_mul, abs_of_pos hr]
          exact ⟨mul_pos hr hp, by linarith [mul_lt_mul_of_pos_left hl hr]⟩
        refine ⟨abs_pos.mpr ?_, (abs_add_le d _).trans_lt (by linarith)⟩
        intro heq
        have he : |d| = |r * (f u - f v)| := by
          rw [show d = _ from eq_neg_of_add_eq_zero_left heq, abs_neg]
        rw [hd] at he
        split at he <;> linarith

/-- Let $H$ be an additive subgroup of the reals and $r$ a real scale with $rH=H$ and
either $r \ge 2$ or $0 < r \le 1/2$. For nonzero $t \in H$ (so $H$ is nontrivial), form the
semidirect product with the infinite cyclic group whose generator $x$ scales by $r$.
Sending the two letters to $tx$ and $x$ gives an injective monoid homomorphism from the free
monoid, including the empty word, which maps to the identity.

Source: [J. Sánchez, *Free group algebras in Malcev-Neumann skew fields of fractions*,
arXiv:1107.2429v1 (§3.2, Lemma 12, p. 12)][sanchez2011free]. Journal edition:
[J. Sánchez, *Free group algebras in Malcev-Neumann skew fields of fractions*, Forum
Mathematicum 26 (2014), 443–466][sanchez2014free] (not read; unverified). -/
public theorem injective_lift_of_scaling (H : AddSubgroup ℝ) (r : ℝ)
    (hr : 2 ≤ r ∨ 0 < r ∧ r ≤ 1 / 2) (hH : H.map (AddMonoidHom.mulLeft r) = H)
    (t : H) (ht : t ≠ 0) :
    let φ := H.zpowersScaling r (by rcases hr with h | h <;> linarith) hH
    Function.Injective (FreeMonoid.lift fun b : Bool =>
      (⟨ofAdd (if b then t else 0), ofAdd 1⟩ : Multiplicative H ⋊[φ] Multiplicative ℤ)) := by
  intro φ
  let F := FreeMonoid.lift fun b : Bool =>
    (⟨ofAdd (if b then t else 0), ofAdd 1⟩ : Multiplicative H ⋊[φ] Multiplicative ℤ)
  have length_eq (w : FreeMonoid Bool) : (F w).right.toAdd = w.toList.length := by
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul b w ih =>
      rw [map_mul, mul_right, toAdd_mul, ih]
      simp [F, add_comm]
  let f (w : FreeMonoid Bool) : ℝ := ((F w).left.toAdd : ℝ) / t
  have step (b : Bool) (w : FreeMonoid Bool) : f (of b * w) = (if b then 1 else 0) + r * f w := by
    have ht' : (t : ℝ) ≠ 0 := fun h => ht (Subtype.ext h)
    have scale (z : Multiplicative H) : ((φ (ofAdd 1) z).toAdd : ℝ) = r * (z.toAdd : ℝ) := by
      unfold φ AddSubgroup.zpowersScaling
      rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
      rfl
    unfold f
    rw [map_mul, mul_left, toAdd_mul, AddSubgroup.coe_add]
    change ((↑(if b then t else (0 : H)) : ℝ) + ((φ (ofAdd 1) (F w).left).toAdd : ℝ)) / t = _
    rw [scale, add_div, mul_div_assoc]
    cases b <;> simp [ht']
  intro u v heq
  change F u = F v at heq
  have hlen : u.toList.length = v.toList.length := by
    exact_mod_cast (length_eq u).symm.trans ((congrArg (fun z => z.right.toAdd) heq).trans
      (length_eq v))
  by_contra hne
  obtain ⟨large, small⟩ := binary_separation r f step u v hlen hne
  have hzero : |f u - f v| = 0 := by simp [f, heq]
  rcases hr with h | ⟨h, h'⟩
  · linarith [large h]
  · linarith [(small h h').1]

end SemidirectProduct

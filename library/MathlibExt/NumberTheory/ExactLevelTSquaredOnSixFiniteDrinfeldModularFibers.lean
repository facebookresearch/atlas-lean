/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Exact level T² on six finite Drinfeld modular fibers -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def op {K : Type} [_i : Field K] (a b z : K) : K :=
  z + a * z ^ 2 + b * z ^ 4

private def pairOK {K : Type} [_i : Field K] (v : K × K) : Prop :=
  v.2 ≠ 0 ∧ op v.1 v.2 1 ≠ 0 ∧ op v.1 v.2 (op v.1 v.2 1) = 0

private def tripleOK {K : Type} [_i : Field K] (v : (K × K) × K) : Prop :=
  v.1.2 ≠ 0 ∧ op v.1.1 v.1.2 v.2 ≠ 0 ∧ op v.1.1 v.1.2 (op v.1.1 v.1.2 v.2) = 0

private def good {K : Type} [_i : Field K] (w : K) : Prop :=
  w ≠ 0 ∧ w ^ 3 ≠ 1

private def parB {K : Type} [_i : Field K] (w : K) : K :=
  (1 + w + w ^ 2) / (w ^ 3 + w)

section
variable {K : Type} [Field K] [CharP K 2]
private theorem twoK : (2 : K) = 0 :=
  CharP.cast_eq_zero _ 2

private theorem nn (w : K) : w + w = 0 := by linear_combination w * (twoK (K := K))

private theorem pnorm (a b : K) : pairOK (a, b) ↔ good (1 + a + b) ∧ b = parB (1 + a + b) := by
  let w := 1 + a + b; have hw : w = 1 + a + b := rfl;
  have ha : a = w + 1 + b := by linear_combination -hw - (1 + b) * (twoK (K := K))
  change (b ≠ 0 ∧ op a b 1 ≠ 0 ∧ op a b (op a b 1) = 0) ↔ _
  have hw' : op a b 1 = w := by simp [op, w]
  rw [hw']; change (b ≠ 0 ∧ w ≠ 0 ∧ op a b w = 0) ↔ good w ∧ b = parB w
  have form : op a b w = w * ((1 + w + w ^ 2) + b * (w ^ 3 + w)) := by rw [ha, op]; ring
  have df : w ^ 3 + w = w * (w + 1) ^ 2 := by linear_combination -w ^ 2 * (twoK (K := K))
  have dg : w ^ 3 - 1 = (w - 1) * (1 + w + w ^ 2) := by ring
  constructor
  · rintro ⟨b0, w0, eq⟩; rw [form] at eq; have eq' := (mul_eq_zero.mp eq).resolve_left w0
    have w1 : w ≠ 1 := by
      intro h; rw [h] at eq';
      have bad : (1 : K) = 0 := by linear_combination eq' - (b + 1) * (twoK (K := K))
      exact one_ne_zero bad
    have wp : w + 1 ≠ 0 := by intro q; apply w1; linear_combination q - twoK (K := K)
    have den : w ^ 3 + w ≠ 0 := by rw [df]; exact mul_ne_zero w0 (pow_ne_zero _ wp)
    have mulb : b * (w ^ 3 + w) = 1 + w + w ^ 2 := by
      linear_combination eq' - (1 + w + w ^ 2) * (twoK (K := K))
    refine ⟨⟨w0, ?_⟩, (eq_div_iff den).mpr mulb⟩; intro eq3;
    have hs : 1 + w + w ^ 2 = 0 := by
      apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr w1); rw [← dg, eq3, sub_self]
    exact (mul_ne_zero b0 den) (mulb.trans hs)
  · rintro ⟨⟨w0, w3⟩, hb⟩; have w1 : w ≠ 1 := by intro h; apply w3; rw [h, one_pow]
    have wp : w + 1 ≠ 0 := by intro q; apply w1; linear_combination q - twoK (K := K)
    have den : w ^ 3 + w ≠ 0 := by rw [df]; exact mul_ne_zero w0 (pow_ne_zero _ wp)
    have num : 1 + w + w ^ 2 ≠ 0 := by
      intro q; apply w3; apply sub_eq_zero.mp
      rw [dg, q, mul_zero]
    have mulb : b * (w ^ 3 + w) = 1 + w + w ^ 2 := (eq_div_iff den).mp hb
    refine ⟨hb ▸ div_ne_zero num den, w0, ?_⟩; rw [form, mulb, nn, mul_zero]

private def normalized : { v : K × K // pairOK v } ≃ { w : K // good w }
    where
  toFun v := ⟨1 + v.val.1 + v.val.2, (pnorm _ _ |>.mp v.property).1⟩
  invFun
    w :=
    ⟨(w.val + 1 + parB w.val, parB w.val),
      by
      apply (pnorm _ _).mpr
      have e : 1 + (w.val + 1 + parB w.val) + parB w.val = w.val := by
        linear_combination (1 + parB w.val) * (twoK (K := K))
      rw [e]; exact ⟨w.property, rfl⟩⟩
  left_inv
    v := by
    apply Subtype.ext; apply Prod.ext <;> dsimp
    · have e := (pnorm _ _ |>.mp v.property).2; rw [← e];
      linear_combination (1 + v.val.2) * (twoK (K := K))
    · exact (pnorm _ _ |>.mp v.property).2.symm
  right_inv
    w := by apply Subtype.ext; dsimp; linear_combination (1 + parB w.val) * (twoK (K := K))

omit [CharP K 2] in
private theorem scale (a b z w : K) : z * op (a * z) (b * z ^ 3) w = op a b (z * w) := by
  unfold op; ring

omit [CharP K 2] in
private theorem scales (a b z : K) (nz : z ≠ 0) :
    tripleOK ((a, b), z) ↔ pairOK (a * z, b * z ^ 3) := by
  have h : z * op (a * z) (b * z ^ 3) 1 = op a b z := by simpa using scale a b z 1
  have g := scale a b z (op (a * z) (b * z ^ 3) 1); rw [h] at g
  unfold tripleOK pairOK; dsimp; rw [← g, ← h]; simp [nz]

omit [CharP K 2] in
private theorem zne {v : (K × K) × K} (h : tripleOK v) : v.2 ≠ 0 := by
  intro z
  have e := h.2.1; rw [z] at e; simp [op] at e

private def markedEquiv : { v : (K × K) × K // tripleOK v } ≃ { v : K × K // pairOK v } × Kˣ
    where
  toFun
    v :=
    (⟨(v.val.1.1 * v.val.2, v.val.1.2 * v.val.2 ^ 3),
        (scales _ _ _ (zne v.property)).mp v.property⟩,
      Units.mk0 v.val.2 (zne v.property))
  invFun
    v :=
    ⟨((v.1.val.1 / (v.2 : K), v.1.val.2 / (v.2 : K) ^ 3), v.2), by
      apply (scales _ _ _ v.2.ne_zero).mpr; simpa [v.2.ne_zero] using v.1.property⟩
  left_inv
    v := by
    apply Subtype.ext; apply Prod.ext
    · apply Prod.ext <;> dsimp <;> simp [zne v.property]
    · rfl
  right_inv
    v := by
    apply Prod.ext
    · apply Subtype.ext; apply Prod.ext <;> dsimp <;> simp [v.2.ne_zero]
    · apply Units.ext; rfl

omit [CharP K 2] in
private theorem goodCard [Fintype K] :
    Nat.card { w : K // good w } = (Fintype.card K - 1) - ((Fintype.card K - 1).gcd 3) := by
  classical
  let H : Subgroup Kˣ := (powMonoidHom 3).ker
  let e : { w : K // good w } ≃ { u : Kˣ // u ∉ H } :=
    {
      toFun := fun w ↦
        ⟨Units.mk0 w.val w.property.1, by
          intro h
          apply w.property.2
          have g : (Units.mk0 w.val w.property.1) ^ 3 = 1 := h; exact congrArg Units.val g⟩,
      invFun := fun u ↦
        ⟨u.val, ⟨u.val.ne_zero, by intro h; apply u.property; apply Units.ext; exact h⟩⟩,
      left_inv := fun _ ↦ rfl,
      right_inv := fun u ↦ by apply Subtype.ext; apply Units.ext; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_units];
  change _ - Fintype.card H = _;
  have hh : Nat.card H = (Nat.card Kˣ).gcd 3 := IsCyclic.card_powMonoidHom_ker Kˣ 3;
  rw [Nat.card_units, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hh; rw [hh]

end

/-- **Exact level T² on six finite Drinfeld modular fibers**

Over a field of $2^k$ elements, $1\le k\le6$, set $T=1$ and take the rank-two action
$L(z)=z+az^2+bz^4$, $b\ne0$. A point of exact level $T^2$ has $L(z)\ne0$ and
$L(L(z))=0$. Scaling gives a unique representative with $z=1$ and coefficients
$(az,bz^3)$. There $w=1+a+b$ is nonzero and $w^3\ne1$. Conversely each such $w$
gives $b=(1+w+w^2)/(w^3+w)$ and $a=w+1+b$. The numbers of representatives are
$0,0,6,12,30,60$. Before scaling, the counts are $0,0,42,180,930,3780$.

Source: Bjorn Poonen, [Introduction to Drinfeld modules](https://math.mit.edu/~poonen/papers/drinfeld.pdf#page=17),
Example 7.1, pp. 17–18, on the nonzero intermediate torsion point and normalization.
The parameter and finite counts are derived here. -/
public theorem exact_level_t_squared_on_six_finite_drinfeld_modular_fibers :
    let op {K : Type} [_i : Field K] (a b z : K) : K := z + a * z ^ 2 + b * z ^ 4
    let pairOK {K : Type} [_i : Field K] (v : K × K) : Prop :=
      v.2 ≠ 0 ∧ op v.1 v.2 1 ≠ 0 ∧ op v.1 v.2 (op v.1 v.2 1) = 0
    let tripleOK {K : Type} [_i : Field K] (v : (K × K) × K) : Prop :=
      v.1.2 ≠ 0 ∧ op v.1.1 v.1.2 v.2 ≠ 0 ∧ op v.1.1 v.1.2 (op v.1.1 v.1.2 v.2) = 0
    let good {K : Type} [_i : Field K] (w : K) : Prop := w ≠ 0 ∧ w ^ 3 ≠ 1
    let parB {K : Type} [_i : Field K] (w : K) : K := (1 + w + w ^ 2) / (w ^ 3 + w)
    ∀ (K : Type) [_i : Field K] [_j : Fintype K] [_p : CharP K 2] (i : Fin 6),
      Fintype.card K = 2 ^ (i.val + 1) →
        (∀ a b : K, pairOK (a, b) ↔ good (1 + a + b) ∧ b = parB (1 + a + b)) ∧
          (∀ a b z : K, z ≠ 0 → (tripleOK ((a, b), z) ↔ pairOK (a * z, b * z ^ 3))) ∧
            Nat.card { v : K × K // pairOK v } = (![0, 0, 6, 12, 30, 60] : Fin 6 → ℕ) i ∧
              Nat.card { v : (K × K) × K // tripleOK v } =
                (![0, 0, 42, 180, 930, 3780] : Fin 6 → ℕ) i := by
  intro op pairOK tripleOK good parB K _ _ _ i h; refine ⟨pnorm, scales, ?_, ?_⟩
  · change Nat.card { v : K × K // MetaMathlibExt.pairOK v } = _;
    rw [Nat.card_congr normalized, goodCard, h]; fin_cases i <;> decide
  · change Nat.card { v : (K × K) × K // MetaMathlibExt.tripleOK v } = _;
    rw [Nat.card_congr markedEquiv, Nat.card_prod, Nat.card_congr normalized, goodCard,
      Nat.card_units, Nat.card_eq_fintype_card, h];
    fin_cases i <;> decide

end MetaMathlibExt

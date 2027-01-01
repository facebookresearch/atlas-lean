/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ArtinGroup.LawrenceKrammer.Representation
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import all MathlibExt.GroupTheory.ArtinGroup.LawrenceKrammer.Representation

/-!
# Faithfulness of the Lawrence–Krammer representation

Daan Krammer, *Braid groups are linear*, arXiv:math/0405198v1,
Theorem 4.6, p.145, under the Section 4 specialization on p.142.
The proof from the formalization of Krammer's theorem in `FormalizedPapers`
uses positive-prefix detection and central-twist fractions. It also gives an
embedding into the general linear group over the real rational function field.
-/

public section

noncomputable section

namespace CoxeterMatrix.ArtinGroup

open Internal

local notation "Braid" n:arg =>
  PresentedGroup (CoxeterMatrix.artinRelationsSet (CoxeterMatrix.A (n - 1)))

-- Use the canonical Artin group's definitionally equal presented carrier internally.
-- This fixes its group instance before rewriting products of words.
/-- The Lawrence–Krammer representation of the presented braid group for real `q ≠ 0`. -/
@[expose] def Internal.representedHom (n : ℕ) (q : ℝ) (hq : q ≠ 0) :
    Braid n →*
      (Module.End (LaurentPolynomial ℝ) (LawrenceKrammerIndex n → LaurentPolynomial ℝ))ˣ :=
  lawrenceKrammerRep n q hq

private lemma representedHom_generator (n : ℕ) (q : ℝ) (hq : q ≠ 0) (k : Fin (n - 1)) :
    ↑(representedHom n q hq (PresentedGroup.of k)) =
      generatorOperator n (LaurentPolynomial.C q) (LaurentPolynomial.T 1) k.val :=
  representation_generator n q hq k

/-- The braid spelled by a word in the generators. -/
@[expose] def Internal.wordValue {n : ℕ} (w : List (Fin (n - 1))) : Braid n :=
  (w.map PresentedGroup.of).prod

/-- The empty word spells the trivial braid. -/
lemma Internal.wordValue_nil (n : ℕ) : wordValue (n := n) [] = 1 := rfl

/-- A nonempty word spells its first generator times the braid of the rest. -/
lemma Internal.wordValue_cons {n : ℕ} (k : Fin (n - 1)) (w : List (Fin (n - 1))) :
    wordValue (k :: w) = PresentedGroup.of k * wordValue w := rfl

/-- Concatenated words spell the product of their braids. -/
lemma Internal.wordValue_append {n : ℕ} (v w : List (Fin (n - 1))) :
    wordValue (v ++ w) = wordValue v * wordValue w := by
  simp only [wordValue, List.map_append, List.prod_append]

/-- The braid relation for two neighbouring generators. -/
lemma Internal.braid_adjacent {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    (PresentedGroup.of i : Braid n) * PresentedGroup.of j * PresentedGroup.of i =
      PresentedGroup.of j * PresentedGroup.of i * PresentedGroup.of j := by
  have hij : i ≠ j := by intro he; subst j; omega
  have hm : (CoxeterMatrix.A (n - 1)).M i j = 3 := by
    change (if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2) = 3
    simp only [hij, h, or_true, ite_false, ite_true]
  have hh := CoxeterMatrix.ArtinGroup.braid_relation (CoxeterMatrix.A (n - 1)) hij
    (by rw [hm]; decide)
  change CoxeterMatrix.alternatingWord (PresentedGroup.of i : Braid n) (PresentedGroup.of j)
      ((CoxeterMatrix.A (n - 1)).M i j) =
    CoxeterMatrix.alternatingWord (PresentedGroup.of j : Braid n) (PresentedGroup.of i)
      ((CoxeterMatrix.A (n - 1)).M i j) at hh
  simpa only [hm, CoxeterMatrix.alternatingWord, mul_one, CoxeterMatrix.ArtinGroup.of,
    mul_assoc] using hh

/-- The generators at `i` and `j` commute if `i + 1 < j`. -/
lemma Internal.braid_far {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 1 < j.val) :
    (PresentedGroup.of i : Braid n) * PresentedGroup.of j =
      PresentedGroup.of j * PresentedGroup.of i := by
  have hij : i ≠ j := by intro he; subst j; omega
  have hm : (CoxeterMatrix.A (n - 1)).M i j = 2 := by
    change (if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2) = 2
    simp only [hij, show j.val + 1 ≠ i.val by omega,
      show i.val + 1 ≠ j.val by omega, or_self, ite_false]
  have hh := CoxeterMatrix.ArtinGroup.braid_relation (CoxeterMatrix.A (n - 1)) hij
    (by rw [hm]; decide)
  change CoxeterMatrix.alternatingWord (PresentedGroup.of i : Braid n) (PresentedGroup.of j)
      ((CoxeterMatrix.A (n - 1)).M i j) =
    CoxeterMatrix.alternatingWord (PresentedGroup.of j : Braid n) (PresentedGroup.of i)
      ((CoxeterMatrix.A (n - 1)).M i j) at hh
  simpa only [hm, CoxeterMatrix.alternatingWord, mul_one, CoxeterMatrix.ArtinGroup.of] using hh

/-- Equivalence of positive words: their values agree in every monoid under every assignment
satisfying the braid relations. -/
@[expose] def Internal.PositiveEq {n : ℕ} (v w : List (Fin (n - 1))) : Prop :=
  ∀ (M : Type) [Monoid M] (f : Fin (n - 1) → M),
    (∀ i j, i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) →
    (∀ i j, i.val + 1 < j.val → f i * f j = f j * f i) →
      (v.map f).prod = (w.map f).prod

/-- Every positive word is equivalent to itself. -/
lemma Internal.PositiveEq.refl {n : ℕ} (w : List (Fin (n - 1))) : PositiveEq w w := by
  intro M inst f h₁ h₂
  rfl

/-- Equivalence of positive words is symmetric. -/
lemma Internal.PositiveEq.symm {n : ℕ} {v w : List (Fin (n - 1))}
    (h : PositiveEq v w) : PositiveEq w v := by
  intro M inst f h₁ h₂
  exact (h M f h₁ h₂).symm

/-- Equivalence of positive words is transitive. -/
lemma Internal.PositiveEq.trans {n : ℕ} {u v w : List (Fin (n - 1))}
    (h : PositiveEq u v) (h' : PositiveEq v w) : PositiveEq u w := by
  intro M inst f h₁ h₂
  exact (h M f h₁ h₂).trans (h' M f h₁ h₂)

/-- Equivalent positive words stay equivalent after a common first generator. -/
lemma Internal.PositiveEq.cons {n : ℕ} {v w : List (Fin (n - 1))}
    (h : PositiveEq v w) (i : Fin (n - 1)) : PositiveEq (i :: v) (i :: w) := by
  intro M inst f h₁ h₂
  simp only [List.map_cons, List.prod_cons, h M f h₁ h₂]

private lemma positiveEq_adjacent {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 1 = j.val)
    (w : List (Fin (n - 1))) : PositiveEq (i :: j :: i :: w) (j :: i :: j :: w) := by
  intro M inst f h₁ h₂
  simp only [List.map_cons, List.prod_cons]
  rw [← mul_assoc, ← mul_assoc, h₁ i j h]
  simp only [mul_assoc]

/-- For `i + 1 < j`, swapping initial letters `i, j` gives an equivalent positive word. -/
lemma Internal.positiveEq_far {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 1 < j.val)
    (w : List (Fin (n - 1))) : PositiveEq (i :: j :: w) (j :: i :: w) := by
  intro M inst f h₁ h₂
  simp only [List.map_cons, List.prod_cons]
  rw [← mul_assoc, h₂ i j h, mul_assoc]

/-- Equivalent positive words spell the same braid. -/
lemma Internal.PositiveEq.value {n : ℕ} {v w : List (Fin (n - 1))}
    (h : PositiveEq v w) : wordValue v = wordValue w :=
  h (Braid n) PresentedGroup.of braid_adjacent braid_far

/-- Equivalent positive words have the same length. -/
lemma Internal.PositiveEq.length {n : ℕ} {v w : List (Fin (n - 1))}
    (h : PositiveEq v w) : v.length = w.length := by
  have hh := h (Multiplicative ℕ) (fun _ => Multiplicative.ofAdd 1)
    (by intros; rfl) (by intros; rfl)
  have hel : ∀ z : List (Fin (n - 1)),
      ((z.map fun _ => Multiplicative.ofAdd 1).prod).toAdd = z.length := by
    intro z
    induction z with
    | nil => rfl
    | cons i z ih => simp [add_comm]
  simpa only [hel] using congrArg Multiplicative.toAdd hh

/-- The product of the generator operators along a word. -/
@[expose] def Internal.wordOperator {R : Type*} [CommRing R] (n : ℕ) (q t : R)
    (w : List (Fin (n - 1))) : Module.End R ((LawrenceKrammerIndex n → R)) :=
  (w.map fun k => generatorOperator n q t k.val).prod

private lemma wordOperator_cons {R : Type*} [CommRing R] {n : ℕ} (q t : R) (k : Fin (n - 1))
    (w : List (Fin (n - 1))) :
    wordOperator n q t (k :: w) = generatorOperator n q t k.val * wordOperator n q t w := rfl

private lemma Internal.PositiveEq.operator {R : Type} [CommRing R] {n : ℕ}
    {v w : List (Fin (n - 1))} (h : PositiveEq v w) (q t : R) :
    wordOperator n q t v = wordOperator n q t w := by
  apply h
  · intro i j hij
    rw [← hij]
    exact generator_braid n q t i.val (by have := j.isLt; omega)
  · intro i j hij
    exact generator_commute n q t i.val j.val hij (by have := j.isLt; omega)

/-- The coordinate at a pair of strands, or zero when there is no such pair. -/
@[expose] def Internal.coordinateProjection {R : Type*} [CommRing R] (n i j : ℕ) :
    (LawrenceKrammerIndex n → R) →ₗ[R] R :=
  if h : i < j ∧ j < n then
    LinearMap.proj (⟨(⟨i, h.1.trans h.2⟩, ⟨j, h.2⟩), h.1⟩ : LawrenceKrammerIndex n)
  else 0

private lemma coordinateProjection_vector {R : Type*} [CommRing R] (n i j a b : ℕ) (hij : i < j) (hjn : j < n) :
    coordinateProjection (R := R) n i j (lawrenceKrammerVector n a b) =
      if i = a ∧ j = b then 1 else 0 := by
  simp [coordinateProjection, hij, hjn, lawrenceKrammerVector]

private lemma coordinateProjection_apply {R : Type*} [CommRing R] (n : ℕ) (p : LawrenceKrammerIndex n)
    (v : LawrenceKrammerIndex n → R) :
    coordinateProjection n p.1.1.val p.1.2.val v = v p := by
  simp [coordinateProjection, p.2, p.1.2.isLt]

private lemma pair_cases (k i j : ℕ) (hij : i < j) :
    (i = k ∧ j = k + 1) ∨ (i < k ∧ j = k) ∨ (i < k ∧ j = k + 1) ∨
      (i = k ∧ k + 1 < j) ∨ (i = k + 1 ∧ k + 1 < j) ∨
      (i < k ∧ k + 1 < j) ∨ j < k ∨ k + 1 < i := by omega

private lemma row_zero {R : Type*} [CommRing R] (n : ℕ) (q : R) (k : ℕ) (hk : k + 1 < n)
    (v : LawrenceKrammerIndex n → R) :
    coordinateProjection n k (k + 1) (generatorOperator n q 0 k v) = 0 := by
  suffices h : (coordinateProjection (R := R) n k (k + 1)).comp
      (generatorOperator n q 0 k) = 0 from congrArg (fun f => f v) h
  apply (Pi.basisFun R (LawrenceKrammerIndex n)).ext
  intro p
  have hpord : p.1.1.val < p.1.2.val := p.2
  have hpn : p.1.2.val < n := p.1.2.isLt
  rw [← coordinate_basis]
  simp only [LinearMap.comp_apply, generator_on_coordinate n q 0 k _ _ p.2 p.1.2.isLt,
    lawrenceKrammerColumn]
  rcases pair_cases k p.1.1.val p.1.2.val p.2 with hp | hp | hp | hp | hp | hp | hp | hp
  all_goals
    simp (disch := omega) only [hp, map_add, map_smul, coordinateProjection_vector,
      LinearMap.zero_apply, ite_eq_right, ite_true,
      true_and, and_true, zero_mul, zero_smul, map_zero,
      zero_add, add_zero, smul_zero]

private def rowExpression {R : Type*} [CommRing R] (n : ℕ) (q : R) (k i j : ℕ) :
    (LawrenceKrammerIndex n → R) →ₗ[R] R :=
  if i = k ∧ j = k + 1 then 0
  else if j = k then
    (1 - q) • coordinateProjection n i k + coordinateProjection n i (k + 1)
  else if j = k + 1 ∧ i < k then q • coordinateProjection n i k
  else if i = k then coordinateProjection n (k + 1) j
  else if i = k + 1 then
    (1 - q) • coordinateProjection n (k + 1) j + q • coordinateProjection n k j
  else coordinateProjection n i j

private lemma row_formula {R : Type*} [CommRing R] (n : ℕ) (q : R) (k i j : ℕ)
    (hk : k + 1 < n) (hij : i < j) (hjn : j < n) (v : LawrenceKrammerIndex n → R) :
    coordinateProjection n i j (generatorOperator n q 0 k v) =
      rowExpression n q k i j v := by
  suffices hh : (coordinateProjection (R := R) n i j).comp (generatorOperator n q 0 k) =
      rowExpression n q k i j from congrArg (fun f => f v) hh
  apply (Pi.basisFun R (LawrenceKrammerIndex n)).ext
  intro p
  have hpord : p.1.1.val < p.1.2.val := p.2
  have hpn : p.1.2.val < n := p.1.2.isLt
  rw [← coordinate_basis]
  simp only [LinearMap.comp_apply, generator_on_coordinate n q 0 k _ _ p.2 p.1.2.isLt,
    lawrenceKrammerColumn, rowExpression]
  rcases pair_cases k i j hij with hrow | hrow | hrow | hrow | hrow | hrow | hrow | hrow <;>
    rcases pair_cases k p.1.1.val p.1.2.val p.2 with hcol | hcol | hcol | hcol | hcol | hcol | hcol | hcol
  all_goals
    simp (disch := omega) only [hrow, hcol, map_add, map_smul, coordinateProjection_vector,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      ite_eq_right, ite_true, true_and, and_true,
      zero_mul, zero_smul, map_zero, zero_add, add_zero, mul_zero, smul_eq_mul]

/-- All coordinates of the vector are nonnegative. -/
@[expose] def Internal.NonnegativeVector {n : ℕ} (v : LawrenceKrammerIndex n → ℝ) : Prop :=
  ∀ p, 0 ≤ v p

private lemma projection_nonneg {n : ℕ} {v : (LawrenceKrammerIndex n → ℝ)}
    (hv : NonnegativeVector v) (i j : ℕ) : 0 ≤ coordinateProjection n i j v := by
  unfold coordinateProjection
  split_ifs
  · exact hv _
  · exact le_rfl

private lemma generator_nonnegative (n : ℕ) (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (k : ℕ) (hk : k + 1 < n) {v : (LawrenceKrammerIndex n → ℝ)}
    (hv : NonnegativeVector v) : NonnegativeVector (generatorOperator n q 0 k v) := by
  intro p
  rw [← coordinateProjection_apply n p (generatorOperator n q 0 k v),
    row_formula n q k _ _ hk p.2 p.1.2.isLt]
  unfold rowExpression
  split_ifs <;> simp (failIfUnchanged := false) only [LinearMap.zero_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  all_goals
    first
    | exact le_rfl
    | exact projection_nonneg hv _ _
    | exact mul_nonneg hq.le (projection_nonneg hv _ _)
    | exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq'.le) (projection_nonneg hv _ _))
        (projection_nonneg hv _ _)
    | exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq'.le) (projection_nonneg hv _ _))
        (mul_nonneg hq.le (projection_nonneg hv _ _))

/-- The update rule for a set of vanishing coordinates at a generator `k`. -/
@[expose] def Internal.zeroStep (k : ℕ) (A : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  if i = k ∧ j = k + 1 then True
  else if j = k then A i k ∧ A i (k + 1)
  else if j = k + 1 ∧ i < k then A i k
  else if i = k then A (k + 1) j
  else if i = k + 1 then A (k + 1) j ∧ A k j
  else A i j

private lemma positive_combination_zero {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 0 < q) (hq' : q < 1) :
    (1 - q) * a + q * b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hq'.le) ha)
    (mul_nonneg hq.le hb)]
  simp only [mul_eq_zero, (sub_pos.mpr hq').ne', hq.ne', false_or]

private lemma positive_add_zero {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq' : q < 1) : (1 - q) * a + b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hq'.le) ha) hb]
  simp only [mul_eq_zero, (sub_pos.mpr hq').ne', false_or]

/-- For `0 < q < 1`, on a nonnegative vector, generator `k` with `k + 1 < n` at `t = 0` updates the
zeros at `i < j < n` by `zeroStep`. -/
lemma Internal.zeroStep_formula (n : ℕ) (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (k i j : ℕ) (hk : k + 1 < n) (hij : i < j) (hjn : j < n)
    {v : (LawrenceKrammerIndex n → ℝ)} (hv : NonnegativeVector v) :
    coordinateProjection n i j (generatorOperator n q 0 k v) = 0 ↔
      zeroStep k (fun a b => coordinateProjection n a b v = 0) i j := by
  rw [row_formula n q k i j hk hij hjn]
  unfold rowExpression zeroStep
  split_ifs <;> simp only [LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_eq_zero, hq.ne', false_or]
  · exact positive_add_zero (projection_nonneg hv _ _) (projection_nonneg hv _ _) hq'
  · exact positive_combination_zero (projection_nonneg hv _ _) (projection_nonneg hv _ _) hq hq'

/-- The vector with all coordinates equal to one. -/
@[expose] def Internal.startVector (n : ℕ) : (LawrenceKrammerIndex n → ℝ) := fun _ => 1

/-- The image at `t = 0` of the all-ones vector under a word. -/
@[expose] def Internal.endpoint (n : ℕ) (q : ℝ) (w : List (Fin (n - 1))) :
    (LawrenceKrammerIndex n → ℝ) :=
  wordOperator n q 0 w (startVector n)

/-- The empty word fixes the all-ones vector. -/
lemma Internal.endpoint_nil (n : ℕ) (q : ℝ) : endpoint n q [] = startVector n := rfl

/-- The first generator of a word acts last on the all-ones vector. -/
lemma Internal.endpoint_cons (n : ℕ) (q : ℝ) (k : Fin (n - 1)) (w : List (Fin (n - 1))) :
    endpoint n q (k :: w) = generatorOperator n q 0 k.val (endpoint n q w) := rfl

/-- At `i < j < n` the all-ones vector has coordinate one. -/
lemma Internal.start_projection (n i j : ℕ) (hij : i < j) (hjn : j < n) :
    coordinateProjection n i j (startVector n) = 1 := by
  rw [coordinateProjection, dite_eq_left (show i < j ∧ j < n from ⟨hij, hjn⟩)]
  rfl

/-- For `0 < q < 1`, the image of the all-ones vector at `t = 0` under a positive word is
nonnegative. -/
lemma Internal.endpoint_nonnegative (n : ℕ) (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (w : List (Fin (n - 1))) : NonnegativeVector (endpoint n q w) := by
  induction w with
  | nil => exact fun _ => zero_le_one
  | cons k w ih =>
    exact generator_nonnegative n q hq hq' k.val (by have := k.isLt; omega) ih

/-- Equivalent positive words give the same image of the all-ones vector. -/
lemma Internal.PositiveEq.endpoint {n : ℕ} {v w : List (Fin (n - 1))}
    (h : PositiveEq v w) (q : ℝ) : endpoint n q v = endpoint n q w :=
  congrArg (fun f : Module.End ℝ ((LawrenceKrammerIndex n → ℝ)) => f (startVector n)) (h.operator q 0)

/-- At `t = 0`, applying a nonempty word to the all-ones vector gives zero in the coordinate of its
first generator. -/
lemma Internal.endpoint_prefix_zero (n : ℕ) (q : ℝ) (k : Fin (n - 1))
    (w : List (Fin (n - 1))) :
    coordinateProjection n k.val (k.val + 1) (endpoint n q (k :: w)) = 0 :=
  row_zero n q k.val (by have := k.isLt; omega) _

/-- For `0 < q < 1`, if coordinate `(k, k + 1)` vanishes at the endpoint, the word is equivalent to
one beginning with `k`. -/
lemma Internal.detectable_prefix (n : ℕ) (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (w : List (Fin (n - 1))) (k : Fin (n - 1))
    (hz : coordinateProjection n k.val (k.val + 1) (endpoint n q w) = 0) :
    ∃ v : List (Fin (n - 1)), PositiveEq w (k :: v) := by
  induction hw : w.length using Nat.strong_induction_on generalizing w k with
  | ind len ih =>
    cases w with
    | nil =>
      rw [endpoint_nil, start_projection n k.val (k.val + 1) (by omega)
        (by have := k.isLt; omega)] at hz
      exact (one_ne_zero hz).elim
    | cons a w =>
      by_cases hak : a = k
      · subst k
        exact ⟨w, PositiveEq.refl _⟩
      have han : a.val + 1 < n := by have := a.isLt; omega
      have hkn : k.val + 1 < n := by have := k.isLt; omega
      have hak' : a.val ≠ k.val := fun h => hak (Fin.ext h)
      have hlen : w.length < len := by simp only [List.length_cons] at hw; omega
      have hv := endpoint_nonnegative n q hq hq' w
      have hz' := (zeroStep_formula n q hq hq' a.val k.val (k.val + 1) han
        (by omega) hkn hv).mp hz
      by_cases hadj : a.val + 1 = k.val
      · have hh : coordinateProjection n a.val (k.val + 1) (endpoint n q w) = 0 ∧
            coordinateProjection n k.val (k.val + 1) (endpoint n q w) = 0 := by
          simpa (disch := omega) [zeroStep, hadj, and_comm, ite_eq_right] using hz'
        obtain ⟨u, hu⟩ := ih w.length hlen w k hh.2 rfl
        have hz₀ := hh.1
        rw [hu.endpoint q, endpoint_cons] at hz₀
        have hu₀ := endpoint_nonnegative n q hq hq' u
        have hh₀ := (zeroStep_formula n q hq hq' k.val a.val (k.val + 1)
          hkn (by omega) (by omega) hu₀).mp hz₀
        have hzₐ : coordinateProjection n a.val k.val (endpoint n q u) = 0 := by
          have hal : a.val < k.val := by omega
          simpa only [zeroStep, hal.ne, show k.val + 1 ≠ k.val by omega,
            hal, true_and, and_true, false_and, ite_true, ite_false] using hh₀
        have hulen : u.length < len := by
          have := hu.length
          simp only [List.length_cons] at this
          omega
        have hzₐ' : coordinateProjection n a.val (a.val + 1) (endpoint n q u) = 0 := by
          simpa only [hadj] using hzₐ
        obtain ⟨v, hv'⟩ := ih u.length hulen u a hzₐ' rfl
        refine ⟨a :: k :: v, ?_⟩
        exact ((hu.cons a).trans ((hv'.cons k).cons a)).trans
          (positiveEq_adjacent a k hadj v)
      · by_cases hadj' : k.val + 1 = a.val
        · have hh : coordinateProjection n k.val a.val (endpoint n q w) = 0 ∧
              coordinateProjection n k.val (a.val + 1) (endpoint n q w) = 0 := by
            simpa (disch := omega) [zeroStep, hadj', ite_eq_right] using hz'
          have hz₁ : coordinateProjection n k.val (k.val + 1) (endpoint n q w) = 0 := by
            simpa only [hadj'] using hh.1
          obtain ⟨u, hu⟩ := ih w.length hlen w k hz₁ rfl
          have hu₀ := endpoint_nonnegative n q hq hq' u
          have hz₀ := hh.2
          rw [hu.endpoint q, endpoint_cons] at hz₀
          have hh₀ := (zeroStep_formula n q hq hq' k.val k.val (a.val + 1)
            hkn (by omega) (by omega) hu₀).mp hz₀
          have hzₐ : coordinateProjection n a.val (a.val + 1) (endpoint n q u) = 0 := by
            simpa (disch := omega) [zeroStep, hadj', ite_eq_right] using hh₀
          have hulen : u.length < len := by
            have := hu.length
            simp only [List.length_cons] at this
            omega
          obtain ⟨v, hv'⟩ := ih u.length hulen u a hzₐ rfl
          refine ⟨a :: k :: v, ?_⟩
          exact ((hu.cons a).trans ((hv'.cons k).cons a)).trans
            (positiveEq_adjacent k a hadj' v).symm
        · have hzero : coordinateProjection n k.val (k.val + 1) (endpoint n q w) = 0 := by
            simpa (disch := omega) [zeroStep, ite_eq_right] using hz'
          obtain ⟨v, hv'⟩ := ih w.length hlen w k hzero rfl
          refine ⟨a :: v, (hv'.cons a).trans ?_⟩
          rcases lt_or_gt_of_ne hak' with h | h
          · exact positiveEq_far a k (by omega) v
          · exact (positiveEq_far k a (by omega) v).symm

private def coordinateMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (v : LawrenceKrammerIndex n → R) : (LawrenceKrammerIndex n → S) := fun p => f (v p)

private lemma coordinateMap_column {R : Type*} [CommRing R] {S : Type*} [CommRing S] (f : R →+* S)
    (n : ℕ) (q t : R) (k i j : ℕ) :
    coordinateMap f (lawrenceKrammerColumn n q t k i j) =
      lawrenceKrammerColumn n (f q) (f t) k i j := by
  unfold lawrenceKrammerColumn
  split_ifs <;> funext p
  all_goals
    simp only [coordinateMap, lawrenceKrammerVector, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, map_add, map_mul, map_sub, map_pow, apply_ite f, map_one, map_zero]

private lemma generatorOperator_sum {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k : ℕ)
    (v : LawrenceKrammerIndex n → R) :
    generatorOperator n q t k v =
      ∑ p : LawrenceKrammerIndex n, v p • lawrenceKrammerColumn n q t k p.1.1.val p.1.2.val := by
  simp only [generatorOperator, Module.Basis.constr_apply_fintype,
    Pi.basisFun_equivFun, LinearEquiv.refl_apply]

private lemma coordinateMap_generator {R : Type*} [CommRing R] {S : Type*} [CommRing S] (f : R →+* S)
    (n : ℕ) (q t : R) (k : ℕ)
    (v : LawrenceKrammerIndex n → R) :
    coordinateMap f (generatorOperator n q t k v) =
      generatorOperator n (f q) (f t) k (coordinateMap f v) := by
  rw [generatorOperator_sum, generatorOperator_sum]
  ext p
  simp only [coordinateMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  exact congrFun (coordinateMap_column f n q t k r.1.1.val r.1.2.val) p

private lemma coordinateMap_word {R : Type*} [CommRing R] {S : Type*} [CommRing S] (f : R →+* S)
    (n : ℕ) (q t : R) (w : List (Fin (n - 1))) (v : LawrenceKrammerIndex n → R) :
    coordinateMap f (wordOperator n q t w v) =
      wordOperator n (f q) (f t) w (coordinateMap f v) := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    simp only [wordOperator_cons, mul_apply_eq_comp, coordinateMap_generator, ih]

private lemma representation_positive (n : ℕ) (q : ℝ) (hq : q ≠ 0)
    (w : List (Fin (n - 1))) :
    ↑(representedHom n q hq (wordValue w)) =
      wordOperator n (LaurentPolynomial.C q) (LaurentPolynomial.T 1) w := by
  induction w with
  | nil => simp only [wordValue_nil, map_one, Units.val_one]; rfl
  | cons k w ih =>
    rw [wordValue_cons, map_mul, Units.val_mul, representedHom_generator n q hq k,
      ih, wordOperator_cons]

/-- For `q ≠ 0`, positive words with the same Lawrence–Krammer matrix give the same endpoint. -/
lemma Internal.equality_endpoint (n : ℕ) (q : ℝ) (hq : q ≠ 0)
    (v w : List (Fin (n - 1)))
    (h : representedHom n q hq (wordValue v) = representedHom n q hq (wordValue w)) :
    endpoint n q v = endpoint n q w := by
  have hLaurent := congrArg Units.val h
  rw [representation_positive n q hq v, representation_positive n q hq w] at hLaurent
  let startP : (LawrenceKrammerIndex n → Polynomial ℝ) := fun _ => 1
  have hPoly : wordOperator n (Polynomial.C q) Polynomial.X v startP =
      wordOperator n (Polynomial.C q) Polynomial.X w startP := by
    funext p
    apply Polynomial.toLaurent_injective
    have hv := congrFun (coordinateMap_word Polynomial.toLaurent n (Polynomial.C q)
      Polynomial.X v startP) p
    have hw := congrFun (coordinateMap_word Polynomial.toLaurent n (Polynomial.C q)
      Polynomial.X w startP) p
    simp only [Polynomial.toLaurent_C, Polynomial.toLaurent_X] at hv hw
    change Polynomial.toLaurent _ = _ at hv hw
    rw [hv, hw, hLaurent]
  have hReal := congrArg (coordinateMap (Polynomial.evalRingHom (0 : ℝ))) hPoly
  simp only [coordinateMap_word, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X] at hReal
  have hstart : coordinateMap (Polynomial.evalRingHom (0 : ℝ)) startP = startVector n := by
    funext p
    exact map_one (Polynomial.evalRingHom (0 : ℝ))
  rw [hstart] at hReal
  exact hReal

private lemma positive_representation_injective (n : ℕ) (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (v w : List (Fin (n - 1)))
    (h : representedHom n q hq.ne' (wordValue v) = representedHom n q hq.ne' (wordValue w)) :
    wordValue v = wordValue w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons k w =>
      have hh := equality_endpoint n q hq.ne' [] (k :: w) h
      have hz := endpoint_prefix_zero n q k w
      rw [← hh, endpoint_nil, start_projection n k.val (k.val + 1) (by omega)
        (by have := k.isLt; omega)] at hz
      exact (one_ne_zero hz).elim
  | cons k v ih =>
    have hh := equality_endpoint n q hq.ne' (k :: v) w h
    have hz := endpoint_prefix_zero n q k v
    rw [hh] at hz
    obtain ⟨u, hu⟩ := detectable_prefix n q hq hq' w k hz
    rw [hu.value, wordValue_cons, wordValue_cons, map_mul, map_mul] at h
    have htail := mul_left_cancel h
    rw [hu.value, wordValue_cons, wordValue_cons, ih u htail]

/-- The generator with the given index, or the trivial braid out of range. -/
@[expose] def Internal.standardGenerator (n k : ℕ) : Braid n :=
  if h : k < n - 1 then PresentedGroup.of (⟨k, h⟩ : Fin (n - 1)) else 1

/-- In range, the indexed generator is the presented one. -/
lemma Internal.standardGenerator_of {n : ℕ} (k : Fin (n - 1)) :
    standardGenerator n k.val = PresentedGroup.of k := by
  simp only [standardGenerator, dite_eq_left k.isLt]

private lemma standardGenerator_adjacent (n k : ℕ) (hk : k + 1 < n - 1) :
    standardGenerator n k * standardGenerator n (k + 1) * standardGenerator n k =
      standardGenerator n (k + 1) * standardGenerator n k * standardGenerator n (k + 1) := by
  have h₀ : k < n - 1 := by omega
  simpa only [standardGenerator, dite_eq_left h₀, dite_eq_left hk] using
    braid_adjacent (⟨k, h₀⟩ : Fin (n - 1)) ⟨k + 1, hk⟩ rfl

private lemma standardGenerator_far (n k l : ℕ) (hkl : k + 1 < l) (hl : l < n - 1) :
    Commute (standardGenerator n k) (standardGenerator n l) := by
  have hk : k < n - 1 := by omega
  change standardGenerator n k * standardGenerator n l = _
  simpa only [standardGenerator, dite_eq_left hk, dite_eq_left hl] using
    braid_far (⟨k, hk⟩ : Fin (n - 1)) ⟨l, hl⟩ hkl

/-- The product of the first generators in increasing order. -/
@[expose] def Internal.ascending (n : ℕ) : ℕ → Braid n
  | 0 => 1
  | m + 1 => ascending n m * standardGenerator n m

/-- The product of the first generators in decreasing order. -/
@[expose] def Internal.descending (n : ℕ) : ℕ → Braid n
  | 0 => 1
  | m + 1 => standardGenerator n m * descending n m

/-- The half twist on the first `m + 1` strands for `m < n`, extended recursively with out-of-range
generators equal to `1`. -/
@[expose] def Internal.halfTwist (n : ℕ) : ℕ → Braid n
  | 0 => 1
  | m + 1 => halfTwist n m * descending n (m + 1)

private lemma ascending_far (n m l : ℕ) (hml : m < l) (hl : l < n - 1) :
    Commute (ascending n m) (standardGenerator n l) := by
  induction m with
  | zero => exact Commute.one_left _
  | succ m ih =>
    exact (ih (by omega)).mul_left (standardGenerator_far n m l (by omega) hl)

private lemma descending_far (n m l : ℕ) (hml : m < l) (hl : l < n - 1) :
    Commute (descending n m) (standardGenerator n l) := by
  induction m with
  | zero => exact Commute.one_left _
  | succ m ih =>
    exact (standardGenerator_far n m l (by omega) hl).mul_left (ih (by omega))

private lemma halfTwist_far (n m l : ℕ) (hml : m < l) (hl : l < n - 1) :
    Commute (halfTwist n m) (standardGenerator n l) := by
  induction m with
  | zero => exact Commute.one_left _
  | succ m ih =>
    exact (ih (by omega)).mul_left (descending_far n (m + 1) l hml hl)

private lemma triangle_identity (n m : ℕ) (hm : m < n - 1) :
    halfTwist n m * descending n (m + 1) = ascending n (m + 1) * halfTwist n m := by
  induction m with
  | zero => simp [halfTwist, descending, ascending]
  | succ m ih =>
    have ih' := ih (by omega)
    calc
      halfTwist n (m + 1) * descending n (m + 1 + 1) =
          ascending n (m + 1) * halfTwist n m *
            (standardGenerator n (m + 1) * descending n (m + 1)) := by
              rw [halfTwist, ih']
              rfl
      _ = (ascending n (m + 1) * standardGenerator n (m + 1)) *
            (halfTwist n m * descending n (m + 1)) := by
              have hc := (halfTwist_far n m (m + 1) (by omega) (by omega)).eq
              calc
                _ = ascending n (m + 1) *
                    ((halfTwist n m * standardGenerator n (m + 1)) * descending n (m + 1)) := by
                      simp only [mul_assoc]
                _ = _ := by rw [hc]; simp only [mul_assoc]
      _ = ascending n (m + 1 + 1) * halfTwist n (m + 1) := rfl

/-- For `m < n - 1`, the next half twist is the ascending product times the current half twist. -/
lemma Internal.halfTwist_ascending (n m : ℕ) (hm : m < n - 1) :
    halfTwist n (m + 1) = ascending n (m + 1) * halfTwist n m :=
  triangle_identity n m hm

private lemma descending_shift (n m i : ℕ) (hi : i < m) (hm : m < n - 1) :
    descending n (m + 1) * standardGenerator n (i + 1) =
      standardGenerator n i * descending n (m + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases him : i = m
    · subst i
      rw [descending, descending]
      have hfar := (descending_far n m (m + 1) (by omega) hm).eq
      have hbraid := standardGenerator_adjacent n m hm
      calc
        _ = (standardGenerator n (m + 1) * standardGenerator n m * standardGenerator n (m + 1)) *
              descending n m := by
                calc
                  _ = (standardGenerator n (m + 1) * standardGenerator n m) *
                      (descending n m * standardGenerator n (m + 1)) := by simp only [mul_assoc]
                  _ = _ := by rw [hfar]; simp only [mul_assoc]
        _ = _ := by rw [← hbraid]; simp only [mul_assoc]
    · have him' : i < m := by omega
      rw [descending, mul_assoc, ih him' (by omega), ← mul_assoc,
        ← (standardGenerator_far n i (m + 1) (by omega) hm).eq, mul_assoc]

private lemma ascending_shift (n m i : ℕ) (hi : i < m) (hm : m < n - 1) :
    ascending n (m + 1) * standardGenerator n i =
      standardGenerator n (i + 1) * ascending n (m + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases him : i = m
    · subst i
      rw [ascending, ascending]
      have hfar := (ascending_far n m (m + 1) (by omega) hm).eq
      have hbraid := standardGenerator_adjacent n m hm
      calc
        _ = ascending n m *
              (standardGenerator n m * standardGenerator n (m + 1) * standardGenerator n m) := by
                simp only [mul_assoc]
        _ = ascending n m *
              (standardGenerator n (m + 1) * standardGenerator n m * standardGenerator n (m + 1)) := by
                rw [hbraid]
        _ = _ := by rw [← mul_assoc, ← mul_assoc, hfar]; simp only [mul_assoc]
    · have him' : i < m := by omega
      calc
        _ = (ascending n (m + 1) * standardGenerator n i) * standardGenerator n (m + 1) := by
          rw [ascending, mul_assoc,
            ← (standardGenerator_far n i (m + 1) (by omega) hm).eq, ← mul_assoc]
        _ = _ := by rw [ih him' (by omega), mul_assoc]; rfl

/-- For `i < m ≤ n - 1`, the half twist on the first `m + 1` strands intertwines generators `i` and
`m - 1 - i`. -/
lemma Internal.halfTwist_reverse (n m i : ℕ) (hi : i < m) (hm : m ≤ n - 1) :
    halfTwist n m * standardGenerator n i =
      standardGenerator n (m - 1 - i) * halfTwist n m := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    by_cases him : i < m
    · rw [halfTwist_ascending n m (by omega), mul_assoc, ih i him (by omega), ← mul_assoc]
      have hs := ascending_shift n m (m - 1 - i) (by omega) (by omega)
      rw [hs, mul_assoc]
      congr 1
      congr 1
      omega
    · have him' : i = m := by omega
      subst i
      cases m with
      | zero => simp [halfTwist, descending]
      | succ m =>
        rw [halfTwist, mul_assoc, descending_shift n (m + 1) m (by omega) (by omega),
          ← mul_assoc, ih m (by omega) (by omega), mul_assoc]
        congr 1
        congr 1
        omega

private lemma halfTwist_square_commutes (n m i : ℕ) (hi : i < m) (hm : m ≤ n - 1) :
    Commute (halfTwist n m ^ 2) (standardGenerator n i) := by
  have hr : m - 1 - i < m := by omega
  have hrr : m - 1 - (m - 1 - i) = i := by omega
  change halfTwist n m ^ 2 * standardGenerator n i = _
  rw [pow_two, mul_assoc, halfTwist_reverse n m i hi hm, ← mul_assoc,
    halfTwist_reverse n m (m - 1 - i) hr hm, hrr, mul_assoc]

/-- The braid is spelled by a positive word. -/
@[expose] def Internal.PositiveBraid {n : ℕ} (g : Braid n) : Prop :=
  ∃ w : List (Fin (n - 1)), wordValue w = g

/-- The trivial braid is positive. -/
lemma Internal.positive_one (n : ℕ) : PositiveBraid (1 : Braid n) := ⟨[], rfl⟩

/-- Every generator is positive. -/
lemma Internal.positive_generator {n : ℕ} (k : Fin (n - 1)) :
    PositiveBraid (PresentedGroup.of k : Braid n) :=
  ⟨[k], by simp [wordValue]⟩

/-- Products of positive braids are positive. -/
lemma Internal.PositiveBraid.mul {n : ℕ} {g h : Braid n} (hg : PositiveBraid g)
    (hh : PositiveBraid h) : PositiveBraid (g * h) := by
  obtain ⟨v, rfl⟩ := hg
  obtain ⟨w, rfl⟩ := hh
  exact ⟨v ++ w, wordValue_append v w⟩

/-- Natural powers of positive braids are positive. -/
lemma Internal.PositiveBraid.pow {n : ℕ} {g : Braid n} (hg : PositiveBraid g) (m : ℕ) :
    PositiveBraid (g ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using positive_one n
  | succ m ih => simpa only [pow_succ] using ih.mul hg

/-- Every indexed generator is positive. -/
lemma Internal.positive_standardGenerator (n k : ℕ) : PositiveBraid (standardGenerator n k) := by
  unfold standardGenerator
  split_ifs
  · exact positive_generator _
  · exact positive_one n

private lemma positive_ascending (n m : ℕ) : PositiveBraid (ascending n m) := by
  induction m with
  | zero => exact positive_one n
  | succ m ih => exact ih.mul (positive_standardGenerator n m)

private lemma positive_descending (n m : ℕ) : PositiveBraid (descending n m) := by
  induction m with
  | zero => exact positive_one n
  | succ m ih => exact (positive_standardGenerator n m).mul ih

/-- Half twists are positive. -/
lemma Internal.positive_halfTwist (n m : ℕ) : PositiveBraid (halfTwist n m) := by
  induction m with
  | zero => exact positive_one n
  | succ m ih => exact ih.mul (positive_descending n (m + 1))

private lemma halfTwist_right_divisor (n m i : ℕ) (hi : i < m) (hm : m ≤ n - 1) :
    ∃ g : Braid n, PositiveBraid g ∧ halfTwist n m = g * standardGenerator n i := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    by_cases him : i < m
    · obtain ⟨g, hg, he⟩ := ih i him (by omega)
      refine ⟨ascending n (m + 1) * g, (positive_ascending n (m + 1)).mul hg, ?_⟩
      rw [halfTwist_ascending n m (by omega), he, mul_assoc]
    · have him' : i = m := by omega
      subst i
      cases m with
      | zero =>
        refine ⟨1, positive_one n, ?_⟩
        simp [halfTwist, descending]
      | succ m =>
        obtain ⟨g, hg, he⟩ := ih m (by omega) (by omega)
        refine ⟨g * descending n (m + 1 + 1), hg.mul (positive_descending n _), ?_⟩
        rw [halfTwist, he, mul_assoc,
          ← descending_shift n (m + 1) m (by omega) (by omega), ← mul_assoc]

/-- The full twist. -/
@[expose] def Internal.centralTwist (n : ℕ) : Braid n := halfTwist n (n - 1) ^ 2

/-- The full twist is positive. -/
lemma Internal.centralTwist_positive (n : ℕ) : PositiveBraid (centralTwist n) :=
  (positive_halfTwist n (n - 1)).pow 2

private lemma centralTwist_commutes_generator (n : ℕ) (k : Fin (n - 1)) :
    Commute (centralTwist n) (PresentedGroup.of k) := by
  rw [← standardGenerator_of k]
  exact halfTwist_square_commutes n (n - 1) k.val k.isLt le_rfl

/-- The full twist is central. -/
lemma Internal.centralTwist_commutes (n : ℕ) (g : Braid n) : Commute (centralTwist n) g := by
  induction g using PresentedGroup.induction_on with
  | H g =>
    induction g using FreeGroup.induction_on with
    | one => simpa only [map_one] using Commute.one_right (centralTwist n)
    | of k => exact centralTwist_commutes_generator n k
    | inv_of k hk =>
      rw [map_inv]
      exact (Commute.inv_right_iff).mpr hk
    | mul g h hg hh =>
      rw [map_mul]
      exact hg.mul_right hh

/-- The full twist stays positive after removing one generator. -/
lemma Internal.centralTwist_inv_generator_positive (n : ℕ) (k : Fin (n - 1)) :
    PositiveBraid (centralTwist n * (PresentedGroup.of k)⁻¹) := by
  obtain ⟨g, hg, he⟩ := halfTwist_right_divisor n (n - 1) k.val k.isLt le_rfl
  have he' : centralTwist n * (PresentedGroup.of k)⁻¹ = halfTwist n (n - 1) * g := by
    rw [centralTwist, pow_two, mul_assoc, he, standardGenerator_of,
      mul_inv_cancel_right]
  rw [he']
  exact (positive_halfTwist n _).mul hg

/-- Every braid is a positive braid divided by a power of the full twist. -/
lemma Internal.fraction_form (n : ℕ) (g : Braid n) :
    ∃ (m : ℕ) (p : Braid n), PositiveBraid p ∧ g = (centralTwist n ^ m)⁻¹ * p := by
  induction g using PresentedGroup.induction_on with
  | H g =>
    induction g using FreeGroup.induction_on with
    | one =>
      refine ⟨0, 1, positive_one n, ?_⟩
      simp only [map_one, pow_zero, inv_one, one_mul]
    | of k =>
      refine ⟨0, PresentedGroup.of k, positive_generator k, ?_⟩
      simp only [pow_zero, inv_one, one_mul]
      rfl
    | inv_of k hk =>
      refine ⟨1, centralTwist n * (PresentedGroup.of k)⁻¹,
        centralTwist_inv_generator_positive n k, ?_⟩
      simp only [map_inv, pow_one, inv_mul_cancel_left]
      rfl
    | mul g h hg hh =>
      obtain ⟨a, p, hp, he⟩ := hg
      obtain ⟨b, r, hr, hf⟩ := hh
      refine ⟨a + b, p * r, hp.mul hr, ?_⟩
      rw [map_mul, he, hf, pow_add]
      have hc : Commute p (centralTwist n ^ b)⁻¹ :=
        (Commute.inv_right_iff).mpr ((centralTwist_commutes n p).pow_left b).symm
      have hab : Commute (centralTwist n ^ a) (centralTwist n ^ b) :=
        Commute.pow_pow_self _ _ _
      calc
        _ = ((centralTwist n ^ a)⁻¹ * (centralTwist n ^ b)⁻¹) * (p * r) := by
          calc
            _ = (centralTwist n ^ a)⁻¹ * ((p * (centralTwist n ^ b)⁻¹) * r) := by
              simp only [mul_assoc]
            _ = _ := by rw [hc.eq]; simp only [mul_assoc]
        _ = _ := by rw [hab.eq, mul_inv_rev]

private lemma representation_kernel (n : ℕ) (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (g : Braid n) (hg : representedHom n q hq.ne' g = 1) : g = 1 := by
  obtain ⟨m, p, hp, he⟩ := fraction_form n g
  obtain ⟨v, hv⟩ := hp
  obtain ⟨w, hw⟩ := (centralTwist_positive n).pow m
  have heq : representedHom n q hq.ne' (wordValue v) =
      representedHom n q hq.ne' (wordValue w) := by
    rw [hv, hw]
    rw [he, map_mul, map_inv] at hg
    exact (eq_of_inv_mul_eq_one hg).symm
  have hval := positive_representation_injective n q hq hq' v w heq
  rw [hv, hw] at hval
  rw [he, hval, inv_mul_cancel]

private theorem representedHom_injective (n : ℕ) (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    Function.Injective (representedHom n q hq.ne') := by
  intro g h he
  have hk : representedHom n q hq.ne' (g * h⁻¹) = 1 := by
    rw [map_mul, map_inv, he, mul_inv_cancel]
  exact eq_of_mul_inv_eq_one (representation_kernel n q hq hq' (g * h⁻¹) hk)

/-- Krammer's Theorem 4.6. The Laurent representation is faithful for real `0 < q < 1`. -/
theorem lawrenceKrammerRep_injective (n : ℕ) (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    Function.Injective (lawrenceKrammerRep n q hq.ne') :=
  representedHom_injective n q hq hq'

private def laurentToRatFunc : LaurentPolynomial ℝ →+* RatFunc ℝ :=
  LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

private lemma laurentToRatFunc_injective : Function.Injective laurentToRatFunc := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (Polynomial.X : Polynomial ℝ))]
  intro x y
  simp only [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_inj,
    laurentToRatFunc, LaurentPolynomial.eval₂_toLaurent]
  change x = y ↔ Polynomial.aeval (RatFunc.X : RatFunc ℝ) x = Polynomial.aeval RatFunc.X y
  simp only [RatFunc.aeval_X_left_eq_algebraMap, (RatFunc.algebraMap_injective ℝ).eq_iff]

private def laurentMatrices (n : ℕ) :
    (Module.End (LaurentPolynomial ℝ) (LawrenceKrammerIndex n → LaurentPolynomial ℝ))ˣ ≃*
      Matrix.GeneralLinearGroup (LawrenceKrammerIndex n) (LaurentPolynomial ℝ) :=
  Units.mapEquiv (LinearMap.toMatrixAlgEquiv (Pi.basisFun _ _)).toRingEquiv.toMulEquiv

/-- The Lawrence–Krammer representation as invertible matrices over the real rational
function field. The Laurent variable is sent to the rational function indeterminate. -/
def lawrenceKrammerMatrix (n : ℕ) (q : ℝ) (hq : q ≠ 0) :
    (CoxeterMatrix.A (n - 1)).ArtinGroup →* Matrix.GeneralLinearGroup (LawrenceKrammerIndex n) (RatFunc ℝ) :=
  (Matrix.GeneralLinearGroup.map laurentToRatFunc).comp
    ((laurentMatrices n).toMonoidHom.comp (lawrenceKrammerRep n q hq))

/-- The entry at row `i` and column `j` of the matrix of the generator `σ_(k+1)`. -/
theorem lawrenceKrammerMatrix_of_apply (n : ℕ) (q : ℝ) (hq : q ≠ 0) (k : Fin (n - 1))
    (i j : LawrenceKrammerIndex n) :
    (lawrenceKrammerMatrix n q hq (of (CoxeterMatrix.A (n - 1)) k)).val i j =
      lawrenceKrammerColumn n (RatFunc.C q) RatFunc.X k.val j.1.1.val j.1.2.val i := by
  change laurentToRatFunc (LinearMap.toMatrixAlgEquiv (Pi.basisFun _ _)
    (lawrenceKrammerRep n q hq (of (CoxeterMatrix.A (n - 1)) k)).val i j) = _
  rw [LinearMap.toMatrixAlgEquiv_apply, lawrenceKrammerRep_of_basis, Pi.basisFun_repr]
  have h := congrFun (coordinateMap_column laurentToRatFunc n (LaurentPolynomial.C q)
    (LaurentPolynomial.T 1) k.val j.1.1.val j.1.2.val) i
  simpa [coordinateMap, laurentToRatFunc, LaurentPolynomial.eval₂_T_n (n := 1)] using h

/-- The Lawrence–Krammer matrices give a faithful representation for real `0 < q < 1`. -/
theorem lawrenceKrammerMatrix_injective (n : ℕ) (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    Function.Injective (lawrenceKrammerMatrix n q hq.ne') := by
  have hmap : Function.Injective
      (Matrix.GeneralLinearGroup.map (n := LawrenceKrammerIndex n) laurentToRatFunc) :=
    Units.map_injective (fun A B h => by
      apply Matrix.ext
      intro i j
      exact laurentToRatFunc_injective (congrFun (congrFun h i) j))
  exact hmap.comp ((laurentMatrices n).injective.comp (lawrenceKrammerRep_injective n q hq hq'))

/-- There are `n.choose 2` basis vectors in the Lawrence–Krammer representation. -/
theorem card_lawrenceKrammerIndex (n : ℕ) :
    Fintype.card (LawrenceKrammerIndex n) = n.choose 2 := by
  rw [Fintype.card_subtype]
  simpa using Fintype.card_product_filter_lt (α := Fin n)

/-- The `n`-strand braid group embeds in the general linear group of degree
`n.choose 2` over the real rational function field. -/
theorem braidGroup_isLinear (n : ℕ) :
    ∃ f : (CoxeterMatrix.A (n - 1)).ArtinGroup →* Matrix.GeneralLinearGroup (Fin (n.choose 2)) (RatFunc ℝ),
      Function.Injective f := by
  have hq : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  have hq' : (1 / 2 : ℝ) < 1 := half_lt_self zero_lt_one
  let reindex := Matrix.GeneralLinearGroup.reindex (R := RatFunc ℝ)
    (Fintype.equivFinOfCardEq (card_lawrenceKrammerIndex n))
  exact ⟨reindex.toMonoidHom.comp (lawrenceKrammerMatrix n (1 / 2) hq.ne'),
    reindex.injective.comp (lawrenceKrammerMatrix_injective n (1 / 2) hq hq')⟩

end CoxeterMatrix.ArtinGroup

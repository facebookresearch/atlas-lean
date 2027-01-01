/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ArtinGroup
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The Lawrence–Krammer representation

Daan Krammer, *Braid groups are linear*, arXiv:math/0405198v1,
Section 3, p.139. The real-Laurent specialization is in Section 4, p.142.
This file constructs the prescribed generator matrices and verifies their relations.
The generator formulas and relation proofs are adapted from the formalization of
Krammer's theorem in `FormalizedPapers`.
-/

public section

noncomputable section

namespace CoxeterMatrix.ArtinGroup

local notation "Braid" n:arg => CoxeterMatrix.ArtinGroup (CoxeterMatrix.A (n - 1))

/-- The increasing pairs labeling all reflections of the symmetric group on `n` strands. -/
abbrev LawrenceKrammerIndex (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The standard vector at `(i, j)`. Invalid labels give the zero vector. -/
@[expose] def lawrenceKrammerVector {R : Type*} [CommRing R] (n i j : ℕ) : LawrenceKrammerIndex n → R :=
  fun p => if p.1.1.val = i ∧ p.1.2.val = j then 1 else 0

/-- The column indexed by `(i, j)` of the left action of the generator `σ_(k+1)`
in the increasing-pair basis. Indices are zero-based. -/
@[expose] def lawrenceKrammerColumn {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k i j : ℕ) :
    LawrenceKrammerIndex n → R :=
  if i = k ∧ j = k + 1 then
    (t * q ^ 2) • lawrenceKrammerVector n k (k + 1)
  else if j = k then
    (1 - q) • lawrenceKrammerVector n i k + q • lawrenceKrammerVector n i (k + 1)
  else if j = k + 1 ∧ i < k then
    lawrenceKrammerVector n i k + (t * q ^ (k - i + 1) * (q - 1)) •
      lawrenceKrammerVector n k (k + 1)
  else if i = k then
    (t * q * (q - 1)) • lawrenceKrammerVector n k (k + 1) +
      q • lawrenceKrammerVector n (k + 1) j
  else if i = k + 1 then
    lawrenceKrammerVector n k j + (1 - q) • lawrenceKrammerVector n (k + 1) j
  else if i < k ∧ k + 1 < j then
    lawrenceKrammerVector n i j + (t * q ^ (k - i) * (q - 1) ^ 2) •
      lawrenceKrammerVector n k (k + 1)
  else lawrenceKrammerVector n i j

/-- The linear extension of the prescribed generator columns. -/
@[expose] def Internal.generatorOperator {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k : ℕ) :
    Module.End R (LawrenceKrammerIndex n → R) :=
  (Pi.basisFun R (LawrenceKrammerIndex n)).constr R
    (fun p => lawrenceKrammerColumn n q t k p.1.1.val p.1.2.val)

open Internal

/-- A valid coordinate vector is the corresponding standard basis vector. -/
private lemma coordinate_basis {R : Type*} [CommRing R] (n : ℕ) (p : LawrenceKrammerIndex n) :
    lawrenceKrammerVector (R := R) n p.1.1.val p.1.2.val = Pi.basisFun R (LawrenceKrammerIndex n) p := by
  ext r
  simp only [lawrenceKrammerVector, Pi.basisFun_apply, Pi.single_apply]
  have h : r.1.1.val = p.1.1.val ∧ r.1.2.val = p.1.2.val ↔ p = r := by
    constructor
    · rintro ⟨h₁, h₂⟩
      apply Subtype.ext
      exact Prod.ext (Fin.ext h₁.symm) (Fin.ext h₂.symm)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  by_cases e : p = r
  · subst r
    simp
  · have e' : ¬(r.1.1.val = p.1.1.val ∧ r.1.2.val = p.1.2.val) :=
      fun he => e (h.mp he)
    simp only [ite_eq_right e', ite_eq_right (Ne.symm e)]

/-- The generator operator has exactly the prescribed column on each valid basis vector. -/
private lemma generator_on_coordinate {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k i j : ℕ)
    (hij : i < j) (hjn : j < n) :
    generatorOperator n q t k (lawrenceKrammerVector n i j) = lawrenceKrammerColumn n q t k i j := by
  let p : LawrenceKrammerIndex n := ⟨(⟨i, hij.trans hjn⟩, ⟨j, hjn⟩), hij⟩
  have hp := coordinate_basis (R := R) n p
  change lawrenceKrammerVector n i j = _ at hp
  rw [hp]
  exact (Pi.basisFun R (LawrenceKrammerIndex n)).constr_basis R _ p

private lemma generator_adj {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k : ℕ) (hk : k + 1 < n) :
    generatorOperator n q t k (lawrenceKrammerVector n k (k + 1)) =
      (t * q ^ 2) • lawrenceKrammerVector n k (k + 1) := by
  rw [generator_on_coordinate n q t k k (k + 1) (by omega) hk]
  simp [lawrenceKrammerColumn]

private lemma generator_left₁ {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k i : ℕ) (hi : i < k) (hk : k + 1 < n) :
    generatorOperator n q t k (lawrenceKrammerVector n i k) =
      (1 - q) • lawrenceKrammerVector n i k + q • lawrenceKrammerVector n i (k + 1) := by
  rw [generator_on_coordinate n q t k i k hi (by omega)]
  simp [lawrenceKrammerColumn, hi.ne]

private lemma generator_left₂ {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k i : ℕ) (hi : i < k) (hk : k + 1 < n) :
    generatorOperator n q t k (lawrenceKrammerVector n i (k + 1)) =
      lawrenceKrammerVector n i k + (t * q ^ (k - i + 1) * (q - 1)) •
        lawrenceKrammerVector n k (k + 1) := by
  rw [generator_on_coordinate n q t k i (k + 1) (by omega) hk]
  simp [lawrenceKrammerColumn, hi.ne, hi]

private lemma generator_right₁ {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k j : ℕ) (hj : k + 1 < j) (hjn : j < n) :
    generatorOperator n q t k (lawrenceKrammerVector n k j) =
      (t * q * (q - 1)) • lawrenceKrammerVector n k (k + 1) +
        q • lawrenceKrammerVector n (k + 1) j := by
  rw [generator_on_coordinate n q t k k j (by omega) hjn]
  simp [lawrenceKrammerColumn, hj.ne', show j ≠ k by omega]

private lemma generator_right₂ {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k j : ℕ) (hj : k + 1 < j) (hjn : j < n) :
    generatorOperator n q t k (lawrenceKrammerVector n (k + 1) j) =
      lawrenceKrammerVector n k j + (1 - q) • lawrenceKrammerVector n (k + 1) j := by
  rw [generator_on_coordinate n q t k (k + 1) j hj hjn]
  simp [lawrenceKrammerColumn, hj.ne', show j ≠ k by omega]

private lemma generator_cross {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k i j : ℕ)
    (hi : i < k) (hj : k + 1 < j) (hjn : j < n) :
    generatorOperator n q t k (lawrenceKrammerVector n i j) =
      lawrenceKrammerVector n i j + (t * q ^ (k - i) * (q - 1) ^ 2) •
        lawrenceKrammerVector n k (k + 1) := by
  rw [generator_on_coordinate n q t k i j (by omega) hjn]
  simp [lawrenceKrammerColumn, hi.ne, hi, hj, hj.ne',
    show j ≠ k by omega, show i ≠ k + 1 by omega]

private lemma generator_outside {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k i j : ℕ)
    (hij : i < j) (hjn : j < n) (h : j < k ∨ k + 1 < i) :
    generatorOperator n q t k (lawrenceKrammerVector n i j) = lawrenceKrammerVector n i j := by
  rw [generator_on_coordinate n q t k i j hij hjn]
  have h₁ : i ≠ k := by omega
  have h₂ : j ≠ k := by omega
  have h₃ : j ≠ k + 1 := by omega
  have h₄ : i ≠ k + 1 := by omega
  have h₅ : ¬(i < k ∧ k + 1 < j) := by omega
  simp [lawrenceKrammerColumn, h₁, h₂, h₃, h₄, h₅]

private lemma basis_span {R : Type*} [CommRing R] (n : ℕ) (P : Submodule R (LawrenceKrammerIndex n → R))
    (h : ∀ i j, i < j → j < n → lawrenceKrammerVector n i j ∈ P) : P = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun R (LawrenceKrammerIndex n)).span_eq]
  apply Submodule.span_le.mpr
  rintro v ⟨p, rfl⟩
  rw [← coordinate_basis]
  exact h p.1.1.val p.1.2.val p.2 p.1.2.isLt

private lemma generator_isUnit {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k : ℕ) (hk : k + 1 < n)
    (hq : IsUnit q) (ht : IsUnit t) : IsUnit (generatorOperator n q t k) := by
  let g := generatorOperator n q t k
  have ha : IsUnit (t * q ^ 2) := ht.mul (hq.pow 2)
  have hD : lawrenceKrammerVector (R := R) n k (k + 1) ∈ LinearMap.range g := by
    refine ⟨(↑ha.unit⁻¹ : R) • lawrenceKrammerVector n k (k + 1), ?_⟩
    rw [map_smul, generator_adj n q t k hk, smul_smul]
    rw [show (↑ha.unit⁻¹ : R) * (t * q ^ 2) = 1 from
      by simpa only [ha.unit_spec] using Units.inv_mul ha.unit, one_smul]
  have hleft : ∀ i, i < k →
      lawrenceKrammerVector (R := R) n i k ∈ LinearMap.range g ∧
      lawrenceKrammerVector (R := R) n i (k + 1) ∈ LinearMap.range g := by
    intro i hi
    have hv : g (lawrenceKrammerVector n i (k + 1)) ∈ LinearMap.range g :=
      LinearMap.mem_range_self g _
    rw [generator_left₂ n q t k i hi hk] at hv
    have hu : lawrenceKrammerVector (R := R) n i k ∈ LinearMap.range g := by
      have h := (LinearMap.range g).sub_mem hv
        ((LinearMap.range g).smul_mem (t * q ^ (k - i + 1) * (q - 1)) hD)
      simpa only [add_sub_cancel_right] using h
    refine ⟨hu, ?_⟩
    have hv' : g (lawrenceKrammerVector n i k) ∈ LinearMap.range g :=
      LinearMap.mem_range_self g _
    rw [generator_left₁ n q t k i hi hk] at hv'
    have h := (LinearMap.range g).sub_mem hv'
      ((LinearMap.range g).smul_mem (1 - q) hu)
    simp only [add_sub_cancel_left] at h
    have h' := (LinearMap.range g).smul_mem (↑hq.unit⁻¹ : R) h
    rw [smul_smul, show (↑hq.unit⁻¹ : R) * q = 1 from
      by simpa only [hq.unit_spec] using Units.inv_mul hq.unit, one_smul] at h'
    exact h'
  have hright : ∀ j, k + 1 < j → j < n →
      lawrenceKrammerVector (R := R) n k j ∈ LinearMap.range g ∧
      lawrenceKrammerVector (R := R) n (k + 1) j ∈ LinearMap.range g := by
    intro j hj hjn
    have hu : g (lawrenceKrammerVector n k j) ∈ LinearMap.range g :=
      LinearMap.mem_range_self g _
    rw [generator_right₁ n q t k j hj hjn] at hu
    have hv : lawrenceKrammerVector (R := R) n (k + 1) j ∈ LinearMap.range g := by
      have h := (LinearMap.range g).sub_mem hu
        ((LinearMap.range g).smul_mem (t * q * (q - 1)) hD)
      simp only [add_sub_cancel_left] at h
      have h' := (LinearMap.range g).smul_mem (↑hq.unit⁻¹ : R) h
      rw [smul_smul, show (↑hq.unit⁻¹ : R) * q = 1 from
        by simpa only [hq.unit_spec] using Units.inv_mul hq.unit, one_smul] at h'
      exact h'
    refine ⟨?_, hv⟩
    have hu' : g (lawrenceKrammerVector n (k + 1) j) ∈ LinearMap.range g :=
      LinearMap.mem_range_self g _
    rw [generator_right₂ n q t k j hj hjn] at hu'
    have h := (LinearMap.range g).sub_mem hu'
      ((LinearMap.range g).smul_mem (1 - q) hv)
    simpa only [add_sub_cancel_right] using h
  have hrange : LinearMap.range g = ⊤ := by
    apply basis_span
    intro i j hij hjn
    by_cases h₁ : i = k ∧ j = k + 1
    · rcases h₁ with ⟨rfl, rfl⟩
      exact hD
    by_cases h₂ : j = k
    · subst j
      exact (hleft i hij).1
    by_cases h₃ : j = k + 1 ∧ i < k
    · rcases h₃ with ⟨rfl, hi⟩
      exact (hleft i hi).2
    by_cases h₄ : i = k
    · subst i
      exact (hright j (by omega) hjn).1
    by_cases h₅ : i = k + 1
    · subst i
      exact (hright j hij hjn).2
    by_cases h₆ : i < k ∧ k + 1 < j
    · have hv : g (lawrenceKrammerVector n i j) ∈ LinearMap.range g :=
        LinearMap.mem_range_self g _
      rw [generator_cross n q t k i j h₆.1 h₆.2 hjn] at hv
      have h := (LinearMap.range g).sub_mem hv
        ((LinearMap.range g).smul_mem (t * q ^ (k - i) * (q - 1) ^ 2) hD)
      simpa only [add_sub_cancel_right] using h
    · have hv : g (lawrenceKrammerVector n i j) ∈ LinearMap.range g :=
        LinearMap.mem_range_self g _
      rw [generator_outside n q t k i j hij hjn (by omega)] at hv
      exact hv
  have hsurj : Function.Surjective g := LinearMap.range_eq_top.mp hrange
  obtain ⟨f, hf⟩ := Module.projective_lifting_property g LinearMap.id hsurj
  exact IsUnit.of_mul_eq_one f hf

private lemma adjacent_index_cases (i k : ℕ) :
    i < k ∨ i = k ∨ i = k + 1 ∨ i = k + 2 ∨ k + 2 < i := by
  omega

private lemma far_index_cases (i k l : ℕ) :
    i < k ∨ i = k ∨ i = k + 1 ∨ (k + 1 < i ∧ i < l) ∨
      i = l ∨ i = l + 1 ∨ l + 1 < i := by
  omega

private lemma generator_braid_coordinate {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k i j : ℕ)
    (hk : k + 2 < n) (hij : i < j) (hjn : j < n) :
    generatorOperator n q t k
        (generatorOperator n q t (k + 1)
          (generatorOperator n q t k (lawrenceKrammerVector n i j))) =
      generatorOperator n q t (k + 1)
        (generatorOperator n q t k
          (generatorOperator n q t (k + 1) (lawrenceKrammerVector n i j))) := by
  have hexp₁ : ∀ a, a ≤ k → k + 1 - a = (k - a) + 1 := by omega
  rcases adjacent_index_cases i k with hi | hi | hi | hi | hi <;>
    rcases adjacent_index_cases j k with hj | hj | hj | hj | hj <;>
    try omega
  all_goals
    simp (disch := omega) only [hi, hj, generator_on_coordinate, lawrenceKrammerColumn,
      map_add, map_smul, ite_eq_left, ite_eq_right, hexp₁, pow_succ,
      Nat.add_assoc, Nat.reduceAdd, Nat.sub_self, true_and, and_true, ite_true]
  all_goals module

/-- The prescribed operators satisfy the adjacent Artin relation. -/
private lemma generator_braid {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k : ℕ) (hk : k + 2 < n) :
    generatorOperator n q t k * generatorOperator n q t (k + 1) *
        generatorOperator n q t k =
      generatorOperator n q t (k + 1) * generatorOperator n q t k *
        generatorOperator n q t (k + 1) := by
  apply (Pi.basisFun R (LawrenceKrammerIndex n)).ext
  intro p
  rw [← coordinate_basis]
  exact generator_braid_coordinate n q t k p.1.1.val p.1.2.val hk p.2 p.1.2.isLt

private lemma generator_commute_coordinate {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k l i j : ℕ)
    (hkl : k + 1 < l) (hl : l + 1 < n) (hij : i < j) (hjn : j < n) :
    generatorOperator n q t k (generatorOperator n q t l (lawrenceKrammerVector n i j)) =
      generatorOperator n q t l (generatorOperator n q t k (lawrenceKrammerVector n i j)) := by
  have he : l - k = (l - (k + 1)) + 1 := by omega
  rcases far_index_cases i k l with hi | hi | hi | hi | hi | hi | hi <;>
    rcases far_index_cases j k l with hj | hj | hj | hj | hj | hj | hj <;>
    try omega
  all_goals
    simp (disch := omega) only [hi, hj, generator_on_coordinate, lawrenceKrammerColumn,
      map_add, map_smul, ite_eq_left, ite_eq_right,
      true_and, and_true, ite_true, he, pow_succ]
  all_goals module

/-- The prescribed operators commute at distant generator indices. -/
private lemma generator_commute {R : Type*} [CommRing R] (n : ℕ) (q t : R) (k l : ℕ)
    (hkl : k + 1 < l) (hl : l + 1 < n) :
    generatorOperator n q t k * generatorOperator n q t l =
      generatorOperator n q t l * generatorOperator n q t k := by
  apply (Pi.basisFun R (LawrenceKrammerIndex n)).ext
  intro p
  rw [← coordinate_basis]
  exact generator_commute_coordinate n q t k l p.1.1.val p.1.2.val hkl hl p.2 p.1.2.isLt

private def generatorUnit (n : ℕ) (q : ℝ) (hq : q ≠ 0) (k : Fin (n - 1)) :
    (Module.End (LaurentPolynomial ℝ) (LawrenceKrammerIndex n → LaurentPolynomial ℝ))ˣ :=
  (generator_isUnit n (LaurentPolynomial.C q) (LaurentPolynomial.T 1) k.val
    (by have := k.isLt; omega) ((isUnit_iff_ne_zero.mpr hq).map LaurentPolynomial.C)
    (LaurentPolynomial.isUnit_T 1)).unit

private lemma generatorUnit_val (n : ℕ) (q : ℝ) (hq : q ≠ 0) (k : Fin (n - 1)) :
    ↑(generatorUnit n q hq k) =
      generatorOperator n (LaurentPolynomial.C q) (LaurentPolynomial.T 1) k.val :=
  IsUnit.unit_spec _

private lemma representation_relations (n : ℕ) (q : ℝ) (hq : q ≠ 0) :
    ∀ r ∈ (CoxeterMatrix.A (n - 1)).artinRelationsSet,
      FreeGroup.lift (generatorUnit n q hq) r = 1 := by
  rintro r ⟨i, j, hij, _, rfl⟩
  simp only [CoxeterMatrix.artinRelation, map_mul, map_inv,
    CoxeterMatrix.map_alternatingWord, FreeGroup.lift_apply_of, mul_inv_eq_one]
  change CoxeterMatrix.alternatingWord (generatorUnit n q hq i) (generatorUnit n q hq j)
      (if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2) =
    CoxeterMatrix.alternatingWord (generatorUnit n q hq j) (generatorUnit n q hq i)
      (if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2)
  simp only [hij, ite_false]
  by_cases hji : j.val + 1 = i.val
  · simp only [hji, true_or, ite_true, CoxeterMatrix.alternatingWord, mul_one]
    apply Units.ext
    simp only [Units.val_mul, generatorUnit_val n q hq]
    rw [← hji]
    simpa only [mul_assoc] using
      (generator_braid n _ _ j.val (by have := i.isLt; omega)).symm
  · by_cases hij' : i.val + 1 = j.val
    · simp only [hij', or_true, ite_true, CoxeterMatrix.alternatingWord, mul_one]
      apply Units.ext
      simp only [Units.val_mul, generatorUnit_val n q hq]
      rw [← hij']
      simpa only [mul_assoc] using
        generator_braid n _ _ i.val (by have := j.isLt; omega)
    · simp only [hji, hij', or_self, ite_false, CoxeterMatrix.alternatingWord, mul_one]
      apply Units.ext
      simp only [Units.val_mul, generatorUnit_val n q hq]
      have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · exact generator_commute n _ _ i.val j.val (by omega) (by have := j.isLt; omega)
      · exact (generator_commute n _ _ j.val i.val (by omega) (by have := i.isLt; omega)).symm

/-- The Lawrence–Krammer representation of the `n`-strand Artin braid group over
`ℝ[t,t⁻¹]` for nonzero real `q`. It acts on the free module with the increasing-pair
basis, with `t` the Laurent indeterminate `LaurentPolynomial.T 1`. -/
def lawrenceKrammerRep (n : ℕ) (q : ℝ) (hq : q ≠ 0) :
    Braid n →* (Module.End (LaurentPolynomial ℝ) (LawrenceKrammerIndex n → LaurentPolynomial ℝ))ˣ :=
  PresentedGroup.toGroup (representation_relations n q hq)

private lemma representation_generator (n : ℕ) (q : ℝ) (hq : q ≠ 0) (k : Fin (n - 1)) :
    (lawrenceKrammerRep n q hq (of (CoxeterMatrix.A (n - 1)) k)).val =
      generatorOperator n (LaurentPolynomial.C q) (LaurentPolynomial.T 1) k.val := by
  change (PresentedGroup.toGroup (representation_relations n q hq) (PresentedGroup.of k)).val = _
  rw [PresentedGroup.toGroup.of]
  exact generatorUnit_val n q hq k

/-- An Artin generator sends an increasing-pair basis vector to its prescribed Laurent column. -/
theorem lawrenceKrammerRep_of_basis (n : ℕ) (q : ℝ) (hq : q ≠ 0) (k : Fin (n - 1))
    (p : LawrenceKrammerIndex n) :
    (lawrenceKrammerRep n q hq (of (CoxeterMatrix.A (n - 1)) k)).val
      (Pi.basisFun (LaurentPolynomial ℝ) (LawrenceKrammerIndex n) p) =
    lawrenceKrammerColumn n (LaurentPolynomial.C q) (LaurentPolynomial.T 1) k.val p.1.1.val p.1.2.val := by
  rw [representation_generator]
  exact (Pi.basisFun (LaurentPolynomial ℝ) (LawrenceKrammerIndex n)).constr_basis _ _ _

end CoxeterMatrix.ArtinGroup

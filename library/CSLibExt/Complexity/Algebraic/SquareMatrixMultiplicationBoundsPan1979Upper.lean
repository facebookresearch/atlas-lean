/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBounds
public import CSLibExt.Complexity.Algebraic.StrassenCircuit
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CSLibExt.Complexity.Algebraic.BilinearRecursionSize
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Central

/-!
# Pan's 1979 upper bound for matrix multiplication

We prove `pan1979Upper` using Schönhage's degeneration for a simultaneous outer
product and dot product (as presented in Bläser, *Fast matrix multiplication*, §7).
Extracting coefficients after taking tensor powers works over every field.
The resulting simultaneous products give the circuit exponent bound `125 / 48`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open Cslib.Complexity.Algebraic MatrixMultiplicationExponent
open Polynomial

universe u

private abbrev Array3 (R A B C : Type*) := A → B → C → R

private def mm {R : Type u} [Zero R] [One R] {A B C : Type}
    [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    Array3 R (A × B) (B × C) (C × A) :=
  fun a b c ↦ if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then 1 else 0

private def batch {R : Type u} [Zero R] {I A B C : Type} [DecidableEq I]
    (T : Array3 R A B C) : Array3 R (I × A) (I × B) (I × C) :=
  fun a b c ↦ if a.1 = b.1 ∧ b.1 = c.1 then T a.2 b.2 c.2 else 0

private def tensorProd {R : Type u} [Mul R] {A B C D E G : Type}
    (T : Array3 R A B C) (U : Array3 R D E G) :
    Array3 R (A × D) (B × E) (C × G) :=
  fun a b c ↦ T a.1 b.1 c.1 * U a.2 b.2 c.2

-- The witness is indexed by a finite type so that taking products or regrouping
-- summands does not change the arithmetic of the coefficients.
private def Decomp {R : Type u} [CommSemiring R] {A B C : Type}
    (T : Array3 R A B C) (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ r ∧
    ∃ t : I → RankOneTrilinearTerm R A B C, ∀ a b c, T a b c = ∑ i, (t i).eval a b c

private theorem decomp_mono {R : Type u} [CommSemiring R] {A B C : Type}
    {T : Array3 R A B C} {r s : ℕ} (h : Decomp T r) (hrs : r ≤ s) : Decomp T s := by
  obtain ⟨I, _, hI, t, ht⟩ := h
  exact ⟨I, inferInstance, hI.trans hrs, t, ht⟩

private theorem decomp_fin {R : Type u} [CommSemiring R] {A B C I : Type} [Fintype I]
    {T : Array3 R A B C} {r : ℕ} (h : Decomp T r) (hr : r ≤ Fintype.card I) :
    ∃ t : I → RankOneTrilinearTerm R A B C, ∀ a b c, T a b c = ∑ i, (t i).eval a b c := by
  classical
  obtain ⟨J, _, hJ, t, ht⟩ := h
  let e : J ↪ I := Function.Embedding.truncOfCardLE (hJ.trans hr) |>.out
  let t' (i : I) : RankOneTrilinearTerm R A B C :=
    if hi : i ∈ Set.range e then t (Classical.choose hi) else ⟨0, 0, 0⟩
  refine ⟨t', fun a b c ↦ (ht a b c).trans ?_⟩
  calc
    ∑ j, (t j).eval a b c = ∑ j, (t' (e j)).eval a b c := by
      apply Finset.sum_congr rfl
      intro j _
      have hj : e j ∈ Set.range e := ⟨j, rfl⟩
      have he : Classical.choose hj = j := e.injective (Classical.choose_spec hj)
      simp only [t', dite_eq_left hj, he]
    _ = ∑ i ∈ Finset.univ.map e, (t' i).eval a b c := by rw [Finset.sum_map]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hir : i ∉ Set.range e := fun ⟨j, hj⟩ ↦
        hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
      rw [show t' i = ⟨0, 0, 0⟩ from dite_eq_right hir]
      simp [RankOneTrilinearTerm.eval]

private theorem decomp_reindex {R : Type u} [CommSemiring R] {A B C D E G : Type}
    {T : Array3 R A B C} {r : ℕ} (h : Decomp T r) (f : D → A) (g : E → B) (j : G → C) :
    Decomp (fun a b c ↦ T (f a) (g b) (j c)) r := by
  obtain ⟨I, _, hI, t, ht⟩ := h
  exact ⟨I, inferInstance, hI,
    fun i ↦ ⟨(t i).left ∘ f, (t i).middle ∘ g, (t i).right ∘ j⟩,
    fun a b c ↦ ht (f a) (g b) (j c)⟩

private theorem decomp_tensorProd {R : Type u} [CommSemiring R] {A B C D E G : Type}
    {T : Array3 R A B C} {U : Array3 R D E G} {r s : ℕ}
    (hT : Decomp T r) (hU : Decomp U s) : Decomp (tensorProd T U) (r * s) := by
  obtain ⟨I, _, hI, t, ht⟩ := hT
  obtain ⟨J, _, hJ, v, hv⟩ := hU
  refine ⟨I × J, inferInstance, by simpa using Nat.mul_le_mul hI hJ, fun p ↦
    ⟨fun a ↦ (t p.1).left a.1 * (v p.2).left a.2,
      fun b ↦ (t p.1).middle b.1 * (v p.2).middle b.2,
      fun c ↦ (t p.1).right c.1 * (v p.2).right c.2⟩, ?_⟩
  intro a b c
  rw [tensorProd, ht, hv, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum, RankOneTrilinearTerm.eval]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem decomp_rank {R : Type u} [CommSemiring R] {A B C : Type}
    {T : Array3 R A B C} {r : ℕ} (h : Decomp T r) : HasTrilinearRankAtMost T r := by
  obtain ⟨I, _, hI, t, ht⟩ := h
  let e := (Fintype.equivFin I).symm
  refine ⟨List.ofFn (t ∘ e), by simpa using hI, ?_⟩
  intro a b c
  rw [ht]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  exact (Equiv.sum_comp e (fun i ↦ (t i).eval a b c)).symm

private abbrev Outer := Option (Fin 4)
private abbrev Inner := Fin 4 × Fin 4
private abbrev Input := Outer ⊕ Inner

private def delta {R : Type u} [Zero R] [One R] {A : Type} [DecidableEq A] (a b : A) : R :=
  if a = b then 1 else 0

private def baseTensor (F : Type u) [Field F] :
    Array3 F Input Input (Option (Outer × Outer))
  | .inl a, .inl b, .some c => delta (a, b) c
  | .inr a, .inr b, .none => delta a b
  | _, _, _ => 0

private def constantFactor (F : Type u) [Field F] : Outer → Input → F
  | i, .inl a => delta i a
  | _, .inr _ => 0

private def perturbLeft (F : Type u) [Field F] : Outer × Outer → Input → F
  | (i, j), .inr (a, b) => delta j (some b) * (delta i (some a) - delta i none)
  | _, .inl _ => 0

private def perturbRight (F : Type u) [Field F] : Outer × Outer → Input → F
  | (i, j), .inr (a, b) => delta i (some a) * (delta j (some b) - delta j none)
  | _, .inl _ => 0

private def correction (F : Type u) [Field F] : Input → F
  | .inl _ => 1
  | .inr _ => 0

private theorem sum_constant (F : Type u) [Field F] (a b : Input) :
    (∑ p : Outer × Outer, constantFactor F p.1 a * constantFactor F p.2 b) =
      correction F a * correction F b := by
  cases a <;> cases b <;>
    simp [constantFactor, correction, Fintype.sum_prod_type, delta]

private theorem sum_delta_sub {F : Type u} [Field F] (a : F) (j : Fin 4) :
    (∑ i : Outer, a * (delta i (some j) - delta i none)) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [delta]

private theorem sum_perturbRight (F : Type u) [Field F] (a b : Input) :
    (∑ p : Outer × Outer, constantFactor F p.1 a * perturbRight F p b) = 0 := by
  rcases b with b | ⟨j, l⟩
  · simp [perturbRight]
  · simp only [perturbRight, Fintype.sum_prod_type, ← mul_assoc,
      sum_delta_sub, Finset.sum_const_zero]

private theorem sum_perturbLeft (F : Type u) [Field F] (a b : Input) :
    (∑ p : Outer × Outer, perturbLeft F p a * constantFactor F p.2 b) = 0 := by
  rcases a with a | ⟨i, k⟩
  · simp [perturbLeft]
  · simp only [perturbLeft, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [mul_right_comm (delta _ _) _ (constantFactor F _ _),
      sum_delta_sub, Finset.sum_const_zero]

private theorem sum_perturbBoth (F : Type u) [Field F] (a b : Input) :
    (∑ p : Outer × Outer, perturbLeft F p a * perturbRight F p b) =
      baseTensor F a b none := by
  rcases a with a | ⟨i, j⟩ <;> rcases b with b | ⟨k, l⟩
  · simp [perturbLeft, baseTensor]
  · simp [perturbLeft, baseTensor]
  · simp [perturbRight, baseTensor]
  · simp only [perturbLeft, perturbRight, Fintype.sum_prod_type]
    simp_rw [show ∀ x y z w : F, x * y * (z * w) = z * y * (x * w) by intros; ring]
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
      simp [delta, ite_mul, baseTensor, Prod.ext_iff, hik, hjl, eq_comm]

private noncomputable def baseTerms (F : Type u) [Field F] :
    Option (Outer × Outer) → RankOneTrilinearTerm F[X] Input Input (Option (Outer × Outer))
  | none => ⟨fun a ↦ C (correction F a), fun b ↦ C (correction F b),
      fun c ↦ if c = none then -1 else 0⟩
  | some p => ⟨fun a ↦ C (constantFactor F p.1 a) + X * C (perturbLeft F p a),
      fun b ↦ C (constantFactor F p.2 b) + X * C (perturbRight F p b),
      fun c ↦ match c with
        | none => 1
        | some q => X ^ 2 * delta p q⟩

private theorem base_degenerates (F : Type u) [Field F] (a b : Input)
    (c : Option (Outer × Outer)) :
    ∃ e : F[X], (∑ k, (baseTerms F k).eval a b c) =
      X ^ 2 * (C (baseTensor F a b c) + X * e) := by
  rw [Fintype.sum_option]
  cases c with
  | none =>
    refine ⟨0, ?_⟩
    simp only [RankOneTrilinearTerm.eval, baseTerms, ↓reduceIte, mul_one, mul_neg]
    -- Gather the first- and second-degree terms into sums of field coefficients.
    have step (p : Outer × Outer) :
        (C (constantFactor F p.1 a) + X * C (perturbLeft F p a)) *
          (C (constantFactor F p.2 b) + X * C (perturbRight F p b)) =
        C (constantFactor F p.1 a * constantFactor F p.2 b) +
          X * C (constantFactor F p.1 a * perturbRight F p b) +
          X * C (perturbLeft F p a * constantFactor F p.2 b) +
          X ^ 2 * C (perturbLeft F p a * perturbRight F p b) := by
      simp only [map_mul]
      ring
    -- The constant term is cancelled by the extra summand.
    simp_rw [step]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum (C : F →+* F[X]),
      sum_constant, sum_perturbLeft, sum_perturbRight, sum_perturbBoth, map_zero, mul_zero,
      add_zero]
    rw [map_mul]
    ring
  | some p =>
    have hc : constantFactor F p.1 a * constantFactor F p.2 b =
        baseTensor F a b (some p) := by
      rcases a with a | a <;> rcases b with b | b
      · by_cases ha : a = p.1 <;> by_cases hb : b = p.2 <;>
          simp [constantFactor, baseTensor, delta, Prod.ext_iff, eq_comm, ha, hb]
      · simp [constantFactor, baseTensor]
      · simp [constantFactor, baseTensor]
      · simp [constantFactor, baseTensor]
    refine ⟨C (constantFactor F p.1 a * perturbRight F p b) +
      C (perturbLeft F p a * constantFactor F p.2 b) +
      X * C (perturbLeft F p a * perturbRight F p b), ?_⟩
    simp only [RankOneTrilinearTerm.eval, baseTerms, Option.some_ne_none, ↓reduceIte,
      mul_zero, zero_add, delta, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ← hc, map_mul]
    ring

private theorem decomp_coeff {F : Type u} [Field F] {A B D : Type}
    {T : Array3 F[X] A B D} {r : ℕ} (h : Decomp T r) (d : ℕ) :
    Decomp (fun a b c ↦ (T a b c).coeff d) (r * (d + 1) ^ 2) := by
  obtain ⟨I, _, hI, t, ht⟩ := h
  let J := Σ k : (Finset.antidiagonal d : Finset (ℕ × ℕ)),
    (Finset.antidiagonal k.1.1 : Finset (ℕ × ℕ))
  have hJ : Fintype.card J ≤ (d + 1) ^ 2 := by
    rw [Fintype.card_sigma, pow_two]
    calc
      _ ≤ ∑ _ : ↥(Finset.antidiagonal d), (d + 1) := by
        apply Finset.sum_le_sum
        intro k _
        simp only [Fintype.card_coe, Finset.Nat.card_antidiagonal, Nat.add_le_add_iff_right]
        have hk := Finset.mem_antidiagonal.mp k.property
        omega
      _ = _ := by simp [Finset.Nat.card_antidiagonal]
  refine ⟨I × J, inferInstance, by simpa only [Fintype.card_prod] using Nat.mul_le_mul hI hJ,
    fun p ↦ ⟨fun a ↦ ((t p.1).left a).coeff p.2.2.1.1,
      fun b ↦ ((t p.1).middle b).coeff p.2.2.1.2,
      fun c ↦ ((t p.1).right c).coeff p.2.1.1.2⟩, ?_⟩
  intro a b c
  rw [Fintype.sum_prod_type]
  change (Polynomial.lcoeff F d) (T a b c) = _
  rw [ht, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [J]
  simp only [Polynomial.lcoeff_apply, RankOneTrilinearTerm.eval, Fintype.sum_sigma]
  rw [Polynomial.coeff_mul, ← Finset.sum_coe_sort (Finset.antidiagonal d)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_mul, Finset.sum_mul,
    ← Finset.sum_coe_sort (Finset.antidiagonal k.1.1)]

private theorem decomp_base_power (F : Type u) [Field F] (n : ℕ) :
    Decomp (fun (a b : Fin n → Input) (c : Fin n → Option (Outer × Outer)) ↦
      ∏ i, baseTensor F (a i) (b i) (c i)) (26 ^ n * (2 * n + 1) ^ 2) := by
  let T (a b : Fin n → Input) (c : Fin n → Option (Outer × Outer)) : F[X] :=
    ∏ i, ∑ k, (baseTerms F k).eval (a i) (b i) (c i)
  have hT : Decomp T (26 ^ n) := by
    refine ⟨Fin n → Option (Outer × Outer), inferInstance, by simp, fun f ↦
      ⟨fun a ↦ ∏ i, (baseTerms F (f i)).left (a i),
        fun b ↦ ∏ i, (baseTerms F (f i)).middle (b i),
        fun c ↦ ∏ i, (baseTerms F (f i)).right (c i)⟩, ?_⟩
    intro a b c
    dsimp only [T]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp only [RankOneTrilinearTerm.eval, Finset.prod_mul_distrib]
  convert decomp_coeff hT (2 * n) using 1
  funext a b c
  choose e he using fun i : Fin n ↦ base_degenerates F (a i) (b i) (c i)
  symm
  simp only [T, he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul]
  calc
    _ = (∏ i, (C (baseTensor F (a i) (b i) (c i)) + X * e i)).coeff 0 := by
      simpa only [zero_add, add_zero] using
        coeff_X_pow_mul (∏ i, (C (baseTensor F (a i) (b i) (c i)) + X * e i)) (2 * n) 0
    _ = _ := by
      change constantCoeff (∏ i, (C (baseTensor F (a i) (b i) (c i)) + X * e i)) = _
      simp

private abbrev Balanced (k : ℕ) := {s : Finset (Fin (2 * k)) // s.card = k}

private theorem balanced_card (k : ℕ) : Fintype.card (Balanced k) = Nat.centralBinom k := by
  classical
  let e : Balanced k ≃ ↥((Finset.univ : Finset (Fin (2 * k))).powersetCard k) :=
    ⟨fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩,
      fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e]
  simp [Nat.centralBinom]

private noncomputable def outerEquiv {k : ℕ} (w : Balanced k) :
    Fin (5 ^ k) ≃ ({i // i ∈ w.1} → Outer) :=
  (Fintype.equivFinOfCardEq (by simp [w.2])).symm

private noncomputable def innerEquiv {k : ℕ} (w : Balanced k) :
    Fin (16 ^ k) ≃ ({i // i ∉ w.1} → Inner) :=
  (Fintype.equivFinOfCardEq (by
    rw [show Fintype.card ({i // i ∉ w.1} → Inner) =
      16 ^ (2 * k - k) by simp [Fintype.card_subtype_compl, w.2]]
    congr 1
    omega)).symm

private noncomputable def encodeLeft {k : ℕ}
    (p : Balanced k × (Fin (5 ^ k) × Fin (16 ^ k))) (i : Fin (2 * k)) : Input :=
  if h : i ∈ p.1.1 then .inl (outerEquiv p.1 p.2.1 ⟨i, h⟩)
  else .inr (innerEquiv p.1 p.2.2 ⟨i, h⟩)

private noncomputable def encodeMiddle {k : ℕ}
    (p : Balanced k × (Fin (16 ^ k) × Fin (5 ^ k))) (i : Fin (2 * k)) : Input :=
  encodeLeft (p.1, p.2.swap) i

private noncomputable def encodeRight {k : ℕ}
    (p : Balanced k × (Fin (5 ^ k) × Fin (5 ^ k))) (i : Fin (2 * k)) :
    Option (Outer × Outer) :=
  if h : i ∈ p.1.1 then
    some (outerEquiv p.1 p.2.2 ⟨i, h⟩, outerEquiv p.1 p.2.1 ⟨i, h⟩)
  else none

private theorem base_power_eq_batch (F : Type u) [Field F] {k : ℕ}
    (a : Balanced k × (Fin (5 ^ k) × Fin (16 ^ k)))
    (b : Balanced k × (Fin (16 ^ k) × Fin (5 ^ k)))
    (c : Balanced k × (Fin (5 ^ k) × Fin (5 ^ k))) :
    (∏ i, baseTensor F (encodeLeft a i) (encodeMiddle b i) (encodeRight c i)) =
      batch (mm (R := F)) a b c := by
  rcases a with ⟨v, a, a'⟩
  rcases b with ⟨w, b, b'⟩
  rcases c with ⟨z, c, c'⟩
  have support (i : Fin (2 * k)) :
      baseTensor F (encodeLeft (v, a, a') i) (encodeMiddle (w, b, b') i)
          (encodeRight (z, c, c') i) ≠ 0 →
        (i ∈ v.1 ↔ i ∈ w.1) ∧ (i ∈ w.1 ↔ i ∈ z.1) := by
    by_cases hv : i ∈ v.1 <;> by_cases hw : i ∈ w.1 <;> by_cases hz : i ∈ z.1 <;>
      simp [encodeLeft, encodeMiddle, encodeRight, hv, hw, hz, baseTensor]
  by_cases hzero : ∃ i, baseTensor F (encodeLeft (v, a, a') i)
      (encodeMiddle (w, b, b') i) (encodeRight (z, c, c') i) = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    by_cases hvw : v = w ∧ w = z
    · obtain ⟨rfl, rfl⟩ := hvw
      by_cases hm : a' = b ∧ b' = c ∧ c' = a
      · obtain ⟨rfl, rfl, rfl⟩ := hm
        by_cases hw : i ∈ v.1 <;>
          simp [encodeLeft, encodeMiddle, encodeRight, hw, baseTensor, delta] at hi
      · simp [batch, mm, hm]
    · simp [batch, hvw]
  · push Not at hzero
    have hvw : v = w := Subtype.ext (Finset.ext fun i ↦ (support i (hzero i)).1)
    have hwz : w = z := Subtype.ext (Finset.ext fun i ↦ (support i (hzero i)).2)
    subst w
    subst z
    have hout (i : {i // i ∈ v.1}) :
        outerEquiv v a i = outerEquiv v c' i ∧ outerEquiv v b' i = outerEquiv v c i := by
      have h := hzero i.1
      simpa [encodeLeft, encodeMiddle, encodeRight, i.2, baseTensor, delta] using h
    have hin (i : {i // i ∉ v.1}) : innerEquiv v a' i = innerEquiv v b i := by
      have h := hzero i.1
      simpa [encodeLeft, encodeMiddle, encodeRight, i.2, baseTensor, delta] using h
    have ea := (outerEquiv v).injective (funext fun i ↦ (hout i).1)
    have eb := (outerEquiv v).injective (funext fun i ↦ (hout i).2)
    have ec := (innerEquiv v).injective (funext hin)
    subst c'
    subst c
    subst b
    simp only [batch, mm, and_self, ↓reduceIte]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ v.1 <;>
      simp [encodeLeft, encodeMiddle, encodeRight, hi, baseTensor, delta]

private theorem balanced_decomp (F : Type u) [Field F] (k : ℕ) :
    Decomp (batch (I := Fin (Nat.centralBinom k))
      (mm (R := F) (A := Fin (5 ^ k)) (B := Fin (16 ^ k)) (C := Fin (5 ^ k))))
      (26 ^ (2 * k) * (2 * (2 * k) + 1) ^ 2) := by
  let e := (Fintype.equivFinOfCardEq (balanced_card k)).symm
  have h := decomp_reindex (decomp_base_power F (2 * k))
    (fun (p : Fin (Nat.centralBinom k) × (Fin (5 ^ k) × Fin (16 ^ k))) ↦
      encodeLeft (e p.1, p.2))
    (fun (p : Fin (Nat.centralBinom k) × (Fin (16 ^ k) × Fin (5 ^ k))) ↦
      encodeMiddle (e p.1, p.2))
    (fun (p : Fin (Nat.centralBinom k) × (Fin (5 ^ k) × Fin (5 ^ k))) ↦
      encodeRight (e p.1, p.2))
  convert h using 1
  funext a b c
  rw [base_power_eq_batch]
  simp only [batch, Equiv.apply_eq_iff_eq]

-- Compose a decomposition with a simultaneous multiplication. Each group of
-- its summands shares one copy of the simultaneous decomposition.
private theorem decomp_compose_batch {F : Type u} [Field F]
    {A B C D E G I : Type} [DecidableEq I] [Fintype I]
    {T : Array3 F A B C} {U : Array3 F D E G} {h r : ℕ}
    (hT : Decomp T (h * Fintype.card I)) (hU : Decomp (batch (I := I) U) r) :
    Decomp (tensorProd T U) (h * r) := by
  classical
  obtain ⟨t, ht⟩ := decomp_fin (I := Fin h × I) hT (by simp)
  obtain ⟨J, _, hJ, v, hv⟩ := hU
  refine ⟨Fin h × J, inferInstance, by simpa using Nat.mul_le_mul_left h hJ, fun p ↦
    ⟨fun a ↦ ∑ i, (t (p.1, i)).left a.1 * (v p.2).left (i, a.2),
      fun b ↦ ∑ j, (t (p.1, j)).middle b.1 * (v p.2).middle (j, b.2),
      fun c ↦ ∑ k, (t (p.1, k)).right c.1 * (v p.2).right (k, c.2)⟩, ?_⟩
  intro a b c
  simp only [tensorProd, ht, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  let f (i : I) := (t (p, i)).left a.1
  let g (j : I) := (t (p, j)).middle b.1
  let l (k : I) := (t (p, k)).right c.1
  symm
  calc
    _ = ∑ k, ∑ j, ∑ i, ∑ s,
        (f i * g j * l k) * (v s).eval (i, a.2) (j, b.2) (k, c.2) := by
      simp only [RankOneTrilinearTerm.eval, Finset.sum_mul, Finset.mul_sum, f, g, l]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    _ = _ := by
      simp_rw [← Finset.mul_sum, ← hv, batch, mul_ite, mul_zero, ite_and]
      simp [RankOneTrilinearTerm.eval, f, g, l]

private theorem mm_prod_eq {F : Type u} [Field F] {m n p a b c : ℕ}
    (x : Fin (m * a) × Fin (n * b)) (y : Fin (n * b) × Fin (p * c))
    (z : Fin (p * c) × Fin (m * a)) :
    mm (R := F)
        ((finProdFinEquiv.symm x.1).1, (finProdFinEquiv.symm x.2).1)
        ((finProdFinEquiv.symm y.1).1, (finProdFinEquiv.symm y.2).1)
        ((finProdFinEquiv.symm z.1).1, (finProdFinEquiv.symm z.2).1) *
      mm (R := F)
        ((finProdFinEquiv.symm x.1).2, (finProdFinEquiv.symm x.2).2)
        ((finProdFinEquiv.symm y.1).2, (finProdFinEquiv.symm y.2).2)
        ((finProdFinEquiv.symm z.1).2, (finProdFinEquiv.symm z.2).2) =
      mm (R := F) x y z := by
  let e₁ : Fin (m * a) ≃ Fin m × Fin a := finProdFinEquiv.symm
  let e₂ : Fin (n * b) ≃ Fin n × Fin b := finProdFinEquiv.symm
  let e₃ : Fin (p * c) ≃ Fin p × Fin c := finProdFinEquiv.symm
  have h₁ := e₁.apply_eq_iff_eq (x := z.2) (y := x.1)
  have h₂ := e₂.apply_eq_iff_eq (x := x.2) (y := y.1)
  have h₃ := e₃.apply_eq_iff_eq (x := y.2) (y := z.1)
  rw [Prod.ext_iff] at h₁ h₂ h₃
  simp only [mm, ← h₁, ← h₂, ← h₃]
  dsimp only [e₁, e₂, e₃]
  split_ifs <;> simp_all

private theorem decomp_mm_prod {F : Type u} [Field F] {m n p a b c r s : ℕ}
    (hT : Decomp (mm (R := F) (A := Fin m) (B := Fin n) (C := Fin p)) r)
    (hU : Decomp (mm (R := F) (A := Fin a) (B := Fin b) (C := Fin c)) s) :
    Decomp (mm (R := F) (A := Fin (m * a)) (B := Fin (n * b)) (C := Fin (p * c))) (r * s) := by
  let encode {i j k l : ℕ} (x : Fin (i * j) × Fin (k * l)) :
      (Fin i × Fin k) × (Fin j × Fin l) :=
    (((finProdFinEquiv.symm x.1).1, (finProdFinEquiv.symm x.2).1),
      ((finProdFinEquiv.symm x.1).2, (finProdFinEquiv.symm x.2).2))
  simpa only [tensorProd, encode, mm_prod_eq] using
    decomp_reindex (decomp_tensorProd hT hU) encode encode encode

private theorem decomp_mm_cycle {F : Type u} [Field F] {m n p r : ℕ}
    (h : Decomp (mm (R := F) (A := Fin m) (B := Fin n) (C := Fin p)) r) :
    Decomp (mm (R := F) (A := Fin n) (B := Fin p) (C := Fin m)) r := by
  obtain ⟨I, _, hi, t, ht⟩ := h
  refine ⟨I, inferInstance, hi, fun i ↦ ⟨(t i).middle, (t i).right, (t i).left⟩, ?_⟩
  intro a b c
  have he : mm (R := F) a b c = mm (R := F) c a b := by
    simp only [mm]
    split_ifs <;> simp_all
  rw [he, ht]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RankOneTrilinearTerm.eval]
  ring

private theorem decomp_batch_step {F : Type u} [Field F] {f h r m n p a b c : ℕ}
    (hT : Decomp (batch (I := Fin f)
      (mm (R := F) (A := Fin m) (B := Fin n) (C := Fin p))) (h * f))
    (hU : Decomp (batch (I := Fin f)
      (mm (R := F) (A := Fin a) (B := Fin b) (C := Fin c))) r) :
    Decomp (batch (I := Fin f)
      (mm (R := F) (A := Fin (m * a)) (B := Fin (n * b)) (C := Fin (p * c)))) (h * r) := by
  have hTU := decomp_compose_batch (I := Fin f) (by simpa using hT) hU
  let encode {i j k l : ℕ} (v : Fin f × (Fin (i * j) × Fin (k * l))) :
      (Fin f × (Fin i × Fin k)) × (Fin j × Fin l) :=
    ((v.1, (finProdFinEquiv.symm v.2.1).1, (finProdFinEquiv.symm v.2.2).1),
      ((finProdFinEquiv.symm v.2.1).2, (finProdFinEquiv.symm v.2.2).2))
  have h' := decomp_reindex hTU encode encode encode
  convert h' using 1
  funext x y z
  simp only [tensorProd, encode, batch, ite_mul, zero_mul, mm_prod_eq]

private theorem decomp_batch_pow {F : Type u} [Field F] {f h m n p : ℕ}
    (hT : Decomp (batch (I := Fin f)
      (mm (R := F) (A := Fin m) (B := Fin n) (C := Fin p))) (h * f)) (k : ℕ) :
    Decomp (batch (I := Fin f)
      (mm (R := F) (A := Fin (m ^ k)) (B := Fin (n ^ k)) (C := Fin (p ^ k)))) (h ^ k * f) := by
  induction k with
  | zero =>
    refine ⟨Fin f, inferInstance, by simp, fun i ↦
      ⟨fun a ↦ delta a.1 i, fun b ↦ delta b.1 i, fun c ↦ delta c.1 i⟩, ?_⟩
    intro a b c
    have hA : a.2.2 = b.2.1 := Subsingleton.elim (α := Fin 1) _ _
    have hB : b.2.2 = c.2.1 := Subsingleton.elim (α := Fin 1) _ _
    have hC : c.2.2 = a.2.1 := Subsingleton.elim (α := Fin 1) _ _
    simp only [batch, mm, hA, hB, hC, and_self, ↓reduceIte,
      RankOneTrilinearTerm.eval, delta, ite_mul, one_mul, zero_mul]
    by_cases hab : a.1 = b.1 <;> by_cases hbc : b.1 = c.1 <;> simp_all [eq_comm]
  | succ k ih =>
    rw [pow_succ' m k, pow_succ' n k, pow_succ' p k, pow_succ' h k, Nat.mul_assoc]
    exact decomp_batch_step hT ih

private theorem decomp_unbatch {F : Type u} [Field F] {A B C : Type} {f r : ℕ}
    {T : Array3 F A B C} (hf : 0 < f) (h : Decomp (batch (I := Fin f) T) r) :
    Decomp T r := by
  let i : Fin f := ⟨0, hf⟩
  simpa only [batch, Prod.fst, Prod.snd, and_self, ↓reduceIte] using
    decomp_reindex h (fun a ↦ (i, a)) (fun b ↦ (i, b)) (fun c ↦ (i, c))

private theorem square_decomp_of_rectangular {F : Type u} [Field F] {m n p r : ℕ}
    (h : Decomp (mm (R := F) (A := Fin m) (B := Fin n) (C := Fin p)) r) :
    HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (m * n * p)) (r ^ 3) := by
  have h' := decomp_mm_prod (decomp_mm_prod h (decomp_mm_cycle h))
    (decomp_mm_cycle (decomp_mm_cycle h))
  apply decomp_rank
  change Decomp (mm (R := F) (A := Fin (m * n * p)) (B := Fin (m * n * p))
    (C := Fin (m * n * p))) (r ^ 3)
  rw [show n * p * m = m * n * p by ac_rfl, show p * m * n = m * n * p by ac_rfl] at h'
  simpa only [pow_succ, pow_zero, Nat.one_mul] using h'

set_option exponentiation.threshold 1024 in
private theorem balanced_budget :
    26 ^ (2 * 450) * (2 * (2 * 450) + 1) ^ 2 ≤ 20 ^ 780 * Nat.centralBinom 450 := by
  have h : (2 * 450 + 1) * (26 ^ (2 * 450) * (2 * (2 * 450) + 1) ^ 2) ≤
      4 ^ 450 * 20 ^ 780 := by norm_num
  have hc := Nat.four_pow_le_two_mul_add_one_mul_centralBinom 450
  apply Nat.le_of_mul_le_mul_left (c := 2 * 450 + 1) _ (by decide)
  calc
    _ ≤ 4 ^ 450 * 20 ^ 780 := h
    _ ≤ ((2 * 450 + 1) * Nat.centralBinom 450) * 20 ^ 780 :=
      Nat.mul_le_mul_right _ hc
    _ = _ := (Nat.mul_right_comm (2 * 450 + 1) (Nat.centralBinom 450) (20 ^ 780)).trans
      (Nat.mul_assoc _ _ _)

private theorem centralBinom_le_twenty_pow (k : ℕ) :
    Nat.centralBinom k ≤ 20 ^ (2 * k) := calc
  _ ≤ 4 ^ k := Nat.centralBinom_le_four_pow k
  _ ≤ 20 ^ k := Nat.pow_le_pow_left (by decide) k
  _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

-- The balanced words give rectangular products with volume 20^900. Reusing
-- the batch decomposition 720 times absorbs the cost of retaining one batch
-- when its three cyclic orientations are combined.
private theorem square_rank_bound (F : Type u) [Field F] :
    HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (20 ^ 648000)) (20 ^ 1687500) := by
  have hT := decomp_mono (balanced_decomp F 450) balanced_budget
  have h := square_decomp_of_rectangular
    (decomp_unbatch (Nat.centralBinom_pos 450) (decomp_batch_pow hT 720))
  have hd : ((5 ^ 450) ^ 720) * ((16 ^ 450) ^ 720) * ((5 ^ 450) ^ 720) = 20 ^ 648000 := by
    rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow,
      show (5 : ℕ) * 16 * 5 = 20 ^ 2 by decide, ← pow_mul, ← pow_mul]
  have hf := centralBinom_le_twenty_pow 450
  have hr : ((20 ^ 780) ^ 720 * Nat.centralBinom 450) ^ 3 ≤ 20 ^ 1687500 := calc
    _ ≤ ((20 ^ 780) ^ 720 * 20 ^ (2 * 450)) ^ 3 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hf) _
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul]
  rw [hd] at h
  exact h.mono hr

private theorem pow_logb_eq (a b : ℕ) (ha : 0 < a) :
    Real.logb ((20 ^ a : ℕ) : ℝ) ((20 ^ b : ℕ) : ℝ) = (b : ℝ) / a := by
  have hlog : Real.log 20 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Real.logb, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  norm_num
  field_simp

private theorem square_exponent_of_power_rank {F : Type u} [Field F] {a b : ℕ}
    (ha : 0 < a) (hab : a * 2 < b)
    (h : HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (20 ^ a)) (20 ^ b)) :
    squareMatrixMultiplicationCircuitExponent F ≤ ENNReal.ofReal ((b : ℝ) / a) := by
  have hq : 2 ≤ (20 : ℕ) ^ a := Nat.one_lt_pow ha.ne' (by decide)
  have hr : ((20 : ℕ) ^ a) ^ 2 < 20 ^ b := by
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by decide : 1 < (20 : ℕ)) hab
  simpa only [pow_logb_eq a b ha] using squareMatrixMultiplicationCircuitExponent_le_logb hq hr h

private theorem numerical_bound : (125 : ℝ) / 48 ≤ 3 * (Real.log 196 / Real.log 436) := by
  have hpow : (436 : ℕ) ^ 125 ≤ 196 ^ 144 := by norm_num
  have hpow' : (436 : ℝ) ^ 125 ≤ 196 ^ 144 := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpow'
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hpos : 0 < Real.log 436 := Real.log_pos (by norm_num)
  rw [← mul_div_assoc, le_div_iff₀ hpos]
  linarith

/-- **Pan's 1979 bound on the matrix multiplication exponent.** For every field $F$, the square
matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le 3 \log_{436} 196$.

Source: C15a [P1979], Pan's `3 log₄₃₆ 196` bound. -/
public theorem pan1979Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal (3 * (Real.log 196 / Real.log 436))
    := by
  intro F _
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal numerical_bound)
  have h := square_exponent_of_power_rank (a := 648000) (b := 1687500)
    (by decide) (by decide) (square_rank_bound F)
  have hratio : (1687500 : ℝ) / 648000 = 125 / 48 := by norm_num
  simpa only [Nat.cast_ofNat, hratio] using h

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace MetaMathlibExt.CarrollIdentity

@[expose] public section

open Matrix

section

variable {m : ℕ} {S : Type*} [CommRing S] (i j : Fin (m + 2))

/-- The double-deletion index type has cardinality `m`. -/
private lemma carroll_card (hij : i ≠ j) :
    Fintype.card {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} = m := by
  have h2 : Fintype.card {k : Fin (m + 2) // k = i ∨ k = j} = 2 := by
    have hf : Function.Bijective
        (fun k : Fin 2 => (⟨![i, j] k, by fin_cases k <;> simp⟩ :
          {k : Fin (m + 2) // k = i ∨ k = j})) := by
      constructor
      · intro a b hab
        have hval : ![i, j] a = ![i, j] b := congrArg Subtype.val hab
        fin_cases a <;> fin_cases b <;> simp_all
      · rintro ⟨k, hk⟩
        rcases hk with rfl | rfl
        · exact ⟨0, Subtype.ext rfl⟩
        · exact ⟨1, Subtype.ext rfl⟩
    rw [Fintype.card_congr (Equiv.ofBijective _ hf).symm, Fintype.card_fin]
  have hT : {k : Fin (m + 2) // ¬(k = i ∨ k = j)} ≃ {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => not_or)
  have hcompl := Fintype.card_subtype_compl (fun k : Fin (m + 2) => k = i ∨ k = j)
  have hTcard := Fintype.card_congr hT
  have hfin : Fintype.card (Fin (m + 2)) = m + 2 := Fintype.card_fin _
  omega

/-- Fraction-free block Schur determinant identity, uncancelled. -/
private lemma carroll_schur {T K : Type*} [DecidableEq T] [Fintype T] [DecidableEq K] [Fintype K]
    (M : Matrix T T S) (B : Matrix T K S) (Rr : Matrix K T S) (E : Matrix K K S) :
    (fromBlocks M B Rr E).det * (M.det ^ (Fintype.card T - 1) * M.det ^ Fintype.card K) =
      M.det ^ Fintype.card T * (M.det • E - Rr * M.adjugate * B).det := by
  have hMN : M * M.adjugate = M.det • (1 : Matrix T T S) := Matrix.mul_adjugate M
  have hQ : fromBlocks M B Rr E * fromBlocks M.adjugate (-(M.adjugate * B)) 0 (M.det • 1) =
      fromBlocks (M.det • 1) 0 (Rr * M.adjugate) (M.det • E - Rr * M.adjugate * B) := by
    rw [fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_zero, add_zero]
      exact hMN
    · have hMB : M * (M.adjugate * B) = M.det • B := by
        rw [← Matrix.mul_assoc, hMN, Matrix.smul_mul, Matrix.one_mul]
      rw [Matrix.mul_neg, hMB, Matrix.mul_smul, Matrix.mul_one, neg_add_cancel]
    · rw [Matrix.mul_zero, add_zero]
    · rw [show Rr * -(M.adjugate * B) = -((Rr * M.adjugate) * B) from by
          rw [Matrix.mul_neg, Matrix.mul_assoc]]
      rw [show E * (M.det • 1) = M.det • E from by rw [Matrix.mul_smul, Matrix.mul_one]]
      rw [sub_eq_add_neg, add_comm]
  calc (fromBlocks M B Rr E).det * (M.det ^ (Fintype.card T - 1) * M.det ^ Fintype.card K)
        = (fromBlocks M B Rr E).det *
          ((M.adjugate).det * (M.det • (1 : Matrix K K S)).det) := by
          rw [Matrix.det_adjugate, Matrix.det_smul, Matrix.det_one, mul_one]
      _ = ((fromBlocks M B Rr E) *
          fromBlocks M.adjugate (-(M.adjugate * B)) 0 (M.det • 1)).det := by
          rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_adjugate,
            Matrix.det_smul, Matrix.det_one, mul_one]
      _ = (fromBlocks (M.det • 1) 0 (Rr * M.adjugate)
          (M.det • E - Rr * M.adjugate * B)).det := by
          rw [hQ]
      _ = M.det ^ Fintype.card T * (M.det • E - Rr * M.adjugate * B).det := by
          rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one]

/-- Determinant of a doubly reindexed matrix, via a column permutation sign. -/
private lemma carroll_det_pair {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V]
    (A : Matrix U U S) (e₁ e₂ : V ≃ U) :
    (A.submatrix e₁ e₂).det =
      ((Equiv.Perm.sign (e₂.trans e₁.symm) : ℤ) : S) * A.det := by
  have h : A.submatrix e₁ e₂ = (A.submatrix e₁ e₁).submatrix id (e₂.trans e₁.symm) := by
    ext a b
    simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [h, Matrix.det_permute', Matrix.det_submatrix_equiv_self]

/-- Row/column splitter for single-deletion minors. -/
private def carrollSplit (p q : Fin (m + 2)) (hp : p = i ∨ p = j) (hq : q = i ∨ q = j)
    (hqp : q ≠ p) :
    Fin (m + 1) → {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} ⊕ Fin 1 :=
  fun a => if h : Fin.succAbove p a = q then Sum.inr 0
    else Sum.inl ⟨Fin.succAbove p a, by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl hqp
      · exact ⟨Fin.succAbove_ne _ _, h⟩
      · exact ⟨h, Fin.succAbove_ne _ _⟩
      · exact absurd rfl hqp⟩

private lemma carrollSplit_bijective (p q : Fin (m + 2)) (hp : p = i ∨ p = j)
    (hq : q = i ∨ q = j) (hqp : q ≠ p) :
    Function.Bijective (carrollSplit i j p q hp hq hqp) := by
  constructor
  · intro a b hab
    by_cases ha : Fin.succAbove p a = q
    · by_cases hb : Fin.succAbove p b = q
      · exact Fin.succAbove_right_injective (ha.trans hb.symm)
      · simp only [carrollSplit, dite_eq_left ha, dite_eq_right hb] at hab
        exact absurd hab Sum.inr_ne_inl
    · by_cases hb : Fin.succAbove p b = q
      · simp only [carrollSplit, dite_eq_right ha, dite_eq_left hb] at hab
        exact absurd hab Sum.inl_ne_inr
      · simp only [carrollSplit, dite_eq_right ha, dite_eq_right hb] at hab
        simp only [Sum.inl.injEq] at hab
        have h2 : Fin.succAbove p a = Fin.succAbove p b :=
          congrArg Subtype.val hab
        exact Fin.succAbove_right_injective h2
  · intro y
    cases y with
    | inl x =>
      have hxp : x.val ≠ p := by
        rcases hp with rfl | rfl
        · exact x.prop.1
        · exact x.prop.2
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hxp
      refine ⟨a, ?_⟩
      have hxq : Fin.succAbove p a ≠ q := by
        rw [ha]
        rcases hq with rfl | rfl
        · exact x.prop.1
        · exact x.prop.2
      simp only [carrollSplit, dite_eq_right hxq]
      exact congrArg Sum.inl (Subtype.ext ha)
    | inr k =>
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hqp
      refine ⟨a, ?_⟩
      simp only [carrollSplit, dite_eq_left ha]
      exact congrArg Sum.inr (Subsingleton.elim _ _)

private noncomputable def carrollSplitEquiv (p q : Fin (m + 2)) (hp : p = i ∨ p = j)
    (hq : q = i ∨ q = j) (hqp : q ≠ p) : Fin (m + 1) ≃ {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} ⊕ Fin 1 :=
  Equiv.ofBijective _ (carrollSplit_bijective i j p q hp hq hqp)

private lemma carrollSplitEquiv_inr (p q : Fin (m + 2)) (hp : p = i ∨ p = j)
    (hq : q = i ∨ q = j) (hqp : q ≠ p) (a : Fin (m + 1))
    (h : Fin.succAbove p a = q) :
    carrollSplitEquiv i j p q hp hq hqp a = Sum.inr 0 := by
  simp only [carrollSplitEquiv, Equiv.ofBijective_apply, carrollSplit, dite_eq_left h]

private lemma carrollSplitEquiv_inl (p q : Fin (m + 2)) (hp : p = i ∨ p = j)
    (hq : q = i ∨ q = j) (hqp : q ≠ p) (a : Fin (m + 1))
    (h : Fin.succAbove p a ≠ q) :
    carrollSplitEquiv i j p q hp hq hqp a =
      Sum.inl ⟨Fin.succAbove p a, by
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact absurd rfl hqp
        · exact ⟨Fin.succAbove_ne _ _, h⟩
        · exact ⟨h, Fin.succAbove_ne _ _⟩
        · exact absurd rfl hqp⟩ := by
  simp only [carrollSplitEquiv, Equiv.ofBijective_apply, carrollSplit, dite_eq_right h]

private def carrollFwd : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} ⊕ Fin 2 → Fin (m + 2) :=
  Sum.elim Subtype.val ![i, j]

private def carrollBwd :
    Fin (m + 2) → {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} ⊕ Fin 2 :=
  fun k => if h : k ≠ i ∧ k ≠ j then Sum.inl ⟨k, h⟩
    else Sum.inr (if k = i then 0 else 1)

private def carrollFull (hij : i ≠ j) :
    {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} ⊕ Fin 2 ≃ Fin (m + 2) :=
  Equiv.mk (carrollFwd i j) (carrollBwd i j) (by
    intro x
    cases x with
    | inl x =>
      have e : carrollFwd i j (Sum.inl x) = x.val := rfl
      rw [e]
      simp only [carrollBwd, dite_eq_left x.prop]
    | inr k =>
      fin_cases k <;> simp [carrollFwd, carrollBwd, hij, Ne.symm hij]) (by
    intro k
    by_cases h : k ≠ i ∧ k ≠ j
    · have e : carrollBwd i j k = Sum.inl ⟨k, h⟩ := by
        simp only [carrollBwd, dite_eq_left h]
      have e2 : carrollFwd i j (Sum.inl ⟨k, h⟩) = k := rfl
      rw [e, e2]
    · have e : carrollBwd i j k =
        Sum.inr (if k = i then (0 : Fin 2) else 1) := by
        simp only [carrollBwd, dite_eq_right h]
      rw [e]
      by_cases hki : k = i
      · simp only [ite_eq_left hki, carrollFwd, Sum.elim_inr, Matrix.cons_val_zero]
        exact hki.symm
      · have hkj : k = j := by
          have hB : ¬ k ≠ j := fun hj => h ⟨hki, hj⟩
          exact not_not.mp hB
        simp only [ite_eq_right hki, carrollFwd, Sum.elim_inr, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        exact hkj.symm)

omit [CommRing S] in
private lemma carroll_reindex_full (M : Matrix (Fin (m + 2)) (Fin (m + 2)) S) (hij : i ≠ j) :
    M.submatrix (carrollFull i j hij) (carrollFull i j hij) =
      fromBlocks (M.submatrix
          (Subtype.val : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} → Fin (m + 2))
          (Subtype.val : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} → Fin (m + 2)))
        (M.submatrix
          (Subtype.val : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} → Fin (m + 2)) ![i, j])
        (M.submatrix ![i, j]
          (Subtype.val : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} → Fin (m + 2)))
        (M.submatrix ![i, j] ![i, j]) := by
  ext x y
  cases x <;> cases y <;> rfl

/-- Over a domain, let `D` be a nonempty principal block with nonzero determinant.
For a border of size `k ≥ 1`, the bordered determinant times `D.det ^ (k - 1)` is the
corresponding minor of the fraction-free Schur complement. -/
private lemma carroll_schur_minor {ι T K : Type*} [decT : DecidableEq T] [finT : Fintype T]
    [decK : DecidableEq K] [finK : Fintype K] [domain : IsDomain S]
    (M : Matrix ι ι S) (r : T → ι) (f g : K → ι)
    (ht : 1 ≤ Fintype.card T) (hk : 1 ≤ Fintype.card K) (hΔ : (M.submatrix r r).det ≠ 0) :
    let D := M.submatrix r r
    let A := D.det • M - M.submatrix id r * D.adjugate * M.submatrix r id
    (fromBlocks D (M.submatrix r g) (M.submatrix f r) (M.submatrix f g)).det *
      D.det ^ (Fintype.card K - 1) = (A.submatrix f g).det := by
  intro D A
  have hrestrict : D.det • M.submatrix f g - M.submatrix f r * D.adjugate * M.submatrix r g =
      A.submatrix f g := by
    ext a b
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.submatrix_apply,
      id_eq]
  have h := carroll_schur D (M.submatrix r g) (M.submatrix f r) (M.submatrix f g)
  have hexp : Fintype.card T - 1 + Fintype.card K = Fintype.card K - 1 + Fintype.card T := by
    omega
  rw [hrestrict, ← pow_add, hexp, pow_add, ← mul_assoc, mul_comm (D.det ^ Fintype.card T)] at h
  exact mul_right_cancel₀ (pow_ne_zero _ hΔ) h

/-- Over a domain with nonempty common block of nonzero determinant, deleting row `p` and
column `q` leaves a determinant equal to the `(u, v)` Schur entry times the sign of the
permutation comparing the two splittings. -/
private lemma carroll_single [domain : IsDomain S] (M : Matrix (Fin (m + 2)) (Fin (m + 2)) S)
    (ht : 1 ≤ Fintype.card {k : Fin (m + 2) // k ≠ i ∧ k ≠ j})
    (hΔ : (M.submatrix
      (Subtype.val : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} → Fin (m + 2))
      (Subtype.val : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} → Fin (m + 2))).det ≠ 0)
    (p q u v : Fin (m + 2))
    (hp : p = i ∨ p = j) (hq : q = i ∨ q = j)
    (hu : u = i ∨ u = j) (hv : v = i ∨ v = j) (hpu : u ≠ p) (hqv : v ≠ q) :
    let r := (Subtype.val : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} → Fin (m + 2))
    let D := M.submatrix r r
    let A := D.det • M - M.submatrix id r * D.adjugate * M.submatrix r id
    let er := carrollSplitEquiv i j p u hp hu hpu
    let ec := carrollSplitEquiv i j q v hq hv hqv
    (M.submatrix (Fin.succAbove p) (Fin.succAbove q)).det =
      ((Equiv.Perm.sign (ec.trans er.symm) : ℤ) : S) * A u v := by
  intro r D A er ec
  let f := fun _ : Fin 1 => u
  let g := fun _ : Fin 1 => v
  have hFB : (fromBlocks D (M.submatrix r g) (M.submatrix f r) (M.submatrix f g)).submatrix er ec =
      M.submatrix (Fin.succAbove p) (Fin.succAbove q) := by
    have hrInr := carrollSplitEquiv_inr i j p u hp hu hpu
    have hrInl := carrollSplitEquiv_inl i j p u hp hu hpu
    have hcInr := carrollSplitEquiv_inr i j q v hq hv hqv
    have hcInl := carrollSplitEquiv_inl i j q v hq hv hqv
    ext a b
    simp only [er, ec, Matrix.submatrix_apply]
    by_cases ha : Fin.succAbove p a = u <;> by_cases hb : Fin.succAbove q b = v
    · rw [hrInr a ha, hcInr b hb, ha, hb]; rfl
    · rw [hrInr a ha, hcInl b hb, ha]; rfl
    · rw [hrInl a ha, hcInr b hb, hb]; rfl
    · rw [hrInl a ha, hcInl b hb]; rfl
  rw [← hFB, carroll_det_pair]
  congr 1
  simpa only [Fintype.card_fin, Nat.sub_self, pow_zero, mul_one, Matrix.det_fin_one,
    Matrix.submatrix_apply] using carroll_schur_minor M r f g ht (by simp) hΔ

private lemma carroll_zero {R : Type*} [CommRing R] (C : Matrix (Fin (0 + 2)) (Fin (0 + 2)) R)
    (a b : Fin (0 + 2)) (hab : a ≠ b) :
    Matrix.det C * Matrix.det (Matrix.submatrix C
      (Subtype.val : {k : Fin (0 + 2) // k ≠ a ∧ k ≠ b} → Fin (0 + 2))
      (Subtype.val : {k : Fin (0 + 2) // k ≠ a ∧ k ≠ b} → Fin (0 + 2))) =
    Matrix.det (Matrix.submatrix C (Fin.succAbove a) (Fin.succAbove a)) *
      Matrix.det (Matrix.submatrix C (Fin.succAbove b) (Fin.succAbove b)) -
    Matrix.det (Matrix.submatrix C (Fin.succAbove a) (Fin.succAbove b)) *
      Matrix.det (Matrix.submatrix C (Fin.succAbove b) (Fin.succAbove a)) := by
  have key2 : ∀ (x u v : Fin (0 + 2)), u ≠ v → x ≠ u → x = v := by
    intro x u v huv hxu
    have hu := u.isLt
    have hv := v.isLt
    have hx := x.isLt
    have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have hxu' : x.val ≠ u.val := fun h => hxu (Fin.ext h)
    have hxx : x.val = v.val := by omega
    exact Fin.ext hxx
  have : IsEmpty {k : Fin (0 + 2) // k ≠ a ∧ k ≠ b} :=
    ⟨fun ⟨k, h1, h2⟩ => h2 (key2 k a b hab h1)⟩
  have hsig : Function.Bijective (![a, b] : Fin 2 → Fin (0 + 2)) := by
    constructor
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all
    · intro k
      by_cases hka : k = a
      · exact ⟨0, by simp only [hka, Matrix.cons_val_zero]⟩
      · exact ⟨1, by
          have hkb : k = b := key2 k a b hab hka
          simp only [hkb, Matrix.cons_val_one, Matrix.cons_val_zero]⟩
  have hC2 : Matrix.det C = C a a * C b b - C a b * C b a := by
    have e := Matrix.det_submatrix_equiv_self
      (Equiv.ofBijective (![a, b] : Fin 2 → Fin (0 + 2)) hsig) C
    rw [Matrix.det_fin_two] at e
    exact e.symm
  have hTdet : Matrix.det (Matrix.submatrix C
      (Subtype.val : {k : Fin (0 + 2) // k ≠ a ∧ k ≠ b} → Fin (0 + 2))
      (Subtype.val : {k : Fin (0 + 2) // k ≠ a ∧ k ≠ b} → Fin (0 + 2))) = 1 :=
    Matrix.det_isEmpty
  have ea : Fin.succAbove a 0 = b := key2 _ _ _ hab (Fin.succAbove_ne a 0)
  have eb : Fin.succAbove b 0 = a := key2 _ _ _ (Ne.symm hab) (Fin.succAbove_ne b 0)
  rw [hTdet, mul_one, hC2]
  simp only [Matrix.det_fin_one, Matrix.submatrix_apply]
  rw [ea, eb]
  ring

private lemma carroll_domain (M : Matrix (Fin (m + 2)) (Fin (m + 2)) S) [IsDomain S]
    (hij : i ≠ j) (hm : 1 ≤ m)
    (hΔ : (M.submatrix
      (Subtype.val : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} → Fin (m + 2))
      (Subtype.val : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} → Fin (m + 2))).det ≠ 0) :
    M.det * (M.submatrix
      (Subtype.val : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} → Fin (m + 2))
      (Subtype.val : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} → Fin (m + 2))).det =
    (M.submatrix (Fin.succAbove i) (Fin.succAbove i)).det *
      (M.submatrix (Fin.succAbove j) (Fin.succAbove j)).det -
    (M.submatrix (Fin.succAbove i) (Fin.succAbove j)).det *
      (M.submatrix (Fin.succAbove j) (Fin.succAbove i)).det := by
  let r := (Subtype.val : {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} → Fin (m + 2))
  let D := M.submatrix r r
  let A := D.det • M - M.submatrix id r * D.adjugate * M.submatrix r id
  have ht : 1 ≤ Fintype.card {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} := by
    rw [carroll_card i j hij]
    exact hm
  have hfull : M.det * D.det = (A.submatrix ![i, j] ![i, j]).det := by
    rw [← Matrix.det_submatrix_equiv_self (carrollFull i j hij) M, carroll_reindex_full]
    simpa only [Fintype.card_fin, show 2 - 1 = 1 by rfl, pow_one] using
      carroll_schur_minor M r ![i, j] ![i, j] ht (by simp) hΔ
  have hII := carroll_single i j M ht hΔ i i j j (Or.inl rfl) (Or.inl rfl)
    (Or.inr rfl) (Or.inr rfl) hij.symm hij.symm
  have hJJ := carroll_single i j M ht hΔ j j i i (Or.inr rfl) (Or.inr rfl)
    (Or.inl rfl) (Or.inl rfl) hij hij
  have hIJ := carroll_single i j M ht hΔ i j j i (Or.inl rfl) (Or.inr rfl)
    (Or.inr rfl) (Or.inl rfl) hij.symm hij
  have hJI := carroll_single i j M ht hΔ j i i j (Or.inr rfl) (Or.inl rfl)
    (Or.inl rfl) (Or.inr rfl) hij hij.symm
  -- The off-diagonal permutations are inverses, so their signs cancel in the product.
  let e₁ := carrollSplitEquiv i j i j (Or.inl rfl) (Or.inr rfl) hij.symm
  let e₂ := carrollSplitEquiv i j j i (Or.inr rfl) (Or.inl rfl) hij
  have hsign : ((Equiv.Perm.sign (e₂.trans e₁.symm) : ℤ) : S) *
      ((Equiv.Perm.sign (e₁.trans e₂.symm) : ℤ) : S) = 1 := by
    have hinv : (e₂.trans e₁.symm) * (e₁.trans e₂.symm) = (1 : Equiv.Perm (Fin (m + 1))) :=
      mul_inv_cancel (e₂.trans e₁.symm)
    rw [← Int.cast_mul, ← Units.val_mul, ← Equiv.Perm.sign_mul, hinv, Equiv.Perm.sign_one,
      Units.val_one, Int.cast_one]
  rw [hfull, Matrix.det_fin_two, hII, hJJ, hIJ, hJI]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Equiv.self_trans_symm, Equiv.Perm.sign_refl, Units.val_one, Int.cast_one, one_mul]
  rw [mul_mul_mul_comm _ (A j i) _ (A i j), hsign, one_mul, mul_comm (A j j), mul_comm (A j i)]

/-- Carroll identity for `m ≥ 1` over any commutative ring, via universal
reduction to the generic integral matrix. -/
private lemma carroll_succ (m : ℕ) (hm : 1 ≤ m) (R : Type*) [CommRing R]
    (C : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (a b : Fin (m + 2)) (hab : a ≠ b) :
    Matrix.det C * Matrix.det (Matrix.submatrix C
      (Subtype.val : {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} → Fin (m + 2))
      (Subtype.val : {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} → Fin (m + 2))) =
    Matrix.det (Matrix.submatrix C (Fin.succAbove a) (Fin.succAbove a)) *
      Matrix.det (Matrix.submatrix C (Fin.succAbove b) (Fin.succAbove b)) -
    Matrix.det (Matrix.submatrix C (Fin.succAbove a) (Fin.succAbove b)) *
      Matrix.det (Matrix.submatrix C (Fin.succAbove b) (Fin.succAbove a)) := by
  set G : Matrix (Fin (m + 2)) (Fin (m + 2))
      (MvPolynomial (Fin (m + 2) × Fin (m + 2)) ℤ) :=
    Matrix.mvPolynomialX _ _ ℤ with hG
  have hΔG : (G.submatrix
      (Subtype.val : {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} → Fin (m + 2))
      (Subtype.val : {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} → Fin (m + 2))).det ≠ 0 := by
    intro h0
    have hmap : (MvPolynomial.eval (fun p : Fin (m + 2) × Fin (m + 2) =>
          if p.1 = p.2 then (1 : ℤ) else 0)).mapMatrix
        (G.submatrix
          (Subtype.val : {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} → Fin (m + 2))
          (Subtype.val : {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} → Fin (m + 2))) =
        (1 : Matrix {k : Fin (m + 2) // k ≠ a ∧ k ≠ b}
          {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} ℤ) := by
      ext x y
      simp only [hG, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Matrix.mvPolynomialX_apply, MvPolynomial.eval_X, Matrix.one_apply]
      change (if x.val = y.val then (1 : ℤ) else 0) = if x = y then 1 else 0
      by_cases h : x = y
      · subst h
        simp
      · have hv : x.val ≠ y.val := fun he => h (Subtype.ext he)
        rw [ite_eq_right hv, ite_eq_right h]
    have heval : MvPolynomial.eval (fun p : Fin (m + 2) × Fin (m + 2) =>
          if p.1 = p.2 then (1 : ℤ) else 0) ((G.submatrix
        (Subtype.val : {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} → Fin (m + 2))
        (Subtype.val : {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} → Fin (m + 2))).det) = 1 := by
      rw [RingHom.map_det, hmap, Matrix.det_one]
    rw [h0, map_zero] at heval
    exact zero_ne_one heval
  have hGen := carroll_domain a b G hab hm hΔG
  set φ : MvPolynomial (Fin (m + 2) × Fin (m + 2)) ℤ →ₐ[ℤ] R :=
    MvPolynomial.aeval (fun p : Fin (m + 2) × Fin (m + 2) => C p.1 p.2) with hφ
  have hC := congrArg φ hGen
  simp only [map_mul, map_sub] at hC
  have eFull : φ G.det = C.det := by
    rw [hφ, hG, AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval]
  have eD : φ (G.submatrix
      (Subtype.val : {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} → Fin (m + 2))
      (Subtype.val : {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} → Fin (m + 2))).det =
      (C.submatrix
      (Subtype.val : {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} → Fin (m + 2))
      (Subtype.val : {k : Fin (m + 2) // k ≠ a ∧ k ≠ b} → Fin (m + 2))).det := by
    rw [hφ, hG, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map,
      ← AlgHom.mapMatrix_apply, Matrix.mvPolynomialX_mapMatrix_aeval]
  have eII : φ (G.submatrix (Fin.succAbove a) (Fin.succAbove a)).det =
      (C.submatrix (Fin.succAbove a) (Fin.succAbove a)).det := by
    rw [hφ, hG, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map,
      ← AlgHom.mapMatrix_apply, Matrix.mvPolynomialX_mapMatrix_aeval]
  have eJJ : φ (G.submatrix (Fin.succAbove b) (Fin.succAbove b)).det =
      (C.submatrix (Fin.succAbove b) (Fin.succAbove b)).det := by
    rw [hφ, hG, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map,
      ← AlgHom.mapMatrix_apply, Matrix.mvPolynomialX_mapMatrix_aeval]
  have eIJ : φ (G.submatrix (Fin.succAbove a) (Fin.succAbove b)).det =
      (C.submatrix (Fin.succAbove a) (Fin.succAbove b)).det := by
    rw [hφ, hG, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map,
      ← AlgHom.mapMatrix_apply, Matrix.mvPolynomialX_mapMatrix_aeval]
  have eJI : φ (G.submatrix (Fin.succAbove b) (Fin.succAbove a)).det =
      (C.submatrix (Fin.succAbove b) (Fin.succAbove a)).det := by
    rw [hφ, hG, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map,
      ← AlgHom.mapMatrix_apply, Matrix.mvPolynomialX_mapMatrix_aeval]
  rw [eFull, eD, eII, eJJ, eIJ, eJI] at hC
  exact hC

end

/-- **Carroll (Desnanot–Jacobi) identity.** Let $R$ be a commutative ring, let $n$ be a natural
number, and let $C$ be an $(n + 2) \times (n + 2)$ matrix over $R$. For indices $a$ and $b$,
write $C^{a}_{b}$ for the $(n + 1) \times (n + 1)$ matrix obtained from $C$ by deleting row $a$
and column $b$. Let $i \ne j$ be distinct indices and let $C^{ij}_{ij}$ be the $n \times n$
matrix obtained from $C$ by deleting rows $i$ and $j$ and columns $i$ and $j$. Then

$$\det C \cdot \det C^{ij}_{ij} = \det C^{i}_{i} \det C^{j}_{j} - \det C^{i}_{j} \det C^{j}_{i}.$$

For $n = 0$ the matrix $C^{ij}_{ij}$ is empty and its determinant is $1$.

Source: Charles Delorme and Guillermo Pineda-Villavicencio, "Quadratic Form
Representations via Generalized Continuants", Journal of Integer Sequences 18
(2015), Article 15.6.4, displayed lemma lines 133–142.
Stable source URL: https://cs.uwaterloo.ca/journals/JIS/VOL18/Pineda/pin2.tex
Verified source-file SHA-256:
`ce4b0fb99a549cee767baa4defe39148a2cfa410e48b8919e20efcecb26a7169`.
Verified normalized no-final-newline span SHA-256:
`26bf5c11571feef0d9bbd84618b3819749cd8e8e2bd83239b235cdc627030542`.
The source cites C. L. Dodgson, "Condensation of determinants, being a new and
brief method for computing their arithmetical values", Proc. Roy. Soc. Lond. 15
(1866), 150–155.
Proves `Wanted` entry `carroll_identity`.
-/
theorem carroll_identity
    (n : ℕ) (R : Type _) [CommRing R]
    (C : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (i j : Fin (n + 2)) (hij : i ≠ j) :
    Matrix.det C * Matrix.det (Matrix.submatrix C
      (Subtype.val : {k : Fin (n + 2) // k ≠ i ∧ k ≠ j} → Fin (n + 2))
      (Subtype.val : {k : Fin (n + 2) // k ≠ i ∧ k ≠ j} → Fin (n + 2))) =
    Matrix.det (Matrix.submatrix C (Fin.succAbove i) (Fin.succAbove i)) *
      Matrix.det (Matrix.submatrix C (Fin.succAbove j) (Fin.succAbove j)) -
    Matrix.det (Matrix.submatrix C (Fin.succAbove i) (Fin.succAbove j)) *
      Matrix.det (Matrix.submatrix C (Fin.succAbove j) (Fin.succAbove i)) := by
  cases n with
  | zero => exact carroll_zero C i j hij
  | succ k => exact carroll_succ _ (by omega) R C i j hij

end

end MetaMathlibExt.CarrollIdentity

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# A simultaneous Hermitian generating partner

Finitely many nonscalar matrices can share a Hermitian second generator, even when each pair
uses a different additive offset. Word coordinates give polynomial certificates for generation.
-/

namespace Matrix.GeneratingPartner

open Finset Algebra Polynomial

private abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R
private abbrev Poly (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ
private abbrev entries {n : ℕ} {R : Type*} (A : Mat n R) := fun p : Fin n × Fin n => A p.1 p.2
private abbrev gen {n : ℕ} (A B : Mat n ℂ) := Algebra.adjoin ℂ {A, B}
private abbrev NS {n : ℕ} (A : Mat n ℂ) := ∀ z : ℂ, A ≠ z • 1

private theorem two_slots {n : ℕ} {i j a b : Fin n} (h : i ≠ j) (h' : a ≠ b) :
    ∃ e : Equiv.Perm (Fin n), e i = a ∧ e j = b := by
  let s := Equiv.swap i a
  have hi : s i = a := Equiv.swap_apply_left ..
  have hj : s j ≠ a := fun hh => h (s.injective (hi.trans hh.symm))
  refine ⟨s.trans (Equiv.swap (s j) b), ?_, ?_⟩
  · simp [hi, Equiv.swap_apply_of_ne_of_ne hj.symm h']
  · simp

-- One shear suffices when the original matrix is diagonal but not scalar.
private theorem one_slot {n : ℕ} (A : Mat n ℂ) (ha : NS A) :
    ∃ (S T : Mat n ℂ) (a b : Fin n), S * T = 1 ∧ T * S = 1 ∧ a ≠ b ∧ (T * A * S) a b ≠ 0 := by
  classical
  by_cases off : ∃ a b, a ≠ b ∧ A a b ≠ 0
  · obtain ⟨a, b, hn, he⟩ := off; exact ⟨1, 1, a, b, by simp, by simp, hn, by simpa using he⟩
  push Not at off
  have hdiag : A = diagonal (fun i => A i i) := by
    ext i j; by_cases h : i = j <;> simp [h, off]
  have diff : ∃ a b, A a a ≠ A b b := by
    by_contra! eq
    cases isEmpty_or_nonempty (Fin n) with
    | inl hem => exact ha 0 (Subsingleton.elim ..)
    | inr hne =>
      let a := Classical.choice hne
      apply ha (A a a); ext i j; by_cases h : i = j
      · subst j; simp [eq i a]
      · simp [off i j h, h]
  obtain ⟨a, b, hd⟩ := diff
  have hn : a ≠ b := fun e => hd (e ▸ rfl)
  let E : Mat n ℂ := single a b 1
  have hE : E * E = 0 := single_mul_single_of_ne 1 a b a hn.symm 1
  have hEA : E * A = A b b • E := by
    conv_lhs => rw [hdiag]
    ext i j; by_cases h : a = i <;> by_cases e : b = j <;>
      simp [E, mul_diagonal, single, h, e]
  have hAE : A * E = A a a • E := by
    conv_lhs => rw [hdiag]
    ext i j; by_cases h : a = i <;> by_cases e : b = j <;>
      simp [E, diagonal_mul, single, h, e]
  refine ⟨1 + E, 1 - E, a, b, ?_, ?_, hn, ?_⟩
  · simp [add_mul, mul_sub, hE]
  · simp [sub_mul, mul_add, hE]
  · simp only [sub_mul, one_mul, mul_add, mul_one, hEA, hAE, smul_mul_assoc, hE, smul_zero,
      sub_zero, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, off a b hn]
    simpa [E, sub_eq_add_neg, add_comm] using (sub_ne_zero.mpr hd)

private theorem conjugate_slot {n : ℕ} (A : Mat n ℂ) (ha : NS A) {i j : Fin n} (hn : i ≠ j) :
    ∃ S T : Mat n ℂ, S * T = 1 ∧ T * S = 1 ∧ (T * A * S) i j ≠ 0 := by
  obtain ⟨S, T, a, b, hs, ht, hab, hv⟩ := one_slot A ha
  obtain ⟨e, hi, hj⟩ := two_slots hn hab
  let P := e.permMatrix ℂ
  let Q := (e⁻¹).permMatrix ℂ
  have hp : P * Q = 1 := by simp [P, Q, ← permMatrix_mul]
  have hq : Q * P = 1 := by simp [P, Q, ← permMatrix_mul]
  refine ⟨S * Q, P * T, ?_, ?_, ?_⟩
  · calc (S * Q) * (P * T) = S * (Q * P) * T := by simp only [Matrix.mul_assoc]
         _ = 1 := by simp [hq, hs]
  · calc (P * T) * (S * Q) = P * (T * S) * Q := by simp only [Matrix.mul_assoc]
         _ = 1 := by simp [ht, hp]
  · rw [show P * T * A * (S * Q) = P * (T * A * S) * Q by simp only [Matrix.mul_assoc]]
    change ((e.toPEquiv.toMatrix : Mat n ℂ) * (T * A * S) *
      (e.symm.toPEquiv.toMatrix : Mat n ℂ)) i j ≠ 0
    simpa only [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply,
      Equiv.symm_symm, id_eq, hi, hj] using hv

private noncomputable abbrev generic {n : ℕ} := mvPolynomialX (Fin n) (Fin n) ℂ
private noncomputable abbrev constM {n : ℕ} (A : Mat n ℂ) : Mat n (Poly n) := A.map MvPolynomial.C
private noncomputable abbrev numer {n : ℕ} (A : Mat n ℂ) : Mat n (Poly n) :=
  generic.adjugate * constM A * generic

private theorem eval_constM {n : ℕ} (A S : Mat n ℂ) :
    (MvPolynomial.eval (entries S)).mapMatrix (constM A) = A := by ext; simp [constM]

private theorem eval_numer {n : ℕ} (A S : Mat n ℂ) (i j : Fin n) :
    MvPolynomial.eval (entries S) (numer A i j) = (S.adjugate * A * S) i j := by
  let φ := MvPolynomial.eval (entries S)
  have hX : φ.mapMatrix generic = S := mvPolynomialX_mapMatrix_eval S
  change φ.mapMatrix (generic.adjugate * constM A * generic) i j = _
  rw [map_mul, map_mul, φ.map_adjugate, hX, eval_constM]

private theorem adj_mul_factor {n : ℕ} (S T : Mat n ℂ) (h : S * T = 1) :
    S.adjugate = S.det • T := by
  calc S.adjugate = S.adjugate * (S * T) := by rw [h, Matrix.mul_one]
       _ = _ := by rw [← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, Matrix.one_mul]

private theorem generic_basis {n : ℕ} (A : Mat n ℂ) (ha : NS A) :
    ∃ S T : Mat n ℂ, S * T = 1 ∧ T * S = 1 ∧ ∀ i j, i ≠ j → (T * A * S) i j ≠ 0 := by
  classical
  let edges := (univ : Finset (Fin n × Fin n)).filter fun e => e.1 ≠ e.2
  let F : Poly n := generic.det * ∏ e ∈ edges, numer A e.1 e.2
  have hF : F ≠ 0 := by
    apply mul_ne_zero (det_mvPolynomialX_ne_zero (Fin n) ℂ); apply prod_ne_zero_iff.mpr
    rintro ⟨i, j⟩ he hz
    obtain ⟨S, T, hs, _, ht⟩ := conjugate_slot A ha (mem_filter.mp he).2
    have hd : S.det ≠ 0 := by
      have heq := congrArg det hs; rw [det_mul, det_one] at heq
      exact left_ne_zero_of_mul_eq_one heq
    have h := eval_numer A S i j
    rw [hz, map_zero, adj_mul_factor S T hs, smul_mul_assoc, smul_mul_assoc, Matrix.smul_apply,
      smul_eq_mul] at h
    exact (mul_ne_zero hd ht) h.symm
  have ex : ∃ z, MvPolynomial.eval z F ≠ 0 := by
    by_contra! hh; exact hF (MvPolynomial.funext fun z => by simp [hh])
  obtain ⟨z, hz⟩ := ex
  let S : Mat n ℂ := of fun i j => z (i, j)
  change MvPolynomial.eval (entries S) F ≠ 0 at hz
  rw [show F = _ from rfl, map_mul, map_prod] at hz
  have hd : S.det ≠ 0 := by
    have hh := left_ne_zero_of_mul hz
    rw [RingHom.map_det, mvPolynomialX_mapMatrix_eval] at hh; exact hh
  have hs := mul_nonsing_inv S hd.isUnit
  refine ⟨S, S⁻¹, hs, nonsing_inv_mul S hd.isUnit, ?_⟩
  intro i j hn
  have he := prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) (i, j) (mem_filter.mpr ⟨mem_univ _, hn⟩)
  rw [eval_numer, adj_mul_factor S S⁻¹ hs, smul_mul_assoc, smul_mul_assoc, Matrix.smul_apply,
    smul_eq_mul] at he
  exact right_ne_zero_of_mul he

private theorem diagonal_partner {n : ℕ} (A : Mat n ℂ) (h : ∀ i j, i ≠ j → A i j ≠ 0) :
    ∃ D : Mat n ℂ, gen A D = ⊤ := by
  classical
  let d (i : Fin n) : ℂ := i.val
  have hd : Function.Injective d := by
    intro i j e; apply Fin.ext; change (i.val : ℂ) = j.val at e; exact_mod_cast e
  let D := diagonal d
  let U := gen A D
  have ha : A ∈ U := Algebra.subset_adjoin (Set.mem_insert ..)
  have hb : D ∈ U := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hii (i : Fin n) : single i i (1 : ℂ) ∈ U := by
    let p := Lagrange.basis univ d i
    have he : aeval D p = single i i 1 := by
      let g : (Fin n → ℂ) →ₐ[ℂ] Mat n ℂ := diagonalAlgHom ℂ
      change aeval (g d) p = _; rw [aeval_algHom_apply, aeval_pi_apply]
      ext j k; change diagonal (fun l => p.eval (d l)) j k = _
      by_cases e : j = k
      · subst k; rw [diagonal_apply_eq]; by_cases hji : i = j
        · subst j
          rw [show p.eval (d i) = 1 from Lagrange.eval_basis_self hd.injOn (mem_univ _)]; simp
        · rw [show p.eval (d j) = 0 from Lagrange.eval_basis_of_ne hji (mem_univ _)]
          simp [single, hji]
      · simp [diagonal_apply_ne _ e, single]; aesop
    rw [← he]; exact (Algebra.adjoin_le (show {D} ⊆ (U : Set _) by simpa using hb))
      (p.aeval_mem_adjoin_singleton _ _)
  have hij (i j : Fin n) : single i j (1 : ℂ) ∈ U := by
    by_cases e : i = j
    · exact e ▸ hii j
    · have he := U.mul_mem (U.mul_mem (hii i) ha) (hii j)
      rw [single_mul_mul_single, one_mul, mul_one] at he
      simpa only [smul_single, smul_eq_mul, inv_mul_cancel₀ (h i j e)] using
        (SMulMemClass.smul_mem ((A i j)⁻¹) he)
  refine ⟨D, top_unique ?_⟩; intro X _; rw [matrix_eq_sum_single X]
  apply sum_mem; intro i _; apply sum_mem; intro j _
  simpa only [smul_single, smul_eq_mul, mul_one] using SMulMemClass.smul_mem (X i j) (hij i j)

private def conjugation {n : ℕ} (S T : Mat n ℂ) (hs : S * T = 1) (ht : T * S = 1) :
    Mat n ℂ →ₐ[ℂ] Mat n ℂ where
  toFun X := S * X * T
  map_one' := by simp [hs]
  map_mul' X Y := by
    calc S * (X * Y) * T = S * X * (T * S) * Y * T := by simp [ht, Matrix.mul_assoc]
         _ = _ := by simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' X Y := by simp [mul_add, add_mul]
  commutes' z := by simp [Algebra.algebraMap_eq_smul_one, hs]

private theorem complex_partner {n : ℕ} (A : Mat n ℂ) (ha : NS A) : ∃ Y, gen A Y = ⊤ := by
  obtain ⟨S, T, hs, ht, h⟩ := generic_basis A ha
  obtain ⟨D, hD⟩ := diagonal_partner _ h
  let f := conjugation S T hs ht
  have surj : Function.Surjective f := fun X => ⟨T * X * S, by
    change S * (T * X * S) * T = X
    calc _ = (S * T) * X * (S * T) := by simp only [Matrix.mul_assoc]
         _ = _ := by simp [hs]⟩
  have hf : f (T * A * S) = A := by
    change S * (T * A * S) * T = A
    calc _ = (S * T) * A * (S * T) := by simp only [Matrix.mul_assoc]
         _ = _ := by simp [hs]
  refine ⟨f D, ?_⟩
  have he := AlgHom.map_adjoin f ({T * A * S, D} : Set (Mat n ℂ))
  change (gen (T * A * S) D).map f = _ at he
  have htop : (⊤ : Subalgebra ℂ _).map f = ⊤ := by
    apply top_unique; intro X _; obtain ⟨Y, rfl⟩ := surj X; exact ⟨Y, trivial, rfl⟩
  rw [hD, htop, Set.image_insert_eq, Set.image_singleton, hf] at he
  exact he.symm

/-- **Words in two matrices.** Evaluate a list from left to right, using the first matrix for
`true` and the second for `false`. The empty word represents the identity matrix. -/
@[expose] public def word {R : Type*} [Semiring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    List Bool → Matrix (Fin n) (Fin n) R
  | [] => 1
  | s :: w => (if s then A else B) * word A B w

private abbrev words {n : ℕ} (A B : Mat n ℂ) (l : ℕ) :=
  Submodule.span ℂ (Set.range fun w : {w : List Bool // w.length ≤ l} => word A B w.val)

private theorem word_mem {n : ℕ} (A B : Mat n ℂ) (w : List Bool) : word A B w ∈ gen A B := by
  induction w with
  | nil => exact one_mem _
  | cons s w ih =>
    apply mul_mem _ ih; apply Algebra.subset_adjoin; cases s <;> simp

private theorem words_le {n : ℕ} (A B : Mat n ℂ) (l : ℕ) : words A B l ≤ (gen A B).toSubmodule := by
  apply Submodule.span_le.mpr; rintro _ ⟨w, rfl⟩; exact word_mem A B w.val

private theorem mono {n : ℕ} (A B : Mat n ℂ) {l k : ℕ} (h : l ≤ k) : words A B l ≤ words A B k := by
  apply Submodule.span_mono; rintro _ ⟨w, rfl⟩; exact ⟨⟨w.val, w.prop.trans h⟩, rfl⟩

private theorem plateau {n : ℕ} (A B : Mat n ℂ) (l : ℕ) (hp : words A B l = words A B (l + 1)) :
    words A B l = (gen A B).toSubmodule := by
  apply le_antisymm (words_le ..); intro X hX
  have he (s : Bool) {Y} (hy : Y ∈ words A B l) : (if s then A else B) * Y ∈ words A B l := by
    rw [hp]; induction hy using Submodule.span_induction with
    | mem M h =>
      obtain ⟨⟨w, hw⟩, rfl⟩ := h
      exact Submodule.subset_span ⟨⟨s :: w, by simp; omega⟩, rfl⟩
    | zero => simp
    | add _ _ _ _ h g => simpa only [mul_add] using add_mem h g
    | smul r _ _ h => simpa only [mul_smul_comm] using (words A B (l + 1)).smul_mem r h
  have one : (1 : Mat n ℂ) ∈ words A B l := Submodule.subset_span ⟨⟨[], by simp⟩, rfl⟩
  let U : Subalgebra ℂ (Mat n ℂ) := {
    carrier := {M | ∀ Y ∈ words A B l, M * Y ∈ words A B l}
    algebraMap_mem' r Y hy := by
      simpa [Algebra.algebraMap_eq_smul_one] using (words A B l).smul_mem r hy
    add_mem' ha hb Y hy := by rw [add_mul]; exact add_mem (ha _ hy) (hb _ hy)
    mul_mem' ha hb Y hy := by rw [Matrix.mul_assoc]; exact ha _ (hb _ hy) }
  have hle : gen A B ≤ U := Algebra.adjoin_le (by
    rintro Y (rfl | rfl)
    · exact fun Z hz => he true hz
    · exact fun Z hz => he false hz)
  have hx : ∀ Y ∈ words A B l, X * Y ∈ words A B l := hle hX
  simpa using hx 1 one

private theorem bound_spans {n : ℕ} (A B : Mat n ℂ) (hg : gen A B = ⊤) :
    words A B (n * n - 1) = ⊤ := by
  classical
  have hd : Module.finrank ℂ (Mat n ℂ) = n * n := by simp [Mat, Module.finrank_matrix]
  have grow (l : ℕ) (hn : words A B l ≠ ⊤) : l + 1 ≤ Module.finrank ℂ (words A B l) := by
    induction l with
    | zero =>
      by_contra! hz
      have hbot : words A B 0 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have he : (1 : Mat n ℂ) ∈ words A B 0 := Submodule.subset_span ⟨⟨[], by simp⟩, rfl⟩
      rw [hbot, Submodule.mem_bot] at he
      apply hn; apply top_unique; intro M _
      rw [show M = 0 by simpa [he] using (Matrix.one_mul M).symm]; exact zero_mem _
    | succ l ih =>
      have hle := mono A B (Nat.le_succ l)
      have hlt : words A B l < words A B (l + 1) := lt_of_le_of_ne hle (fun e => hn (by
        rw [← e, plateau A B l e, hg]; rfl))
      have h₁ := ih (fun e => hn (top_unique (e ▸ hle)))
      have h₂ := Submodule.finrank_lt_finrank_of_lt hlt; omega
  by_contra hn
  have h₁ := grow _ hn
  have h₂ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [finrank_top, hd] at h₂; omega

private abbrev Idx (n : ℕ) := Fin n × Fin n
private def flat (n : ℕ) : Mat n ℂ ≃ₗ[ℂ] (Idx n → ℂ) where
  toFun A := entries A
  invFun f := of fun i j => f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def wordRows {n : ℕ} {R : Type*} [CommRing R] (A B : Mat n R) (w : Idx n → List Bool) :
    Matrix (Idx n) (Idx n) R := of fun i j => word A B (w i) j.1 j.2

private theorem det_iff {n : ℕ} (A B : Mat n ℂ) (w : Idx n → List Bool) :
    (wordRows A B w).det ≠ 0 ↔ LinearIndependent ℂ (fun i => word A B (w i)) := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
  exact (flat n).toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr (flat n).injective)

private theorem certificate {n : ℕ} (A B : Mat n ℂ) : gen A B = ⊤ ↔
    ∃ w : Idx n → List Bool, (∀ i, (w i).length ≤ n * n - 1) ∧ (wordRows A B w).det ≠ 0 := by
  classical
  constructor
  · intro hg
    let W := {w : List Bool // w.length ≤ n * n - 1}
    let vals (w : W) := word A B w.val
    obtain ⟨κ, g, _, hspan, hind⟩ := exists_linearIndependent' ℂ vals
    have : Finite κ := hind.finite
    let _ := Fintype.ofFinite κ
    have htop : Submodule.span ℂ (Set.range (vals ∘ g)) = ⊤ := hspan.trans (bound_spans A B hg)
    have hc := finrank_span_eq_card hind
    rw [htop, finrank_top] at hc
    let e : Idx n ≃ κ := Fintype.equivOfCardEq (by simpa [Idx, Mat, Module.finrank_matrix] using hc)
    exact ⟨fun i => (g (e i)).val, fun i => (g (e i)).prop,
      (det_iff ..).mpr (hind.comp _ e.injective)⟩
  · rintro ⟨w, _, hw⟩
    have htop := ((det_iff ..).mp hw).span_eq_top_of_card_eq_finrank'
      (by simp [Idx, Module.finrank_matrix])
    have hle : Submodule.span ℂ (Set.range fun i => word A B (w i)) ≤ (gen A B).toSubmodule := by
      apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩; exact word_mem A B _
    rw [htop] at hle; exact top_unique (fun X _ => hle (Submodule.mem_top : X ∈ ⊤))

-- In symmetric and alternating coordinates these multipliers are 1 and i, respectively.
private noncomputable def α : ℂ := (1 + Complex.I) / 2
private noncomputable def β : ℂ := (1 - Complex.I) / 2
private noncomputable def mix {n : ℕ} (Z : Mat n ℂ) := α • Z + β • Zᵀ
private noncomputable def undo {n : ℕ} (Y : Mat n ℂ) := β • Y + α • Yᵀ

private theorem mix_undo {n : ℕ} (Y : Mat n ℂ) : mix (undo Y) = Y := by
  have h₁ : α * β + β * α = 1 := by simp [α, β]; ring_nf; norm_num
  have h₂ : α * α + β * β = 0 := by simp [α, β]; ring_nf; norm_num
  ext i j; change α * (β * Y i j + α * Y j i) + β * (β * Y j i + α * Y i j) = Y i j
  calc _ = (α * β + β * α) * Y i j + (α * α + β * β) * Y j i := by ring
       _ = _ := by rw [h₁, h₂]; ring

private theorem mix_real {n : ℕ} (z : Idx n → ℂ) (hz : ∀ i, z i ∈ Set.range Complex.ofReal) :
    (mix (of fun i j => z (i, j))).IsHermitian := by
  have hc (i) : star (z i) = z i := by obtain ⟨r, hr⟩ := hz i; rw [← hr]; simp
  ext i j; change star (α * z (j, i) + β * z (i, j)) = α * z (i, j) + β * z (j, i)
  have ha : star α = β := by simp [α, β, sub_eq_add_neg]
  have hb : star β = α := by rw [← ha, star_star]
  rw [star_add, star_mul, star_mul, ha, hb, hc, hc]; ring

private noncomputable abbrev genericH (n : ℕ) : Mat n (Poly n) :=
  (MvPolynomial.C α : Poly n) • (generic : Mat n (Poly n)) +
    (MvPolynomial.C β : Poly n) • (generic : Mat n (Poly n))ᵀ

private theorem eval_H {n : ℕ} (Z : Mat n ℂ) :
    (MvPolynomial.eval (entries Z)).mapMatrix (genericH n) = mix Z := by
  ext i j; change MvPolynomial.eval (entries Z)
    (MvPolynomial.C α * MvPolynomial.X (i, j) + MvPolynomial.C β * MvPolynomial.X (j, i)) = _
  simp [mix, entries]

private theorem eval_word {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A B : Mat n R) (w : List Bool) : f.mapMatrix (word A B w) =
      word (f.mapMatrix A) (f.mapMatrix B) w := by
  induction w with
  | nil => exact map_one _
  | cons s w ih => cases s <;> simp [word, map_mul, ih]

private noncomputable abbrev minor {n : ℕ} (A C : Mat n ℂ) (w : Idx n → List Bool) : Poly n :=
  (wordRows (constM A) (genericH n + constM C) w).det

private theorem eval_minor {n : ℕ} (A C Z : Mat n ℂ) (w : Idx n → List Bool) :
    MvPolynomial.eval (entries Z) (minor A C w) = (wordRows A (mix Z + C) w).det := by
  let f := MvPolynomial.eval (entries Z)
  rw [minor, RingHom.map_det]; congr 1; ext i j
  change f.mapMatrix (word (constM A) (genericH n + constM C) (w i)) j.1 j.2 = _
  rw [eval_word, map_add, eval_constM, eval_constM, eval_H]; rfl

private theorem family {n : ℕ} {J : Type*} [Finite J] (A C : J → Mat n ℂ) (h : ∀ j, NS (A j)) :
    ∃ H : Mat n ℂ, H.IsHermitian ∧ ∀ j, gen (A j) (H + C j) = ⊤ := by
  classical
  let _ := Fintype.ofFinite J
  choose Y hy using fun j => complex_partner (A j) (h j)
  choose w hw hd using fun j => (certificate _ _).mp (hy j)
  have hpoly (j) : minor (A j) (C j) (w j) ≠ 0 := by
    intro hz; have he := eval_minor (A j) (C j) (undo (Y j - C j)) (w j)
    rw [hz, map_zero, mix_undo, sub_add_cancel] at he; exact hd j he.symm
  let F := ∏ j, minor (A j) (C j) (w j)
  have hF : F ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hpoly j
  have hinf : (Set.range Complex.ofReal).Infinite :=
    Set.infinite_range_of_injective Complex.ofReal_injective
  have ex : ∃ z : Idx n → ℂ, (∀ i, z i ∈ Set.range Complex.ofReal) ∧ MvPolynomial.eval z F ≠ 0 := by
    by_contra! hall; apply hF; apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
      (fun _ => hinf); intro z hz; simpa using hall z (fun i => hz i (Set.mem_univ _))
  obtain ⟨z, hr, hz⟩ := ex
  let Z : Mat n ℂ := of fun i j => z (i, j)
  refine ⟨mix Z, mix_real z hr, fun j => (certificate _ _).mpr ⟨w j, hw j, ?_⟩⟩
  rw [← eval_minor]; change MvPolynomial.eval z _ ≠ 0
  exact prod_ne_zero_iff.mp (by simpa only [F, map_prod] using hz) j (mem_univ _)

end Matrix.GeneratingPartner

namespace Matrix

open GeneratingPartner

/-- **Bounded word certificate for full matrix generation.** Two complex $n$ by $n$ matrices
generate the full unital algebra if and only if their words of length at most $n^2-1$ span it.
Equivalently, one can choose $n^2$ such words whose coordinate matrix has nonzero determinant.
Rows index the chosen words and columns index the entries of a matrix; the identity is a word
of length zero. -/
public theorem adjoin_pair_eq_top_iff_word_certificate {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    let bound := n * n - 1
    let W := Submodule.span ℂ (Set.range fun l : {l : List Bool // l.length ≤ bound} =>
      word A B l.val)
    let P := Algebra.adjoin ℂ ({A, B} : Set _) = ⊤
    (P ↔ W = ⊤) ∧ (P ↔ ∃ w : Fin n × Fin n → List Bool, (∀ i, (w i).length ≤ bound) ∧
      (of fun i j : Fin n × Fin n => word A B (w i) j.1 j.2).det ≠ 0) := by
  refine ⟨⟨bound_spans A B, fun ht => ?_⟩, certificate A B⟩
  change words A B (n * n - 1) = ⊤ at ht
  have h := words_le A B (n * n - 1); rw [ht] at h
  exact top_unique (fun X _ => h (show X ∈ ⊤ by trivial))

/-- **One Hermitian generating partner for finitely many pairs.** For any finite family of
nonscalar complex matrices $A_j$ of the same size and arbitrary complex matrices $C_j$, there
is one Hermitian $H$ such that for every $j$ the pair $(A_j,H+C_j)$ generates the full complex
matrix algebra. Only $H$ is required to be Hermitian; the offsets need not be Hermitian.

Source: E. Malvetti, F. vom Ende, G. Dirr and T. Schulte-Herbrüggen, *Reachability,
coolability, and stabilizability of open Markovian quantum systems with fast unitary control*,
SIAM J. Control Optim. 63 (2025), no. 1, S53–S81, [DOI](https://doi.org/10.1137/23M1594467),
read in [arXiv:2308.00561v1](https://arxiv.org/pdf/2308.00561v1#page=34), Lemma C.17 and
Corollary C.18, pp. 34–35. The source proves the single-pair result without and with an
offset, respectively. The finite-family assertion and the algebraic proof are derived here. -/
public theorem exists_simultaneous_isHermitian_generating_partner {n : ℕ} {J : Type*} [Finite J]
    (A C : J → Matrix (Fin n) (Fin n) ℂ) (hn : ∀ j (z : ℂ), A j ≠ z • 1) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
      ∀ j, Algebra.adjoin ℂ ({A j, H + C j} : Set _) = ⊤ := family A C hn

end Matrix

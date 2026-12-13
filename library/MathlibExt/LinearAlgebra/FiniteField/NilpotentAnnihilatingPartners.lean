/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.FiniteField.NilpotentCount
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Ring

/-!
# Nilpotent annihilating partners of a fixed matrix

A two-sided annihilator factors from the cokernel into the kernel. Nilpotence is detected on the
image of the natural map from the kernel to the cokernel, where the resulting endomorphism is
unrestricted. The remaining coordinates do not affect nilpotence.
-/

namespace Matrix.NilpotentPartners

open Module LinearMap

variable {K V U W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

private def assemble (A : End K V) (C : (V ⧸ A.range) →ₗ[K] A.ker) : End K V :=
  A.ker.subtype ∘ₗ C ∘ₗ A.range.mkQ

private theorem assemble_left (A : End K V) (C : (V ⧸ A.range) →ₗ[K] A.ker) :
    A * assemble A C = 0 := by ext v; exact (C (A.range.mkQ v)).prop

private theorem assemble_right (A : End K V) (C : (V ⧸ A.range) →ₗ[K] A.ker) :
    assemble A C * A = 0 := by
  ext v; change ((C (A.range.mkQ (A v))) : V) = 0
  rw [show A.range.mkQ (A v) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩]; simp

private def factor (A B : End K V) (h : A * B = 0) (h' : B * A = 0) :
    (V ⧸ A.range) →ₗ[K] A.ker :=
  A.range.liftQ (B.codRestrict A.ker fun v => LinearMap.congr_fun h v) (by
    rintro _ ⟨v, rfl⟩; exact Subtype.ext (LinearMap.congr_fun h' v))

private def param (A : End K V) : ((V ⧸ A.range) →ₗ[K] A.ker) ≃
    {B : End K V // A * B = 0 ∧ B * A = 0} where
  toFun C := ⟨assemble A C, assemble_left A C, assemble_right A C⟩
  invFun B := factor A B.val B.prop.1 B.prop.2
  left_inv C := by
    apply LinearMap.ext; intro x; obtain ⟨v, rfl⟩ := A.range.mkQ_surjective x; rfl
  right_inv B := Subtype.ext (LinearMap.ext fun _ => rfl)

/-- Cycling two rectangular factors changes the exponent needed to kill their product by at most
one. The spaces need not have the same dimension. -/
private theorem nil_rotate (f : U →ₗ[K] W) (g : W →ₗ[K] U) :
    IsNilpotent (f ∘ₗ g) → IsNilpotent (g ∘ₗ f) := by
  rintro ⟨k, hk⟩
  have shift (j : ℕ) (x : U) : ((g ∘ₗ f) ^ (j + 1)) x = g (((f ∘ₗ g) ^ j) (f x)) := by
    induction j generalizing x with
    | zero => simp
    | succ j ih => rw [pow_succ ((g ∘ₗ f) : End K U) (j + 1), pow_succ ((f ∘ₗ g) : End K W) j]
                   exact ih ((g ∘ₗ f) x)
  exact ⟨k + 1, LinearMap.ext fun x => by rw [shift, hk]; simp⟩

private def compress (φ : U →ₗ[K] W) : (W →ₗ[K] U) →ₗ[K] End K φ.range where
  toFun C := φ.rangeRestrict ∘ₗ C ∘ₗ φ.range.subtype
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem compress_onto (φ : U →ₗ[K] W) : Function.Surjective (compress φ) := by
  obtain ⟨s, hs⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective
    (range_eq_top.mpr φ.surjective_rangeRestrict)
  obtain ⟨p, hp⟩ := φ.range.subtype.exists_leftInverse_of_injective φ.range.ker_subtype
  intro F
  refine ⟨s ∘ₗ F ∘ₗ p, LinearMap.ext fun x => ?_⟩
  change φ.rangeRestrict (s (F (p (φ.range.subtype x)))) = F x
  rw [show p (φ.range.subtype x) = x from LinearMap.congr_fun hp x]
  exact LinearMap.congr_fun hs _

private theorem nil_iff_compressed (A : End K V) (C : (V ⧸ A.range) →ₗ[K] A.ker) :
    IsNilpotent (assemble A C) ↔ IsNilpotent (compress (A.range.mkQ ∘ₗ A.ker.subtype) C) := by
  let φ := A.range.mkQ ∘ₗ A.ker.subtype
  have h₁ : IsNilpotent (assemble A C) ↔ IsNilpotent (C ∘ₗ φ) :=
    ⟨nil_rotate A.ker.subtype (C ∘ₗ A.range.mkQ), nil_rotate (C ∘ₗ A.range.mkQ) A.ker.subtype⟩
  exact h₁.trans ⟨nil_rotate (C ∘ₗ φ.range.subtype) φ.rangeRestrict,
    nil_rotate φ.rangeRestrict (C ∘ₗ φ.range.subtype)⟩

/-- All fibers of the compression map are translates of its kernel. -/
private noncomputable def splitFiber (φ : U →ₗ[K] W) :
    {C : W →ₗ[K] U // IsNilpotent (compress φ C)} ≃
      {F : End K φ.range // IsNilpotent F} × (compress φ).ker := by
  classical
  let c := compress φ
  let s (F : End K φ.range) := (compress_onto φ F).choose
  have hs (F : End K φ.range) : c (s F) = F := (compress_onto φ F).choose_spec
  exact {
    toFun C := (⟨c C.val, C.prop⟩, ⟨C.val - s (c C.val), by rw [mem_ker, map_sub, hs, sub_self]⟩)
    invFun z := ⟨z.2.val + s z.1.val, by
      change IsNilpotent (c (_ + _))
      rw [map_add, mem_ker.mp z.2.prop, zero_add, hs]; exact z.1.prop⟩
    left_inv C := Subtype.ext (sub_add_cancel ..)
    right_inv z := by
      have h : c (z.2.val + s z.1.val) = z.1.val := by
        rw [map_add, mem_ker.mp z.2.prop, zero_add, hs]
      apply Prod.ext
      · exact Subtype.ext h
      · apply Subtype.ext; change z.2.val + s z.1.val - s (c (z.2.val + s z.1.val)) = _
        rw [h, add_sub_cancel_right] }

private theorem count [Finite K] [FiniteDimensional K V] (A : End K V) :
    let m := finrank K A.ker
    let φ := A.range.mkQ ∘ₗ A.ker.subtype
    let d := finrank K φ.range
    Nat.card {B : End K V // A * B = 0 ∧ B * A = 0 ∧ IsNilpotent B} = Nat.card K ^ (m ^ 2 - d) := by
  classical
  let m := finrank K A.ker
  let φ := A.range.mkQ ∘ₗ A.ker.subtype
  let d := finrank K φ.range
  let c := compress φ
  let k := finrank K c.ker
  have hm : finrank K (V ⧸ A.range) = m := by
    have := A.finrank_range_add_finrank_ker; have := A.range.finrank_quotient_add_finrank
    dsimp [m]; omega
  have hdom : finrank K ((V ⧸ A.range) →ₗ[K] A.ker) = m ^ 2 := by
    rw [Module.finrank_linearMap, hm, pow_two]
  have hcod : finrank K (End K φ.range) = d ^ 2 := by rw [Module.finrank_linearMap, pow_two]
  have hdim : d ^ 2 + k = m ^ 2 := by
    have he := LinearMap.finrank_range_add_finrank_ker (K := K)
      (V := (V ⧸ A.range) →ₗ[K] A.ker) (V₂ := End K φ.range) c
    rwa [range_eq_top.mpr (compress_onto φ), finrank_top, hcod, hdom] at he
  let u : {B : End K V // A * B = 0 ∧ B * A = 0 ∧ IsNilpotent B} ≃
      {B : {B : End K V // A * B = 0 ∧ B * A = 0} // IsNilpotent B.val} := {
    toFun B := ⟨⟨B.val, B.prop.1, B.prop.2.1⟩, B.prop.2.2⟩
    invFun B := ⟨B.val.val, B.val.prop.1, B.val.prop.2, B.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let e := (param A).subtypeEquiv (p := fun C => IsNilpotent (c C))
    (q := fun B => IsNilpotent B.val) (fun C => (nil_iff_compressed A C).symm)
  dsimp only
  rw [Nat.card_congr ((u.trans e.symm).trans (splitFiber φ)), Nat.card_prod,
    End.natCard_isNilpotent, Module.natCard_eq_pow_finrank (K := K) (V := c.ker), ← pow_add]
  change Nat.card K ^ (d * (d - 1) + k) = Nat.card K ^ (m ^ 2 - d)
  congr 1; rw [Nat.mul_sub, mul_one, ← pow_two]; have : d ≤ d ^ 2 := by cases d <;> nlinarith
  omega

end Matrix.NilpotentPartners

namespace Matrix

open Module

/-- **Nilpotent matrices annihilating a fixed matrix on both sides.** Let $A$ be a square matrix
on $V=K^n$ over a finite field of order $q$. Write $m=\dim\ker A$ and let $d$ be the rank of the
natural map $\ker A\to V/\operatorname{im}A$. Exactly $q^{m^2-d}$ nilpotent matrices $B$ satisfy
$AB=BA=0$.

Source: J. Fulman and R. Guralnick, *Cohen Lenstra Partitions and Mutually Annihilating Matrices
over a Finite Field*, Linear Algebra and its Applications 645 (2022), 1–8,
[DOI](https://doi.org/10.1016/j.laa.2022.03.005), read in
[arXiv:2111.09433v1](https://arxiv.org/pdf/2111.09433v1#page=4), §3.2, Lemma 3.3, pp. 4–5.
They state the count for nilpotent $A$, with $m$ its number of Jordan blocks and $d$ its number
of size-one blocks. The arbitrary-matrix formulation is derived here. -/
public theorem natCard_nilpotent_annihilating_partners (K : Type*) [Field K] [Finite K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    let a := Matrix.toLin' A
    let m := finrank K a.ker
    let d := finrank K (a.range.mkQ ∘ₗ a.ker.subtype).range
    Nat.card {B : Matrix (Fin n) (Fin n) K // A * B = 0 ∧ B * A = 0 ∧ IsNilpotent B} =
      Nat.card K ^ (m ^ 2 - d) := by
  let e := Matrix.toLinAlgEquiv' (R := K) (n := Fin n)
  let u := e.toEquiv.subtypeEquiv (p := fun B => A * B = 0 ∧ B * A = 0 ∧ IsNilpotent B)
    (q := fun B => e A * B = 0 ∧ B * e A = 0 ∧ IsNilpotent B) (fun B => by
      change _ ↔ e A * e B = 0 ∧ e B * e A = 0 ∧ IsNilpotent (e B)
      have hz (X) : e X = 0 ↔ X = 0 := by simpa only [map_zero] using
        (e.injective.eq_iff (a := X) (b := 0))
      rw [← map_mul, ← map_mul, hz, hz, IsNilpotent.map_iff (f := e) e.injective])
  exact (Nat.card_congr u).trans (NilpotentPartners.count (e A))

end Matrix

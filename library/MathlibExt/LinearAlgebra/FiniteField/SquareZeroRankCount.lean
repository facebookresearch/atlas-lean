/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# Square-zero matrices of prescribed rank

For a square-zero endomorphism its image lies in its kernel. After choosing this flag, the
remaining datum is an isomorphism from the quotient by the kernel onto the image.
-/

namespace Matrix.SquareZeroCount

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private abbrev Fiber (P W : Submodule K V) :=
  {f : End K V // f.ker = P ∧ f.range = W}

private abbrev Inside (P : Submodule K V) (r : ℕ) :=
  {W : Submodule K V // W ≤ P ∧ finrank K W = r}

private def endFlagEquiv [FiniteDimensional K V] {d : ℕ} (r : ℕ) (hd : finrank K V = d) :
    {f : End K V // f.range ≤ f.ker ∧ finrank K f.range = r} ≃
      (Σ P : {P : Submodule K V // finrank K P = d - r},
        Σ W : Inside P.val r, Fiber P.val W.val) where
  toFun := fun ⟨f, hle, hr⟩ =>
    ⟨⟨f.ker, by have := f.finrank_range_add_finrank_ker; omega⟩,
      ⟨f.range, hle, hr⟩, ⟨f, rfl, rfl⟩⟩
  invFun := fun ⟨P, W, f⟩ =>
    ⟨f.val, by rw [f.property.1, f.property.2]; exact W.property⟩
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨P, hP⟩, ⟨W, hW⟩, ⟨f, hker, hrange⟩⟩
    dsimp only at hker hrange
    subst P W
    rfl

variable {n : ℕ}

private theorem sq_zero_iff (A : Matrix (Fin n) (Fin n) K) :
    A ^ 2 = 0 ↔ (toLinAlgEquiv' A).range ≤ (toLinAlgEquiv' A).ker := by
  rw [LinearMap.range_le_ker_iff, ← End.mul_eq_comp, ← pow_two, ← map_pow]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    apply toLinAlgEquiv'.injective
    rwa [map_zero]

private def matrixEndEquiv (r : ℕ) :
    {A : Matrix (Fin n) (Fin n) K // A ^ 2 = 0 ∧ A.rank = r} ≃
      {f : End K (Fin n → K) // f.range ≤ f.ker ∧ finrank K f.range = r} :=
  toLinAlgEquiv'.toEquiv.subtypeEquiv fun A => (sq_zero_iff A).and Iff.rfl

private def squareZeroRankFlagEquiv (K : Type*) [Field K] (n r : ℕ) :
    {A : Matrix (Fin n) (Fin n) K // A ^ 2 = 0 ∧ A.rank = r} ≃
      (Σ P : {P : Submodule K (Fin n → K) // finrank K P = n - r},
        Σ W : Inside P.val r, Fiber P.val W.val) :=
  (matrixEndEquiv (K := K) (n := n) r).trans (endFlagEquiv r (finrank_fin_fun K))

private theorem feasible (A : Matrix (Fin n) (Fin n) K) (hz : A ^ 2 = 0) :
    2 * A.rank ≤ n := by
  let f : End K (Fin n → K) := toLinAlgEquiv' A
  have hle : finrank K f.range ≤ finrank K f.ker :=
    Submodule.finrank_mono ((sq_zero_iff A).mp hz)
  have hsum := f.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at hsum
  change 2 * finrank K f.range ≤ n
  omega

private noncomputable def fiberEquiv (P W : Submodule K V) :
    Fiber P W ≃ ((V ⧸ P) ≃ₗ[K] W) where
  toFun f := ((Submodule.quotEquivOfEq P _ f.property.1.symm).trans
    f.val.quotKerEquivRange).trans (LinearEquiv.ofEq _ W f.property.2)
  invFun e := ⟨W.subtype.comp (e.toLinearMap.comp P.mkQ), by
    constructor
    · ext x
      change (e (P.mkQ x) : V) = 0 ↔ x ∈ P
      simp
    · simp [LinearMap.range_comp]⟩
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rfl
  right_inv e := by
    apply LinearEquiv.ext
    intro q
    refine Submodule.Quotient.induction_on P q fun x => ?_
    apply Subtype.ext
    rfl

open MathlibExt

private theorem card_inside [Finite K] [FiniteDimensional K V] (P : Submodule K V) (r : ℕ) :
    Nat.card (Inside P r) = gaussBinom (Nat.card K) (Module.finrank K P) r := by
  rw [← Submodule.card_submodule_finrank_eq_gaussBinom K P r]
  apply Nat.card_congr
  symm
  refine (Equiv.subtypeEquiv P.mapIic.toEquiv ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ≤ P) (fun W ↦ Module.finrank K W = r))
  intro W
  change Module.finrank K W = r ↔ Module.finrank K (W.map P.subtype) = r
  rw [P.finrank_map_subtype_eq]

private theorem gauss_codim {q n r : ℕ} (hq : 1 < q) (hr : r ≤ n) :
    gaussBinom q n (n - r) = gaussBinom q n r := by
  have castG (m k : ℕ) : ((gaussBinom q m k : ℕ) : ℤ) = gaussBinom (q : ℤ) m k := by
    induction m generalizing k <;> cases k <;> simp_all [gaussBinom_succ_succ]
  have hQ : 1 < (q : ℤ) := by exact_mod_cast hq
  have nz (k : ℕ) : qPochFin (q : ℤ) k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    sub_ne_zero_of_ne (one_lt_pow₀ hQ (Nat.succ_ne_zero i)).ne
  have left := gaussBinom_mul_qPochFin_mul_qPochFin (q : ℤ) n (n - r) (Nat.sub_le ..)
  have right := gaussBinom_mul_qPochFin_mul_qPochFin (q : ℤ) n r hr
  rw [Nat.sub_sub_self hr, mul_right_comm] at left
  apply Nat.cast_injective (R := ℤ)
  rw [castG, castG]
  exact mul_right_cancel₀ (nz r) (mul_right_cancel₀ (nz (n - r)) (left.trans right.symm))

private theorem card_iso (K E F : Type*) [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (r : ℕ) (he : finrank K E = r) (hf : finrank K F = r) :
    Nat.card (E ≃ₗ[K] F) = Nat.card (GL (Fin r) K) := by
  classical
  let b := (finBasisOfFinrankEq K E he).equivFun
  let d := (finBasisOfFinrankEq K F hf).equivFun
  let e : (E ≃ₗ[K] F) ≃ ((Fin r → K) ≃ₗ[K] (Fin r → K)) := {
    toFun := fun f => (b.symm.trans f).trans d
    invFun := fun f => (b.trans f).trans d.symm
    left_inv := fun _ => LinearEquiv.ext fun _ => by simp
    right_inv := fun _ => LinearEquiv.ext fun _ => by simp }
  let g : GL (Fin r) K ≃ ((Fin r → K) ≃ₗ[K] (Fin r → K)) :=
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin r → K))).toEquiv
  exact Nat.card_congr (e.trans g.symm)

end Matrix.SquareZeroCount

namespace Matrix

open Module MathlibExt SquareZeroCount

/-- **Square-zero matrices of prescribed rank.** Over a finite field of order $q$, the number
of $n\times n$ matrices $A$ of rank $r$ satisfying $A^2=0$ is

$$\binom nr_q\binom{n-r}r_q\,|\mathrm{GL}_r(q)|$$

if $2r\le n$, and zero otherwise. Rank zero includes the zero matrix in every dimension.

Source: J. Fulman, *Random Matrix Theory over Finite Fields*, Bulletin of the American
Mathematical Society (N.S.) 39 (2002), no. 1, 51–85,
[DOI](https://doi.org/10.1090/S0273-0979-01-00920-X), read in
[arXiv:math/0003195v2](https://arxiv.org/pdf/math/0003195v2), §2.1, pp. 4–5. Fulman gives the
reciprocal-centralizer formula and the matrix cycle index normalized by $|\mathrm{GL}_n(q)|$,
pointing to Macdonald [Mac, p. 181] and to other class-size forms in Kung [Kun] and Stong [St1].
The square-zero specialization has partition $(2^r,1^{n-2r})$ at $z$ when $2r\le n$; this
specialization and the displayed image–kernel count are derived here. -/
public theorem natCard_square_zero_rank (K : Type*) [Field K] [Finite K] (n r : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // A ^ 2 = 0 ∧ A.rank = r} =
      if 2 * r ≤ n then gaussBinom (Nat.card K) n r * gaussBinom (Nat.card K) (n - r) r *
        Nat.card (GL (Fin r) K) else 0 := by
  classical
  split_ifs with h
  · let V := Fin n → K
    let P := {P : Submodule K V // finrank K P = n - r}
    let q := Nat.card K
    let G := Nat.card (GL (Fin r) K)
    have : Finite (End K (Fin n → K)) := Finite.of_injective
      (fun f : End K (Fin n → K) => (f : (Fin n → K) → Fin n → K)) DFunLike.coe_injective
    let _ := Fintype.ofFinite P
    let (p : P) : Fintype (Inside p.val r) := Fintype.ofFinite _
    have hf (p : P) (w : Inside p.val r) : Nat.card (Fiber p.val w.val) = G := by
      have hd := p.val.finrank_quotient_add_finrank
      rw [p.prop, finrank_fin_fun] at hd
      exact (Nat.card_congr (fiberEquiv p.val w.val)).trans
        (card_iso K (V ⧸ p.val) w.val r (by omega) w.prop.2)
    have hp (p : P) : Nat.card (Σ w : Inside p.val r, Fiber p.val w.val) =
        gaussBinom q (n - r) r * G := by
      rw [Nat.card_sigma, Finset.sum_const_nat (fun w _ => hf p w), Finset.card_univ,
        Fintype.card_eq_nat_card, card_inside, p.prop]
    have hc : Nat.card P = gaussBinom q n r := by
      dsimp only [P]
      rw [Submodule.card_submodule_finrank_eq_gaussBinom, finrank_fin_fun,
        gauss_codim Finite.one_lt_card (by omega)]
    rw [Nat.card_congr (squareZeroRankFlagEquiv K n r), Nat.card_sigma,
      Finset.sum_const_nat (fun p _ => hp p), Finset.card_univ, Fintype.card_eq_nat_card, hc,
      mul_assoc]
  · have : IsEmpty {A : Matrix (Fin n) (Fin n) K // A ^ 2 = 0 ∧ A.rank = r} :=
      ⟨fun A => h (A.prop.2 ▸ feasible A.val A.prop.1)⟩
    exact Nat.card_of_isEmpty

end Matrix

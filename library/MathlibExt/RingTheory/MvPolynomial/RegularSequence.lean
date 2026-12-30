/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Data.Fin.Tuple.Take

/-!
# Regular sequences of polynomial coordinates

Any finite injective family of variables in a multivariable polynomial ring
over a commutative ring is weakly regular. Over a nontrivial coefficient ring
it is a regular sequence: evaluation at zero proves that its final ideal is proper.
The ambient variable type need not be finite.

## Historical implementation credit

The original weak-coordinate regularity proof and its helper were implemented
with the recorded credit to @toskua. That implementation is
adapted in `isWeaklyRegular_X_of_injective`; the full regularity
theorem below reuses it.

## Main declaration

* `MvPolynomial.isWeaklyRegular_X_of_injective`
* `MvPolynomial.isRegular_X_of_injective`
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MvPolynomial

universe u v

open RingTheory.Sequence

/-- Any finite injective family of distinct polynomial variables is weakly
regular.  No finiteness hypothesis is imposed on the ambient variable type. -/
theorem isWeaklyRegular_X_of_injective
    (R : Type u) [CommRing R] {σ : Type v} {n : ℕ}
    (f : Fin n → σ) (hf : Function.Injective f) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ R)
      (List.ofFn fun i => (X (f i) : MvPolynomial σ R)) := by
  rw [isWeaklyRegular_iff]
  intro i hi
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro p hp
  have htop :
      Ideal.ofList
          ((List.ofFn fun j => X (f j) : List (MvPolynomial σ R)).take i) •
          (⊤ : Submodule (MvPolynomial σ R) (MvPolynomial σ R)) =
        Ideal.ofList
          ((List.ofFn fun j => X (f j) : List (MvPolynomial σ R)).take i) := by
    rw [← Ideal.one_eq_top, smul_eq_mul, mul_one]
  rw [htop] at hp ⊢
  let j : Fin n := ⟨i, by simpa using hi⟩
  have hget :
      (List.ofFn fun j => X (f j) : List (MvPolynomial σ R))[i] = X (f j) := by
    simp [j]
  have hp' :
      X (f j) * p ∈
        Ideal.ofList
          ((List.ofFn fun j => X (f j) : List (MvPolynomial σ R)).take i) := by
    simpa only [smul_eq_mul, hget] using hp
  have hle : i ≤ n := j.isLt.le
  have hS : {r | r ∈ (List.ofFn fun k => X (f k) : List (MvPolynomial σ R)).take i} =
      X '' (f '' {k : Fin n | (k : ℕ) < i}) := by
    rw [← Fin.ofFn_take_eq_take_ofFn hle, ← Fin.range_castLE hle, ← Set.range_comp,
      ← Set.range_comp]
    exact Set.ext (List.mem_ofFn' _)
  rw [Ideal.ofList, hS] at hp' ⊢
  rw [mem_ideal_span_X_image] at hp' ⊢
  intro m hm
  have hmprod : Finsupp.single (f j) 1 + m ∈ (X (f j) * p).support := by
    rw [support_X_mul]
    exact Finset.mem_map.mpr ⟨m, hm, rfl⟩
  obtain ⟨a, ha, hne⟩ := hp' _ hmprod
  refine ⟨a, ha, ?_⟩
  have hanej : a ≠ f j := by
    rintro rfl
    obtain ⟨j', hj', heq⟩ := ha
    have hj'eq : j' = j := hf heq
    subst j'
    exact (Nat.lt_irrefl i) hj'
  simpa [Finsupp.single_apply, hanej, hanej.symm] using hne

/-- Any finite injective family of polynomial coordinates is a regular sequence
over a nontrivial commutative ring. The ambient variable type can be infinite
or empty; no field, Noetherian or locality hypothesis is used. -/
theorem isRegular_X_of_injective
    (R : Type u) [CommRing R] [Nontrivial R] {σ : Type v} {n : ℕ}
    (f : Fin n → σ) (hf : Function.Injective f) :
    RingTheory.Sequence.IsRegular (MvPolynomial σ R)
      (List.ofFn fun i => (X (f i) : MvPolynomial σ R)) := by
  refine ⟨isWeaklyRegular_X_of_injective R f hf, ?_⟩
  intro htop
  let I : Ideal (MvPolynomial σ R) :=
    Ideal.ofList (List.ofFn fun i => (X (f i) : MvPolynomial σ R))
  have h1 : (1 : MvPolynomial σ R) ∈ I := by
    have h : (1 : MvPolynomial σ R) ∈
        Ideal.ofList (List.ofFn fun i => (X (f i) : MvPolynomial σ R)) •
          (⊤ : Submodule (MvPolynomial σ R) (MvPolynomial σ R)) :=
      htop ▸ Submodule.mem_top
    rwa [← Ideal.one_eq_top, smul_eq_mul, mul_one] at h
  have hker : I ≤ RingHom.ker (eval (fun _ : σ => (0 : R))) := by
    dsimp [I]
    rw [Ideal.ofList, Ideal.span_le]
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp
  have hzero : (1 : R) = 0 := by
    simpa using hker h1
  exact one_ne_zero hzero

end MvPolynomial

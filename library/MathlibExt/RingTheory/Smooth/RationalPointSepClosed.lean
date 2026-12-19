/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Rational points of smooth algebras over separably closed fields

* `Algebra.Smooth.nonempty_algHom_of_isSepClosed`: a nonzero smooth algebra over a separably closed
  field `k` has a `k`-algebra homomorphism to `k`.

Near a prime, a smooth `k`-algebra `A` is étale over a polynomial ring `P = k[x₁, …, xₙ]`
(`Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial`): `A_f` is standard étale over `P`. The
image of `Spec A_f` in `Spec P` is a nonempty open set
(`PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation`), so, `k` being infinite, it
contains a `k`-point `a`. The fibre `k ⊗[P] A_f` over `a` is a nonzero étale `k`-algebra, hence a
finite product of copies of `k` (`Algebra.FormallyEtale.equivPiOfIsSepClosed`), and a projection
gives the homomorphism.

This is the separably closed case of the Stacks project, Varieties, Lemma 33.25.6 (Tag 056U), for
affine schemes, with the same proof.
-/

@[expose] public section

open TensorProduct

universe u v

-- A separably closed field is infinite: over a finite field with `q` elements, `X ^ q - X + 1` is
-- separable and has no root.
private lemma IsSepClosed.infinite' (k : Type u) [Field k] [IsSepClosed k] : Infinite k := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have := Fintype.ofFinite k
  set q := Fintype.card k
  let P : Polynomial k := Polynomial.X ^ q - Polynomial.X + 1
  have hq : 1 < q := Fintype.one_lt_card
  have hdeg : P.natDegree = q := by
    simp only [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp; omega
    · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp <;> omega
  have hsep : P.Separable := by
    have hder : Polynomial.derivative P = -1 := by
      simp [P, Polynomial.derivative_X_pow, q]
    rw [Polynomial.Separable, hder]
    exact isCoprime_one_right.neg_right
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root P (fun h0 => by
    have h1 := Polynomial.natDegree_eq_of_degree_eq_some h0
    rw [hdeg] at h1
    change q = 0 at h1
    omega) hsep
  simp only [P, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, q, FiniteField.pow_card, sub_self, zero_add] at hx
  exact one_ne_zero hx

/-- **Smooth algebras over a separably closed field have rational points.** Let `k` be a separably
closed field and `A` a nonzero smooth `k`-algebra. Then there is a `k`-algebra homomorphism
`A →ₐ[k] k`. -/
theorem Algebra.Smooth.nonempty_algHom_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k]
    (A : Type v) [CommRing A] [Algebra k A] [Algebra.Smooth k A] [Nontrivial A] :
    Nonempty (A →ₐ[k] k) := by
  have := IsSepClosed.infinite' k
  obtain ⟨p, hp⟩ := Ideal.exists_maximal A
  have : p.IsPrime := hp.isPrime
  obtain ⟨f, hf, n, inst, hT, hE⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  let _ := inst
  have _ := hT
  have _ := hE
  let P := MvPolynomial (Fin n) k
  let B := Localization.Away f
  have : Nontrivial B := OreLocalization.nontrivial_iff.mpr fun ⟨i, hi⟩ =>
    hf (this.mem_of_pow_mem i (by simp only at hi; rw [hi]; exact p.zero_mem))
  -- the image of `Spec B ⟶ 𝔸ⁿ_k` is a nonempty open set, so it contains a `k`-point `a`
  have hU : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap P B))) :=
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation).isOpen_range
  obtain ⟨Q⟩ : Nonempty (PrimeSpectrum B) := inferInstance
  obtain ⟨_, ⟨g, rfl⟩, hQg, hgU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (Set.mem_range_self Q) hU
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hQg
  obtain ⟨a, ha⟩ : ∃ a : Fin n → k, MvPolynomial.eval a g ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (MvPolynomial.funext fun x => by simp [h x])
  let m : PrimeSpectrum P := ⟨RingHom.ker (MvPolynomial.eval a), RingHom.ker_isPrime _⟩
  have hm : m ∈ Set.range (PrimeSpectrum.comap (algebraMap P B)) := hgU ha
  rw [← PrimeSpectrum.nontrivial_iff_mem_rangeComap] at hm
  -- the fibre `k ⊗[P] B` over `a` is a nonzero étale `k`-algebra
  let _ : Algebra P k := (MvPolynomial.eval a).toAlgebra
  have : m.asIdeal.IsPrime := m.isPrime
  let φ : k →ₐ[P] m.asIdeal.ResidueField :=
    { toRingHom := (algebraMap P m.asIdeal.ResidueField).comp MvPolynomial.C
      commutes' := fun x => by
        change algebraMap P _ (MvPolynomial.C (MvPolynomial.eval a x)) = algebraMap P _ x
        rw [← sub_eq_zero, ← map_sub, IsScalarTower.algebraMap_apply P (P ⧸ m.asIdeal),
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr, map_zero]
        change MvPolynomial.eval a _ = 0
        simp }
  have : Nontrivial (k ⊗[P] B) :=
    (Algebra.TensorProduct.map φ (AlgHom.id P B)).toRingHom.domain_nontrivial
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (k ⊗[P] B)) := inferInstance
  let ψ : k ⊗[P] B →ₐ[k] k :=
    (Pi.evalAlgHom k (fun _ : PrimeSpectrum (k ⊗[P] B) => k) q).comp
      (Algebra.FormallyEtale.equivPiOfIsSepClosed k (k ⊗[P] B)).toAlgHom
  -- compose `A ⟶ B ⟶ k ⊗[P] B ⟶ k`
  let χ : A →+* k := ψ.toRingHom.comp
    ((Algebra.TensorProduct.includeRight : B →ₐ[P] k ⊗[P] B).toRingHom.comp (algebraMap A B))
  refine ⟨{ toRingHom := χ, commutes' := fun c => ?_ }⟩
  change ψ (Algebra.TensorProduct.includeRight (algebraMap A B (algebraMap k A c))) = c
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k P B,
    AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
  change ψ ((MvPolynomial.eval a (MvPolynomial.C c)) ⊗ₜ[P] (1 : B)) = c
  rw [MvPolynomial.eval_C, show c ⊗ₜ[P] (1 : B) = algebraMap k (k ⊗[P] B) c by
    rw [Algebra.TensorProduct.algebraMap_apply]; rfl, AlgHom.commutes]
  rfl

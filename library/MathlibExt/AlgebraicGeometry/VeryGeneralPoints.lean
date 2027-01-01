/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Data.Set.Countable
import MathlibExt.Algebra.MvPolynomial.CountableNonvanishing
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.RingTheory.NoetherNormalization

/-!
# Very general points over an uncountable field

Let `X` be an irreducible scheme, locally of finite type over an uncountable field, and `C₁, C₂, …`
countably many closed subsets of `X`, different from `X`. The closed points of `X` which lie in none
of them are dense in `X` (`AlgebraicGeometry.dense_setOf_isClosed_and_forall_notMem`). In
particular, the `Cᵢ` do not contain all closed points of `X`. Such points are called very general.

The statement is about closed points: the generic point of `X` lies in no `Cᵢ`, over any field. Over
a countable field it fails for the affine line, whose closed points are countably many.

## Proof

Let `A` be the ring of functions of a nonempty affine open subset. For every `i` there is a function
`fᵢ` in `A` which is not nilpotent and is invertible at no point of `Cᵢ`. A maximal ideal of `A`
which contains no `fᵢ` is a very general point. Modulo the nilradical, `A` is a domain, and it is
integral over a polynomial ring by Noether normalization, so that `fᵢ` divides a nonzero polynomial.
Countably many nonzero polynomials over an uncountable field have a common point at which none of
them vanishes (`MvPolynomial.exists_forall_eval_ne_zero_of_countable`), and there is a maximal ideal
of `A` over this point.
-/

public section

open CategoryTheory TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

-- In a finitely generated algebra over an uncountable field whose nilradical is a prime ideal,
-- some maximal ideal contains none of countably many elements which are not nilpotent.
private theorem exists_isMaximal_forall_notMem (k : Type*) {A : Type*} [Field k] [Uncountable k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (hA : (nilradical A).IsPrime) {S : Set A}
    (hS : S.Countable) (h₀ : ∀ f ∈ S, ¬IsNilpotent f) :
    ∃ m : Ideal A, m.IsMaximal ∧ ∀ f ∈ S, f ∉ m := by
  let R := A ⧸ nilradical A
  obtain ⟨n, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg k R
  let : Algebra (MvPolynomial (Fin n) k) R := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin n) k) R := ⟨hint⟩
  -- the class of an element of `S` divides a nonzero polynomial
  have h (f : A) (hf : f ∈ S) : ∃ b : MvPolynomial (Fin n) k, b ≠ 0 ∧
      Ideal.Quotient.mk (nilradical A) f ∣ algebraMap _ R b := by
    refine (Algebra.IsAlgebraic.isAlgebraic _).exists_ne_zero_dvd
      (mem_nonZeroDivisors_of_ne_zero fun h ↦ h₀ f hf ?_)
    exact mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  choose! b hb₀ hb using h
  obtain ⟨a, ha⟩ := MvPolynomial.exists_forall_eval_ne_zero_of_countable (hS.image b) (by
    rintro ⟨f, hf, h⟩
    exact hb₀ f hf h)
  -- the maximal ideal of the point `a`, and a maximal ideal over it
  have : (RingHom.ker (MvPolynomial.eval a)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun x ↦ ⟨.C x, MvPolynomial.eval_C x⟩
  obtain ⟨Q, hQ, hQa⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := R)
    (RingHom.ker (MvPolynomial.eval a))
    (((RingHom.injective_iff_ker_eq_bot _).1 hg).trans_le bot_le)
  refine ⟨Q.comap (Ideal.Quotient.mk _),
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective, fun f hf hfQ ↦ ?_⟩
  have h : b f ∈ Q.comap (algebraMap (MvPolynomial (Fin n) k) R) := Q.mem_of_dvd (hb f hf) hfQ
  exact ha _ ⟨f, hf, rfl⟩ (hQa.le h)

/-- **Very general points.** Let `X` be an irreducible scheme, locally of finite type over an
uncountable field, and `𝒞` a countable set of closed subsets of `X`, all different from `X`. Then
the closed points of `X` which lie in no member of `𝒞` are dense in `X`. In particular, the members
of `𝒞` do not contain all closed points of `X`. -/
theorem dense_setOf_isClosed_and_forall_notMem {k : Type u} [Field k] [Uncountable k]
    {X : Scheme.{u}} [IrreducibleSpace X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {𝒞 : Set (Set X)} (h𝒞 : 𝒞.Countable) (h : ∀ C ∈ 𝒞, IsClosed C ∧ C ≠ Set.univ) :
    Dense {x : X | IsClosed {x} ∧ ∀ C ∈ 𝒞, x ∉ C} := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  refine dense_iff_inter_open.2 fun O hO ⟨y, hy⟩ ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUO⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hy hO
  have hU : IsAffineOpen U := hU
  -- the ring of functions of `U`
  let φ : CommRingCat.of k ⟶ Γ(X, U) := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top
  have hφ : φ.hom.FiniteType :=
    (f.finiteType_appLE (isAffineOpen_top _) hU le_top).comp (.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  let : Algebra k Γ(X, U) := φ.hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := hφ
  have : IrreducibleSpace U := Subtype.irreducibleSpace ⟨⟨y, hyU⟩,
    (PreirreducibleSpace.isPreirreducible_univ (X := X)).open_subset U.isOpen (Set.subset_univ _)⟩
  have : IrreducibleSpace (PrimeSpectrum Γ(X, U)) :=
    hU.isoSpec.hom.homeomorph.irreducibleSpace_iff.1 this
  -- a function on `U` which is not nilpotent and is invertible at no point of `C`
  have hg (C : Set X) (hC : C ∈ 𝒞) :
      ∃ g : Γ(X, U), ¬IsNilpotent g ∧ ∀ x ∈ C, x ∉ X.basicOpen g := by
    obtain ⟨x, hxU, hxC⟩ := nonempty_preirreducible_inter U.isOpen (h C hC).1.isOpen_compl
      ⟨y, hyU⟩ (Set.nonempty_compl.2 (h C hC).2)
    obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le (V := ⟨Cᶜ, (h C hC).1.isOpen_compl⟩)
      ⟨x, hxC⟩ hxU
    refine ⟨g, fun hn ↦ ?_, fun z hz hzg ↦ hg hzg hz⟩
    rw [(Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hU.isCompact g).1 hn] at hxg
    exact hxg
  choose! g hg₀ hg using hg
  obtain ⟨m, hm, hgm⟩ := exists_isMaximal_forall_notMem k
    (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.1 this) (h𝒞.image g) (by
      rintro _ ⟨C, hC, rfl⟩
      exact hg₀ C hC)
  let p : Spec Γ(X, U) := ⟨m, hm.isPrime⟩
  refine ⟨hU.fromSpec p, hUO (hU.range_fromSpec.le ⟨p, rfl⟩),
    isClosed_singleton_of_isLocallyClosed_singleton ?_, fun C hC hp ↦ ?_⟩
  · have h₁ := hU.fromSpec.isOpenEmbedding
    rw [← Set.image_singleton]
    exact ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).2 hm).isLocallyClosed.image
      h₁.isInducing h₁.isOpen_range.isLocallyClosed
  · refine hg C hC _ hp ?_
    have h₁ : p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen (g C) := by
      rw [hU.fromSpec_preimage_basicOpen]
      exact hgm _ ⟨C, hC, rfl⟩
    exact h₁

end AlgebraicGeometry

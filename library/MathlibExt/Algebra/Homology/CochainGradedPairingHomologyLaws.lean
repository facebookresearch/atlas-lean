/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import MathlibExt.Algebra.Homology.GradedPairingHomology
public import MathlibExt.Algebra.Homology.HomologyDegreeTransport

/-!
# Unit and associativity laws of homology pairings

For a graded pairing of natural-index module cochain complexes, the pairing of cycle classes
is the homology class of their cycle pairing. The inclusion of that cycle pairing in the
target chain term agrees with the chain-level pairing.

A degree-zero cycle gives a homology unit class. If it satisfies the left (right) unit
identity on the cycles of one degree, its class satisfies that identity on the homology of that
degree in the graded homology family. Associativity of the chain pairing on cycles of given
degrees, with the degree-transport isomorphism for natural addition, descends to associativity
of the graded homology pairing in those degrees.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

noncomputable section

universe u

namespace HomologicalComplex.CochainGradedPairing

variable (R : Type u) [CommRing R]

/-- Homology pairing of cycle classes is the paired cycle class.

For cycles `x` in degree `p` and `y` in degree `q`, pairing their homology classes equals the
homology projection of `P.pairCycles p q (x ⊗ y)` in degree `p + q`. -/
@[simp]
lemma pairHomology_π_apply
    {K₁ K₂ K₃ : CochainComplex (ModuleCat.{u} R) ℕ}
    (P : CochainGradedPairing K₁ K₂ K₃) (p q : ℕ)
    (x : K₁.cycles p) (y : K₂.cycles q) :
    (P.pairHomology p q).hom
        ((K₁.homologyπ p).hom x ⊗ₜ[R] (K₂.homologyπ q).hom y) =
      (K₃.homologyπ (p + q)).hom ((P.pairCycles p q).hom (x ⊗ₜ[R] y)) := by
  have h := ConcreteCategory.congr_hom
    (tensor_homologyπ_comp_pairHomology P p q) (x ⊗ₜ[R] y)
  exact h

/-- Cycle pairing agrees with the chain pairing after inclusion.

Include the paired cycles in the target term of degree `p + q`. This equals the chain pairing
applied to the two cycle inclusions. -/
@[simp]
lemma pairCycles_i_apply
    {K₁ K₂ K₃ : CochainComplex (ModuleCat.{u} R) ℕ}
    (P : CochainGradedPairing K₁ K₂ K₃) (p q : ℕ)
    (x : K₁.cycles p) (y : K₂.cycles q) :
    (K₃.iCycles (p + q)).hom ((P.pairCycles p q).hom (x ⊗ₜ[R] y)) =
      (P.pair p q).hom ((K₁.iCycles p).hom x ⊗ₜ[R] (K₂.iCycles q).hom y) := by
  have h := ConcreteCategory.congr_hom (P.pairCycles_i p q) (x ⊗ₜ[R] y)
  exact h

/-- Homology class of a degree-zero cycle.

For `e : K.cycles 0`, `homologyUnitClass R e` is the image of `e` under the degree-zero
homology projection. -/
noncomputable def homologyUnitClass
    {K : CochainComplex (ModuleCat.{u} R) ℕ} (e : K.cycles 0) : K.homology 0 :=
  (K.homologyπ 0).hom e

/-- Degree-zero cycle classes commute with cochain maps.

For a cochain map `f : K ⟶ L`, its degree-zero homology map sends the class of `e` to the
class of `cyclesMap f 0 e`. -/
@[simp]
lemma homologyUnitClass_map {K L : CochainComplex (ModuleCat.{u} R) ℕ}
    (f : K ⟶ L) (e : K.cycles 0) :
    (homologyMap f 0).hom (homologyUnitClass R e) =
      homologyUnitClass R ((cyclesMap f 0).hom e) := by
  change (homologyMap f 0).hom ((K.homologyπ 0).hom e) =
    (L.homologyπ 0).hom ((cyclesMap f 0).hom e)
  exact ConcreteCategory.congr_hom (homologyπ_naturality f 0) e

/-- Cycle transport is detected on chain terms.

Let `K` be a natural-indexed cochain complex of modules over the commutative ring `R`.
For `h : n = m`, `c : K.cycles n` and `c' : K.cycles m`, if the chain transport
`K.XIsoOfEq h` sends the inclusion of `c` to the inclusion of `c'`, then the cycle transport
`K.cyclesIsoOfEq h` sends `c` to `c'`. -/
private lemma cyclesIsoOfEq_hom_apply_of_iCycles
    {K : CochainComplex (ModuleCat.{u} R) ℕ} {n m : ℕ} (h : n = m)
    (c : K.cycles n) (c' : K.cycles m)
    (hc : (K.XIsoOfEq h).hom.hom ((K.iCycles n).hom c) = (K.iCycles m).hom c') :
    (K.cyclesIsoOfEq h).hom.hom c = c' := by
  apply (ModuleCat.mono_iff_injective (f := K.iCycles m)).mp inferInstance
  have htransport := ConcreteCategory.congr_hom (K.cyclesIsoOfEq_hom_iCycles h) c
  simp only [ConcreteCategory.comp_apply] at htransport
  rw [htransport]
  exact hc

/-- Cycles related by degree transport have equal classes in graded homology.

Let `K` be a natural-indexed cochain complex of modules over the commutative ring `R`.
For `h : n = m`, if the cycle transport `K.cyclesIsoOfEq h` sends `c : K.cycles n` to a cycle
with the same degree-`m` homology class as `c' : K.cycles m`, then the homology classes of `c`
in degree `n` and of `c'` in degree `m` are equal in the graded homology family. The case where
the transport sends `c` to `c'` itself is a special case. -/
private lemma mk_homologyπ_eq_of_cyclesIsoOfEq
    {K : CochainComplex (ModuleCat.{u} R) ℕ} {n m : ℕ} (h : n = m)
    (c : K.cycles n) (c' : K.cycles m)
    (hc : (K.homologyπ m).hom ((K.cyclesIsoOfEq h).hom.hom c) = (K.homologyπ m).hom c') :
    (GradedMonoid.mk n ((K.homologyπ n).hom c) : GradedMonoid (fun n ↦ K.homology n)) =
      GradedMonoid.mk m ((K.homologyπ m).hom c') := by
  have h_hom : (K.homologyIsoOfEq h).hom.hom ((K.homologyπ n).hom c) =
      (K.homologyπ m).hom c' := by
    have htransport := ConcreteCategory.congr_hom (K.homologyπ_comp_homologyIsoOfEq_hom h) c
    simp only [ConcreteCategory.comp_apply] at htransport
    rw [htransport, hc]
  exact Sigma.ext h
    (HEq.trans (HomologicalComplex.homologyIsoOfEq_hom_apply_heq K h
      ((K.homologyπ n).hom c)).symm (heq_of_eq h_hom))

/-- Left cycle unit gives a left unit on graded homology classes.

If a degree-zero cycle `e` is a left unit for the chain pairing on every degree-`q` cycle,
after `0 + q = q` transport, then pairing its homology class with any degree-`q` class gives
that class in the graded homology family. A left unit on every cycle of every degree is a
special case. -/
lemma pairHomology_one_mul_mk
    {K : CochainComplex (ModuleCat.{u} R) ℕ}
    (P : CochainGradedPairing K K K)
    (e : K.cycles 0) (q : ℕ)
    (hleft : ∀ (y : K.cycles q),
      (K.XIsoOfEq (Nat.zero_add q)).hom.hom
          ((P.pair 0 q).hom ((K.iCycles 0).hom e ⊗ₜ[R] (K.iCycles q).hom y)) =
        (K.iCycles q).hom y)
    (y : K.homology q) :
    (GradedMonoid.mk (0 + q)
        ((P.pairHomology 0 q).hom (homologyUnitClass R e ⊗ₜ[R] y)) :
      GradedMonoid (fun n ↦ K.homology n)) =
      GradedMonoid.mk q y := by
  obtain ⟨y₀, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ q)).mp inferInstance y
  rw [homologyUnitClass, pairHomology_π_apply R P 0 q e y₀]
  exact mk_homologyπ_eq_of_cyclesIsoOfEq R (Nat.zero_add q)
    ((P.pairCycles 0 q).hom (e ⊗ₜ[R] y₀)) y₀
    (congrArg _ (cyclesIsoOfEq_hom_apply_of_iCycles R (Nat.zero_add q)
      ((P.pairCycles 0 q).hom (e ⊗ₜ[R] y₀)) y₀
      (by rw [pairCycles_i_apply R]; exact hleft y₀)))

/-- Right cycle unit gives a right unit on graded homology classes.

If a degree-zero cycle `e` is a right unit for the chain pairing on every degree-`p` cycle,
after `p + 0 = p` transport, then pairing any degree-`p` homology class with the class of `e`
gives the same graded element. A right unit on every cycle of every degree is a special case. -/
lemma pairHomology_mul_one_mk
    {K : CochainComplex (ModuleCat.{u} R) ℕ}
    (P : CochainGradedPairing K K K)
    (e : K.cycles 0) (p : ℕ)
    (hright : ∀ (x : K.cycles p),
      (K.XIsoOfEq (Nat.add_zero p)).hom.hom
          ((P.pair p 0).hom ((K.iCycles p).hom x ⊗ₜ[R] (K.iCycles 0).hom e)) =
        (K.iCycles p).hom x)
    (x : K.homology p) :
    (GradedMonoid.mk (p + 0)
        ((P.pairHomology p 0).hom (x ⊗ₜ[R] homologyUnitClass R e)) :
      GradedMonoid (fun n ↦ K.homology n)) =
      GradedMonoid.mk p x := by
  obtain ⟨x₀, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ p)).mp inferInstance x
  rw [homologyUnitClass, pairHomology_π_apply R P p 0 x₀ e]
  exact mk_homologyπ_eq_of_cyclesIsoOfEq R (Nat.add_zero p)
    ((P.pairCycles p 0).hom (x₀ ⊗ₜ[R] e)) x₀
    (congrArg _ (cyclesIsoOfEq_hom_apply_of_iCycles R (Nat.add_zero p)
      ((P.pairCycles p 0).hom (x₀ ⊗ₜ[R] e)) x₀
      (by rw [pairCycles_i_apply R]; exact hright x₀)))

private theorem pairHomology_assoc_mk
    {K : CochainComplex (ModuleCat.{u} R) ℕ}
    (P : CochainGradedPairing K K K) (p q r : ℕ)
    (h_assoc : ∀ (x : K.cycles p) (y : K.cycles q) (z : K.cycles r),
      ((K.cyclesIsoOfEq (Nat.add_assoc p q r)).hom.hom)
          ((P.pairCycles (p + q) r).hom
            ((P.pairCycles p q).hom (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
        (P.pairCycles p (q + r)).hom
          (x ⊗ₜ[R] (P.pairCycles q r).hom (y ⊗ₜ[R] z)))
    (x : K.homology p) (y : K.homology q) (z : K.homology r) :
    (GradedMonoid.mk ((p + q) + r)
        ((P.pairHomology (p + q) r).hom
          ((P.pairHomology p q).hom (x ⊗ₜ[R] y) ⊗ₜ[R] z)) :
      GradedMonoid (fun n ↦ K.homology n)) =
      GradedMonoid.mk (p + (q + r))
        ((P.pairHomology p (q + r)).hom
          (x ⊗ₜ[R] (P.pairHomology q r).hom (y ⊗ₜ[R] z))) := by
  obtain ⟨x₀, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ p)).mp inferInstance x
  obtain ⟨y₀, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ q)).mp inferInstance y
  obtain ⟨z₀, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ r)).mp inferInstance z
  rw [pairHomology_π_apply R P p q x₀ y₀,
    pairHomology_π_apply R P (p + q) r ((P.pairCycles p q).hom (x₀ ⊗ₜ[R] y₀)) z₀,
    pairHomology_π_apply R P q r y₀ z₀,
    pairHomology_π_apply R P p (q + r) x₀ ((P.pairCycles q r).hom (y₀ ⊗ₜ[R] z₀))]
  apply mk_homologyπ_eq_of_cyclesIsoOfEq R (Nat.add_assoc p q r)
  exact congrArg _ (h_assoc x₀ y₀ z₀)

/-- Associative chain pairing gives associative graded homology products.

Assume the two iterated chain pairings agree on the inclusions of all cycles of degrees `p`, `q`
and `r` after the degree transport `(p + q) + r = p + (q + r)`. Then the corresponding iterated
homology pairings give equal elements of the graded homology family. Agreement on all chain
terms of all degrees is a special case. -/
theorem pairHomology_assoc_mk_of_pair
    {K : CochainComplex (ModuleCat.{u} R) ℕ}
    (P : CochainGradedPairing K K K) (p q r : ℕ)
    (h_assoc : ∀ (x : K.cycles p) (y : K.cycles q) (z : K.cycles r),
      (K.XIsoOfEq (Nat.add_assoc p q r)).hom.hom
          ((P.pair (p + q) r).hom ((P.pair p q).hom
            ((K.iCycles p).hom x ⊗ₜ[R] (K.iCycles q).hom y) ⊗ₜ[R] (K.iCycles r).hom z)) =
        (P.pair p (q + r)).hom ((K.iCycles p).hom x ⊗ₜ[R]
          (P.pair q r).hom ((K.iCycles q).hom y ⊗ₜ[R] (K.iCycles r).hom z)))
    (x : K.homology p) (y : K.homology q) (z : K.homology r) :
    (GradedMonoid.mk ((p + q) + r)
        ((P.pairHomology (p + q) r).hom
          ((P.pairHomology p q).hom (x ⊗ₜ[R] y) ⊗ₜ[R] z)) :
      GradedMonoid (fun n ↦ K.homology n)) =
      GradedMonoid.mk (p + (q + r))
        ((P.pairHomology p (q + r)).hom
          (x ⊗ₜ[R] (P.pairHomology q r).hom (y ⊗ₜ[R] z))) := by
  apply pairHomology_assoc_mk R P p q r
  intro x y z
  apply cyclesIsoOfEq_hom_apply_of_iCycles R
  simp only [pairCycles_i_apply R]
  exact h_assoc x y z

end HomologicalComplex.CochainGradedPairing

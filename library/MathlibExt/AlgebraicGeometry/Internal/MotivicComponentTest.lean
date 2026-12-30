/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicGeneric
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Specialisation at a generic component

For a pair of equations, suppose every solution on a principal open factors through one
domain-valued solution. Its kernel equals the ideal of each prime generically reduced component
meeting that open. We also transfer algebraic independence along a specialisation.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- A prime containing the equations and lying below a generic component contains it. -/
private theorem generic_le_of_le {p q : A} {P Q : Ideal A} [Q.IsPrime]
    (hP : GenericComponent p q P) (hQ : Ideal.span {p, q} ≤ Q) (h : Q ≤ P) : P ≤ Q := by
  intro x hx
  obtain ⟨y, hy, he⟩ := hP.2 x hx
  exact ((Ideal.IsPrime.mem_or_mem (inferInstance : Q.IsPrime)) (hQ he)).resolve_left
    (fun h' => hy (h h'))

/-- If every solution with `t` invertible factors through a domain-valued solution `i`, a prime `P`
satisfying `GenericComponent p q P` and `t ∉ P` equals the kernel of `i`. -/
theorem kernel_of_component [IsDomain B] {p q t : A} (i : A →ₐ[k] B)
    (hp : i p = 0) (hq : i q = 0)
    (hl : ∀ (R : Type) [_r : CommRing R] [_a : Algebra k R] (j : A →ₐ[k] R),
      j p = 0 → j q = 0 → IsUnit (j t) → ∃ f : B →ₐ[k] R, f.comp i = j)
    {P : Ideal A} [P.IsPrime] (hP : GenericComponent p q P) (ht : t ∉ P) : P = RingHom.ker i := by
  let R := FractionRing (A ⧸ P)
  let f := IsScalarTower.toAlgHom k (A ⧸ P) R
  let π := Ideal.Quotient.mkₐ k P
  let φ := f.comp π
  have hf : Function.Injective f := IsFractionRing.injective (A ⧸ P) R
  have hφ (x : A) : φ x = 0 ↔ x ∈ P := by
    change f (π x) = 0 ↔ _
    rw [map_eq_zero_iff f hf]
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨g, hg⟩ := hl R φ ((hφ p).mpr (hP.1 (Ideal.subset_span (by simp))))
    ((hφ q).mpr (hP.1 (Ideal.subset_span (by simp)))) (isUnit_iff_ne_zero.mpr ((hφ t).not.mpr ht))
  have hle : RingHom.ker i ≤ P := by
    intro x hx
    rw [← hφ, ← hg, AlgHom.comp_apply, show i x = 0 from hx, map_zero]
  have : (RingHom.ker i).IsPrime := RingHom.ker_isPrime _
  exact le_antisymm (generic_le_of_le hP (Ideal.span_le.mpr (Set.pair_subset_iff.mpr
    ⟨hp, hq⟩)) hle) hle

/-- Independence transfers from a specialisation to a field-valued generic point. -/
theorem independent_at_generic {σ K L : Type} [Field K] [Algebra k K] [Field L] [Algebra k L]
    {f : A →ₐ[k] K} {g : A →ₐ[k] L} (h : RingHom.ker f ≤ RingHom.ker g)
    (x : σ → A) (hg : AlgebraicIndependent k (g ∘ x)) : AlgebraicIndependent k (f ∘ x) := by
  have he (F : Type) [Field F] [Algebra k F] (i : A →ₐ[k] F) :
      MvPolynomial.aeval (i ∘ x) = i.comp (MvPolynomial.aeval x) := by
    ext s : 1
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, Function.comp_apply]
  rw [algebraicIndependent_iff_injective_aeval] at hg ⊢
  rw [he _ f]
  rw [he _ g] at hg
  intro p q hpq
  apply hg
  change g (MvPolynomial.aeval x p) = g (MvPolynomial.aeval x q)
  rw [← sub_eq_zero, ← map_sub]
  apply h
  change f (MvPolynomial.aeval x p - MvPolynomial.aeval x q) = 0
  rw [map_sub, sub_eq_zero]
  exact hpq

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

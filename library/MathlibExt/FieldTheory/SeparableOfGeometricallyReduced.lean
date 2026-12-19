/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.TensorProduct.Free

/-!
# A geometrically reduced algebraic field extension is separable

Let `L/k` be an algebraic field extension. If `L` is geometrically reduced over `k`, that is,
`k̄ ⊗[k] L` is reduced for an algebraic closure `k̄` of `k` (Mathlib's
`Algebra.isGeometricallyReduced_field_iff`), then `L/k` is separable
(`Algebra.IsSeparable.of_isGeometricallyReduced`).

For `x ∈ L` with inseparable minimal polynomial `f`, the image of `f` over `k̄` is not squarefree,
`f = g² q` with `g` not a unit, and `h = g q` has degree less than that of `f`. In
`k̄ ⊗[k] k⟮x⟯`, with the basis `1 ⊗ xⁱ`, `i < deg f`, the element `h(1 ⊗ x)` is then nonzero, and
its square `f(1 ⊗ x) q(1 ⊗ x)` is zero. As `k⟮x⟯ ⊆ L`, `k⟮x⟯` is geometrically reduced too, a
contradiction.

## Main results

* `Algebra.IsSeparable.of_isGeometricallyReduced`.

## References

* The Stacks project, Lemma 10.44.2 (Tag 030W), (4) ⇒ (1), for a field extension in characteristic
  `p > 0`, with Lemma 10.44.4 (Tag 030V), (4) ⇔ (5), for the definition of geometric reducedness
  through `k̄`.
-/

@[expose] public section

open Polynomial
open scoped TensorProduct IntermediateField

namespace Algebra

-- For a power basis `pb` of `E` over `k` whose generator has an inseparable minimal polynomial,
-- `K ⊗[k] E` is not reduced for a perfect extension `K` of `k`: `h(1 ⊗ gen)` is a nonzero
-- element of square zero, for `h = g q` where `f = g² q` over `K`.
theorem not_isReduced_tensorProduct_of_not_separable {k E : Type*} [Field k] [CommRing E]
    [Algebra k E] (K : Type*) [Field K] [Algebra k K] [PerfectField K] (pb : PowerBasis k E)
    (hsep : ¬ (minpoly k pb.gen).Separable) : ¬ IsReduced (K ⊗[k] E) := by
  intro hred
  set f := minpoly k pb.gen with hf
  have hf0 : f ≠ 0 := minpoly.ne_zero pb.isIntegral_gen
  set F := f.map (algebraMap k K) with hF
  have hF0 : F ≠ 0 := Polynomial.map_ne_zero hf0
  have hFsep : ¬ Squarefree F := by
    rwa [← PerfectField.separable_iff_squarefree, Polynomial.separable_map]
  obtain ⟨g, ⟨q, hq⟩, hgu⟩ : ∃ g, g * g ∣ F ∧ ¬ IsUnit g := by
    simpa [Squarefree, not_forall, exists_prop] using hFsep
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_mul] at hq
    exact hF0 hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hF0 hq
  set h := g * q with hh
  have hh0 : h ≠ 0 := mul_ne_zero hg0 hq0
  -- `h` has degree less than `pb.dim`
  have hgdeg : 0 < g.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hg0 hgu)
  have hFdeg : F.natDegree = pb.dim := by
    rw [hF, Polynomial.natDegree_map, hf, pb.natDegree_minpoly]
  have hdeg : h.natDegree < pb.dim := by
    have : F.natDegree = g.natDegree + h.natDegree := by
      rw [hq, hh, mul_assoc, Polynomial.natDegree_mul hg0 hh0]
    omega
  -- the element `y = 1 ⊗ gen` is a root of `F`
  set y : K ⊗[k] E := 1 ⊗ₜ[k] pb.gen with hy
  have hyF : aeval y F = 0 := by
    have : y = Algebra.TensorProduct.includeRight pb.gen := rfl
    rw [hF, Polynomial.aeval_map_algebraMap, this, Polynomial.aeval_algHom_apply, hf,
      minpoly.aeval, map_zero]
  -- `h(y)` squares to zero
  have hsq : aeval y h ^ 2 = 0 := by
    have : h ^ 2 = F * q := by rw [hq, hh]; ring
    rw [← map_pow, this, map_mul, hyF, zero_mul]
  have hzero : aeval y h = 0 := hred.eq_zero _ ⟨2, hsq⟩
  -- but `h(y)` is a nontrivial combination of the basis `1 ⊗ genⁱ`
  set b := Algebra.TensorProduct.basis K pb.basis with hb
  have hsum : aeval y h = ∑ i : Fin pb.dim, h.coeff i • b i := by
    rw [Polynomial.aeval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb, Algebra.TensorProduct.basis_apply, pb.coe_basis, hy, Algebra.TensorProduct.tmul_pow,
      one_pow]
  rw [hsum] at hzero
  have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent _ hzero
  apply hh0
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < pb.dim
  · exact hcoeff ⟨n, hn⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **A geometrically reduced algebraic field extension is separable.** Let `L/k` be an algebraic
extension of fields such that `L` is geometrically reduced over `k`
(`Algebra.IsGeometricallyReduced k L`: `k̄ ⊗[k] L` is reduced for the algebraic closure `k̄` of
`k`). Then `L/k` is separable.

Source: the Stacks project, Lemma 10.44.2 (Tag 030W), (4) ⇒ (1), with Lemma 10.44.4 (Tag 030V)
for geometric reducedness through `k̄`; in characteristic `0` the statement is immediate. -/
@[stacks 030W]
theorem IsSeparable.of_isGeometricallyReduced {k L : Type*} [Field k] [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L] [Algebra.IsGeometricallyReduced k L] : Algebra.IsSeparable k L := by
  refine ⟨fun x => ?_⟩
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  by_contra hsep
  have : Algebra.IsGeometricallyReduced k k⟮x⟯ :=
    Algebra.IsGeometricallyReduced.of_injective (IntermediateField.val k⟮x⟯) Subtype.val_injective
  have hred : IsReduced (AlgebraicClosure k ⊗[k] k⟮x⟯) :=
    (Algebra.isGeometricallyReduced_field_iff k _).mp inferInstance
  refine not_isReduced_tensorProduct_of_not_separable (AlgebraicClosure k)
    (IntermediateField.adjoin.powerBasis hx) ?_ hred
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  exact hsep

end Algebra

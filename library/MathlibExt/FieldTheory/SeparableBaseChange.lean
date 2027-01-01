/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.FieldTheory.Separable
import MathlibExt.FieldTheory.SeparableClosedTensorField

/-!
# Field extensions stay irreducible under finite separable base change

* `PrimeSpectrum.irreducibleSpace_tensorProduct_of_isSeparable`: if `k` is algebraically closed in
  the field `K` and `k'/k` is finite separable, then the spectrum of `K ⊗[k] k'` is irreducible.

By the primitive element theorem, `k' ≅ k[T]/(P)` with `P` the minimal polynomial of a primitive
element, so `K ⊗[k] k' ≅ K[T]/(P)`. A monic factor of `P` in `K[T]` has coefficients integral over
`k`, hence in `k`; so `P` stays irreducible over `K`, and `K ⊗[k] k'` is a domain.

Reference: the Stacks project, Algebra, proof of Lemma 10.47.8 (Tag 037P) and Lemma 10.38.5
(Tag 00H6).
-/

@[expose] public section

open TensorProduct

universe u v w

/-- The finite base change in the spectrum theorem is a domain. We retain its finiteness
hypothesis here, though the tensor field criterion works for any separable extension. -/
private theorem isDomain_tensorProduct {k : Type u} {K : Type v} {k' : Type w} [Field k] [Field K]
    [Field k'] [Algebra k K] [Algebra k k'] [IsIntegrallyClosedIn k K]
    [_finite : FiniteDimensional k k'] [Algebra.IsSeparable k k'] : IsDomain (K ⊗[k] k') :=
  (Algebra.TensorProduct.isField_of_isSeparable_of_forall_isSeparable_mem_range k K k'
    (fun _ hy => IsIntegrallyClosedIn.algebraMap_eq_of_integral hy.isIntegral)).isDomain

/-- **Field extensions stay irreducible under finite separable base change.** Let `K/k` be a field
extension in which `k` is algebraically closed (`IsIntegrallyClosedIn k K`), and `k'/k` a finite
separable field extension. Then the spectrum of `K ⊗[k] k'` is irreducible. -/
theorem PrimeSpectrum.irreducibleSpace_tensorProduct_of_isSeparable (k : Type u) (K : Type v)
    (k' : Type w) [Field k] [Field K] [Field k'] [Algebra k K] [Algebra k k']
    [IsIntegrallyClosedIn k K] [FiniteDimensional k k'] [Algebra.IsSeparable k k'] :
    IrreducibleSpace (PrimeSpectrum (K ⊗[k] k')) := by
  have := isDomain_tensorProduct (k := k) (K := K) (k' := k')
  infer_instance

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathlibExt.LinearAlgebra.Trace.InvariantSubmodule

/-!
# Hopf's trace formula for bounded chain endomorphisms

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.C,
  proof of Theorem 2C.3, pp. 180–181. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex LinearMap

universe u v

namespace ChainComplex

variable {k : Type u} [Field k]

private theorem trace_equiv {A B : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (e : A ≃ₗ[k] B) (f : A →ₗ[k] A) (g : B →ₗ[k] B)
    (h : ∀ x, e (f x) = g (e x)) : trace k A f = trace k B g := by
  have he : e.conj f = g := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simpa using h x
  rw [← he, trace_conj']

private theorem trace_short_exact {A B D : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup D] [Module k D] [FiniteDimensional k B]
    (i : A →ₗ[k] B) (p : B →ₗ[k] D) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : i.range = p.ker) (f : A →ₗ[k] A) (g : B →ₗ[k] B) (h : D →ₗ[k] D)
    (left : ∀ x, i (f x) = g (i x)) (right : ∀ x, p (g x) = h (p x)) :
    trace k B g = trace k A f + trace k D h := by
  have w : p.comp g = h.comp p := LinearMap.ext right
  rw [trace_eq_trace_restrict_ker_add_of_surjective p g h hp w]
  congr 1
  let e := (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ hex)
  symm
  apply trace_equiv e
  exact fun x => Subtype.ext (left x)

variable {C : ChainComplex (ModuleCat.{v} k) ℕ} (f : C ⟶ C)

private abbrev B (i : ℕ) := (C.homologyπ i).hom.ker

private def boundaryAction (i : ℕ) : B (C := C) i →ₗ[k] B (C := C) i :=
  (cyclesMap f i).hom.restrict fun x hx => by
    change (C.homologyπ i) ((cyclesMap f i) x) = 0
    refine (ConcreteCategory.congr_hom (homologyπ_naturality f i).symm x).trans ?_
    exact (congrArg (homologyMap f i) (show (C.homologyπ i) x = 0 from hx)).trans
      ((homologyMap f i).hom.map_zero)

private def toBoundaries (i : ℕ) : C.X (i + 1) →ₗ[k] B (C := C) i :=
  (C.toCycles (i + 1) i).hom.codRestrict _ fun x =>
    ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (i + 1) i) x

private theorem ontoBoundaries (i : ℕ) : Function.Surjective (toBoundaries (C := C) i) := by
  let S := ShortComplex.mk _ _ (C.toCycles_comp_homologyπ (i + 1) i)
  have h : S.Exact := S.exact_of_g_is_cokernel (C.homologyIsCokernel (i + 1) i (by simp))
  intro y
  have hy : y.val ∈ (C.toCycles (i + 1) i).hom.range :=
    h.moduleCat_range_eq_ker.symm ▸ y.property
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

private theorem ker_toBoundaries (i : ℕ) : (C.iCycles (i + 1)).hom.range =
    (toBoundaries (C := C) i).ker := by
  let S := ShortComplex.mk _ _ (C.iCycles_d (i + 1) i)
  have h : S.Exact := S.exact_of_f_is_kernel (C.cyclesIsKernel (i + 1) i (by simp))
  change S.f.hom.range = _
  rw [h.moduleCat_range_eq_ker]
  ext x
  change (C.d (i + 1) i) x = 0 ↔ toBoundaries i x = 0
  have inj := (ModuleCat.mono_iff_injective (C.iCycles i)).mp inferInstance
  have he := ConcreteCategory.congr_hom (C.toCycles_i (i + 1) i) x
  constructor
  · intro hx
    apply Subtype.ext
    apply inj
    exact he.trans (hx.trans (C.iCycles i).hom.map_zero.symm)
  · intro hx
    exact he.symm.trans ((congrArg (C.iCycles i) (congrArg Subtype.val hx)).trans
      (C.iCycles i).hom.map_zero)

private abbrev bt (i : ℕ) := trace k _ (boundaryAction f i)
private abbrev zt (i : ℕ) := trace k _ (cyclesMap f i).hom
private abbrev ct (i : ℕ) := trace k _ (f.f i).hom
private abbrev ht (i : ℕ) := trace k _ (homologyMap f i).hom

variable [∀ n, FiniteDimensional k (C.X n)]

private theorem cycles_trace (i : ℕ) : zt f i = bt f i + ht f i := by
  have : FiniteDimensional k (C.cycles i) := FiniteDimensional.of_injective (C.iCycles i).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  apply trace_eq_trace_restrict_ker_add_of_surjective
  · exact (ModuleCat.epi_iff_surjective _).mp inferInstance
  · exact ModuleCat.hom_ext_iff.mp (homologyπ_naturality f i).symm

private theorem chains_trace_succ (i : ℕ) : ct f (i + 1) = zt f (i + 1) + bt f i := by
  apply trace_short_exact (C.iCycles (i + 1)).hom (toBoundaries i)
    ((ModuleCat.mono_iff_injective _).mp inferInstance) (ontoBoundaries i) (ker_toBoundaries i)
  · exact ConcreteCategory.congr_hom (cyclesMap_i f (i + 1))
  · intro x
    apply Subtype.ext
    apply (ModuleCat.mono_iff_injective (C.iCycles i)).mp inferInstance
    have w : f.f (i + 1) ≫ C.toCycles (i + 1) i ≫ C.iCycles i =
        C.toCycles (i + 1) i ≫ cyclesMap f i ≫ C.iCycles i := by simp
    exact ConcreteCategory.congr_hom w x

omit [∀ n, FiniteDimensional k (C.X n)] in
private theorem chains_trace_zero : ct f 0 = zt f 0 := by
  have : IsIso (C.iCycles 0) := C.isIso_iCycles _ _ (by simp) (C.shape 0 0 (by decide))
  exact (trace_equiv (asIso (C.iCycles 0)).toLinearEquiv _ _
    (ConcreteCategory.congr_hom (cyclesMap_i f 0))).symm

/-- **A bounded chain endomorphism has the same alternating trace on chains and homology.**
Let $C$ be a nonnegative chain complex of finite-dimensional vector spaces over a field $k$,
with $C_n=0$ for $n>N$. For a chain map $f:C\to C$, the alternating sum of the traces of
$f_n$ for $0\le n\le N$ equals the alternating sum of the traces induced on $H_n(C)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, proof of Theorem 2C.3, p. 181, for the cellular trace formula.
The statement here is for chain complexes over a field. -/
theorem alternating_trace_eq_homology_trace (N : ℕ) (hN : ∀ i, N < i → IsZero (C.X i)) :
    ∑ i ∈ Finset.range (N + 1), (-1 : k) ^ i * trace k _ (f.f i).hom =
      ∑ i ∈ Finset.range (N + 1), (-1 : k) ^ i * trace k _ (homologyMap f i).hom := by
  have partial_sum (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (-1 : k) ^ i * (ct f i - ht f i) =
      (-1 : k) ^ n * bt f n := by
    induction n with
    | zero => simp [chains_trace_zero f, cycles_trace f]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, chains_trace_succ, cycles_trace, pow_succ]
      ring
  have := ModuleCat.isZero_iff_subsingleton.mp (hN _ (Nat.lt_succ_self N))
  have := (ontoBoundaries (C := C) N).subsingleton
  have hb : boundaryAction f N = 0 := Subsingleton.elim _ _
  have e := partial_sum N
  simpa only [mul_sub, Finset.sum_sub_distrib, bt, hb, map_zero, mul_zero, sub_eq_zero] using e

end ChainComplex

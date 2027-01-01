/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Factorizations.Basic
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.ModelCategory.Lifting

/-!
# Strict lifting against acyclic monomorphisms

The native cochain lifting obstruction is a degree-one cocycle from the
cokernel of the left map to the kernel of the right map. If the left map is
a monic quasi-isomorphism, its cokernel is acyclic. A K-injective right kernel
therefore makes that actual obstruction a coboundary, and the native correction
constructs a strict cochain lift.

For a map into zero, an injective-term K-injective target supplies both the
degreewise liftings and the K-injective kernel. This gives a strict extension
of an original cochain map along an actual monic quasi-isomorphism. Bounded
injective targets earn the same conclusion from the native K-injective criterion.
No exactness of products, replacement-existence or strict-cotower hypothesis
is imposed.

Source: derived here from the native cochain obstruction and K-injective criteria.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

universe u v

namespace CochainComplex

open HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **A K-injective kernel kills the actual acyclic-monomorphism lifting obstruction.**
Let \(C\) be abelian with independent object/morphism universes. Let
\(i:A\to B\) be a monic quasi-isomorphism of integer cochain complexes and
let \(p:X\to Y\) be a cochain map. Suppose each \(p^n\) is epic with an
injective kernel and the actual complex \(\ker(p)\) is K-injective. Every
commuting square \(p\circ t=b\circ i\) has an actual lift
\(\ell:B\to X\) with \(\ell\circ i=t\) and \(p\circ\ell=b\).
The degreewise lifts give the native cocycle in
\(\operatorname{Hom}^1(\operatorname{coker}(i),\ker(p))\); acyclicity of
the actual cokernel and K-injectivity make it a coboundary.

Source: derived here. -/
theorem hasLiftingProperty_of_mono_quasiIso_of_kernel_isKInjective
    {A B X Y : CochainComplex C ℤ} (i : A ⟶ B) (p : X ⟶ Y)
    [Mono i] [QuasiIso i] (hp : degreewiseEpiWithInjectiveKernel p)
    [(kernel p).IsKInjective] : HasLiftingProperty i p where
  sq_hasLift {t b} sq := by
    let hsq (n : ℤ) : (sq.map (HomologicalComplex.eval C (.up ℤ) n)).LiftStruct := by
      have hi : Mono (i.f n) := inferInstance
      let sq' : CommSq (t.f n) (i.f n) (p.f n) (b.f n) :=
        sq.map (HomologicalComplex.eval C (.up ℤ) n)
      have liftProperty : HasLiftingProperty (i.f n) (p.f n) :=
        (hp n).hasLiftingProperty (i.f n)
      exact (liftProperty.sq_hasLift sq').exists_lift.some
    have cokernelZero : i ≫ cokernel.π i = 0 := cokernel.condition i
    have kernelZero : kernel.ι p ≫ p = 0 := kernel.condition p
    let β : Cocycle (cokernel i) (kernel p) 1 :=
      Lifting.cocycle₁ sq hsq (hπ := cokernelZero) (hι := kernelZero)
        (cokernelIsCokernel i) (kernelIsKernel p)
    have hQ : (cokernel i).Acyclic := by
      have hi : Mono i := inferInstance
      have hπ : Epi (cokernel.π i) := inferInstance
      have hS : (ShortComplex.cokernelSequence i).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i) hi hπ
      have hqi : QuasiIso i := inferInstance
      exact hS.acyclic_X₃ hqi
    obtain ⟨α, hα⟩ : ∃ α : Cochain (cokernel i) (kernel p) 0, δ 0 1 α = β.1 :=
      IsKInjective.eq_δ_of_cocycle β hQ 0 (by simp)
    exact Lifting.hasLift sq hsq (hπ := cokernelZero) (hι := kernelZero)
      (cokernelIsCokernel i) (kernelIsKernel p) α hα

/-- **An actual cochain map extends strictly to an injective-term K-injective target.**
Let \(C\) be abelian with independent object/morphism universes, let
\(u:K\to I\) be a monic quasi-isomorphism of integer cochain complexes,
and let \(J\) be K-injective with every term injective. For an actual
\(x:K\to J\), the result constructs \(a:I\to J\) satisfying
\(a\circ u=x\) as an equality of cochain maps. The map \(J\to0\) has
injective degreewise kernels, and its actual kernel is isomorphic to \(J\).
No bound on \(K,I,J\) or exact-product hypothesis is required.

Source: derived here. -/
theorem exists_strictCochainLift_of_mono_quasiIso
    {K I J : CochainComplex C ℤ} [J.IsKInjective] [∀ n : ℤ, Injective (J.X n)]
    (u : K ⟶ I) [Mono u] [QuasiIso u] (x : K ⟶ J) :
    ∃ a : I ⟶ J, u ≫ a = x := by
  let Z : CochainComplex C ℤ := 0
  let p : J ⟶ Z := 0
  have hZ : IsZero Z := isZero_zero (CochainComplex C ℤ)
  have hp : degreewiseEpiWithInjectiveKernel p :=
    (degreewiseEpiWithInjectiveKernel_iff_of_isZero p hZ).mpr
      (fun n => (inferInstance : Injective (J.X n)))
  let e : kernel p ≅ J := kernelZeroIsoSource (X := J) (Y := Z)
  have hKernel : (kernel p).IsKInjective := isKInjective_of_iso e.symm
  have liftProperty : HasLiftingProperty u p :=
    hasLiftingProperty_of_mono_quasiIso_of_kernel_isKInjective u p hp
  let sq : CommSq x u p (0 : I ⟶ Z) := ⟨by
    change x ≫ (0 : J ⟶ Z) = u ≫ (0 : I ⟶ Z)
    simp only [comp_zero]⟩
  let lift : sq.LiftStruct := (liftProperty.sq_hasLift sq).exists_lift.some
  exact ⟨lift.l, lift.fac_left⟩

/-- **A bounded injective target earns strict extension along an actual acyclic monomorphism.**
Let \(C\) be abelian in independent object/morphism universes and let
\(K,I,J\) be integer cochain complexes. Suppose \(J\) is strictly zero below
an integer \(d\) and every \(J^n\) is injective. For a monic quasi-isomorphism
\(u:K\to I\) and actual \(x:K\to J\), the result gives \(a:I\to J\)
with \(a\circ u=x\). Native bounded-below K-injectivity supplies the kernel
condition. The original source objects \(K,I\) have no bound imposed.

Source: derived here. -/
theorem exists_strictCochainLift_of_mono_quasiIso_of_bounded_injective
    {K I J : CochainComplex C ℤ} (u : K ⟶ I) [Mono u] [QuasiIso u]
    (x : K ⟶ J) (d : ℤ) [J.IsStrictlyGE d] [∀ n : ℤ, Injective (J.X n)] :
    ∃ a : I ⟶ J, u ≫ a = x := by
  have hJ : J.IsKInjective := isKInjective_of_injective J d
  exact exists_strictCochainLift_of_mono_quasiIso u x

end CochainComplex

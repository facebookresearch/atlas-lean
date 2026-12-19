/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveHomologyReader
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCoefficientMaps

/-!
# Original single-source cohomology classes mapped into native homology

For any source object, the actual cycle lift followed by the native homology
projection annihilates original coboundaries. Its additive quotient descent gives
an original comparison with morphisms into native homology. The comparison is
natural in both the original source coefficient and complex map. For a projective
source, its cycle characteristic identifies it with the canonical native reader.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma singleSource_cycle_condition (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj P) K n) :
    Cochain.fromSingleEquiv (zero_add n) (z : Cochain _ _ n) ≫ K.d n (n + 1) = 0 := by
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  simpa only [Cocycle.fromSingleMk_coe, Cochain.fromSingleEquiv_fromSingleMk] using hf

private def singleSourceCocycleCyclesAddHom (P : C) (K : CochainComplex C ℤ) (n : ℤ) :
    Cocycle ((CochainComplex.singleFunctor C 0).obj P) K n →+ (P ⟶ K.cycles n) where
  toFun z := K.liftCycles (Cochain.fromSingleEquiv (zero_add n) (z : Cochain _ _ n))
    (n + 1) ((ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl))
    (singleSource_cycle_condition P K n z)
  map_zero' := by
    apply (cancel_mono (K.iCycles n)).1
    simp only [HomologicalComplex.liftCycles_i, zero_comp, Cocycle.coe_zero, map_zero]
  map_add' z w := by
    apply (cancel_mono (K.iCycles n)).1
    simp only [HomologicalComplex.liftCycles_i, add_comp, Cocycle.coe_add, map_add]

private lemma singleSourceCocycleCyclesAddHom_fromSingle
    (P : C) (K : CochainComplex C ℤ) (n : ℤ) (f : P ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) :
    singleSourceCocycleCyclesAddHom P K n
        (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf) =
      K.liftCycles f (n + 1)
        ((ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)) hf := by
  apply (cancel_mono (K.iCycles n)).1
  simp only [singleSourceCocycleCyclesAddHom, HomologicalComplex.liftCycles_i,
    Cocycle.fromSingleMk_coe, Cochain.fromSingleEquiv_fromSingleMk]

private def singleSourceCocycleHomologyAddHom (P : C) (K : CochainComplex C ℤ) (n : ℤ) :
    Cocycle ((CochainComplex.singleFunctor C 0).obj P) K n →+ (P ⟶ K.homology n) :=
  (Preadditive.rightComp P (K.homologyπ n)).comp (singleSourceCocycleCyclesAddHom P K n)

private lemma singleSourceCocycleHomologyAddHom_boundary
    (P : C) (K : CochainComplex C ℤ) (n : ℤ) :
    coboundaries ((CochainComplex.singleFunctor C 0).obj P) K n ≤
      (singleSourceCocycleHomologyAddHom P K n).ker := by
  intro z hz
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  obtain ⟨g, hg⟩ := (Cocycle.fromSingleMk_mem_coboundaries_iff f
    (zero_add n) (n + 1) rfl hf (n - 1) (by simp)).1 hz
  change singleSourceCocycleCyclesAddHom P K n
      (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf) ≫ K.homologyπ n = 0
  rw [singleSourceCocycleCyclesAddHom_fromSingle]
  exact HomologicalComplex.liftCycles_homologyπ_eq_zero_of_boundary f (n + 1)
    ((ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)) g hg.symm

/-- **An arbitrary original source gives an additive quotient map into native homology.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom world $v$, an arbitrary object $P$,
integer complex $K$ and $n\in\mathbb Z$. The actual cycle projection descends to
$\sigma_{P,K,n}:H^n\operatorname{Hom}(P[0],K)\to\operatorname{Hom}_C(P,H^n(K))$.
On the original class of $f:P\to K^n$ with $f;d=0$, it sends $[f]$ to
$\operatorname{liftCycles}(f);\pi_n$. Native boundary vanishing earns the descent.
No projectivity hypothesis is required to define this additive map.

Source: derived here. -/
def singleSourceHomologyComparison (P : C) (K : CochainComplex C ℤ) (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n →+ (P ⟶ K.homology n) :=
  CohomologyClass.descAddMonoidHom (singleSourceCocycleHomologyAddHom P K n)
    (singleSourceCocycleHomologyAddHom_boundary P K n)

/-- **The arbitrary-source comparison retains the actual native cycle projection.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom world $v$, arbitrary $P$, integer
complex $K$, $n\in\mathbb Z$, $f:P\to K^n$ and $f;d^{n,n+1}=0$.
For the native original class $[f]\in H^n\operatorname{Hom}(P[0],K)$,
$\sigma_{P,K,n}([f])=\operatorname{liftCycles}(f);\pi_n:P\to H^n(K)$.
Here $\sigma$ is the earned additive descent and $\pi_n$ the native homology projection.

Source: derived here. -/
lemma singleSourceHomologyComparison_fromSingle (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (f : P ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0) :
    singleSourceHomologyComparison P K n
        (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) =
      K.liftCycles f (n + 1)
        ((ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)) hf ≫ K.homologyπ n := by
  change singleSourceCocycleCyclesAddHom P K n
      (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf) ≫ K.homologyπ n = _
  rw [singleSourceCocycleCyclesAddHom_fromSingle]

/-- **Projectivity identifies the arbitrary-source map with the canonical native reader.**
For abelian $C:\mathrm{Type}\,u$ with Hom world $v$, projective $P$, integer
complex $K$ and $n\in\mathbb Z$, the earned additive map $\sigma_{P,K,n}$ equals
$\rho_{P,K,n}$ as an additive homomorphism. The right side is the existing canonical
composite through the native Hom complex and the representable homology isomorphism.
The equality follows from their original cycle/projection characteristics.

Source: derived here. -/
lemma singleSourceHomologyComparison_eq_projectiveReader
    (P : C) [Projective P] (K : CochainComplex C ℤ) (n : ℤ) :
    singleSourceHomologyComparison P K n =
      (projectiveHomologyReader P K n).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro x
  change singleSourceHomologyComparison P K n x = projectiveHomologyReader P K n x
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  rw [singleSourceHomologyComparison_fromSingle, projectiveHomologyReader_fromSingle]

/-- **The arbitrary-source quotient comparison is natural in the original complex map.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom world $v$, arbitrary $P$, integer
complexes $K,L$, $n\in\mathbb Z$, $a:K\to L$ and
$x\in H^n\operatorname{Hom}(P[0],K)$.
Then $\sigma_{P,L,n}(a_*x)=\sigma_{P,K,n}(x);H^n(a)$ for the earned original
postcomposition map. Native cycles and homology projections give the equality.

Source: derived here. -/
lemma singleSourceHomologyComparison_complex_naturality
    (P : C) {K L : CochainComplex C ℤ} (n : ℤ) (a : K ⟶ L)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    singleSourceHomologyComparison P L n (CohomologyClass.postcompAddHom a x) =
      singleSourceHomologyComparison P K n x ≫ HomologicalComplex.homologyMap a n := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  rw [CohomologyClass.postcompAddHom_mk,
    ← Cocycle.fromSingleMk_postcomp f (zero_add n) (n + 1) rfl hf a,
    singleSourceHomologyComparison_fromSingle, singleSourceHomologyComparison_fromSingle]
  have hk : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)
  symm
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality a n,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap f (n + 1) hk hf a]

/-- **The arbitrary-source comparison retains a noninvertible original source coefficient.**
For abelian $C:\mathrm{Type}\,u$ with Hom world $v$, arbitrary objects $P,P'$,
integer complex $K$, $n\in\mathbb Z$, $b:P'\to P$ and
$x\in H^n\operatorname{Hom}(P[0],K)$, one has
$\sigma_{P',K,n}(b[0]^*x)=b;\sigma_{P,K,n}(x)$.
The original source coefficient is unrestricted; the comparison needs no projective model.

Source: derived here. -/
lemma singleSourceHomologyComparison_source_naturality
    {P P' : C} (K : CochainComplex C ℤ) (n : ℤ) (b : P' ⟶ P)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    singleSourceHomologyComparison P' K n
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map b) x) =
      b ≫ singleSourceHomologyComparison P K n x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  rw [CohomologyClass.precompAddHom_mk,
    ← Cocycle.fromSingleMk_precomp b f (zero_add n) (n + 1) rfl hf,
    singleSourceHomologyComparison_fromSingle, singleSourceHomologyComparison_fromSingle]
  have hk : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)
  rw [← HomologicalComplex.comp_liftCycles f (n + 1) hk hf b, Category.assoc]

end CochainComplex.HomComplex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.LocalizedLattices
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Support
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Local frames of full lattices

Let $L$ be a full lattice in $T[1/r]^n$, finite locally free of rank $n$ over $T$. At any
prime of $T$, a basis of the stalk gives $n$ elements of $L$ whose span contains $aL$ for some
$a$ outside the prime. If $n$ columns already span $L$ over $T$, they form an invertible matrix
over $T[1/r]$.
-/

@[expose] public noncomputable section

open MathlibExt.LinearAlgebra.LocalizedLattices
open scoped TensorProduct
namespace MathlibExt.LinearAlgebra.LocalizedLatticeFrames
variable {T : Type} [CommRing T] {r : T} {n : ℕ}

/-- **Generators near a prime.** Fix a full rank-$n$ lattice $L$ in $T[1/r]^n$ and a prime
ideal $\mathfrak p$ of $T$. There are $n$ elements of $L$ whose $T$-span contains $aL$ for
some $a\notin\mathfrak p$. The scalar $a$ works for every element of $L$. This statement for a
commutative ring $T$ is derived here; Zhu treats lattices over Witt rings.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(§1.2.1, p. 9)][zhu2014affine]. -/
theorem exists_local_generators (L : Lattice T r n) (x : PrimeSpectrum T) :
    ∃ a ∉ x.asIdeal, ∃ v : Fin n → L.module,
      ∀ l : L.module, a • l ∈ Submodule.span T (Set.range v) := by
  let S := x.asIdeal.primeCompl
  let U := Localization.AtPrime x.asIdeal
  let M := L.module
  let e := LocalizedModule.equivTensorProduct S M
  obtain ⟨hf, hn⟩ := L.rank x
  have free : Module.Free U (LocalizedModule S M) := Module.Free.of_equiv e.symm
  have hdim : Module.finrank U (LocalizedModule S M) = n := e.finrank_eq.trans hn
  let b := Module.finBasisOfFinrankEq U (LocalizedModule S M) hdim
  let f : (Fin n →₀ T) →ₗ[T] (Fin n →₀ U) := Finsupp.mapRange.linearMap (Algebra.linearMap T U)
  let g : M →ₗ[T] LocalizedModule S M := LocalizedModule.mkLinearMap S M
  let j : (Fin n →₀ U) →ₗ[T] LocalizedModule S M := (b.repr.symm.restrictScalars T).toLinearMap
  have hj : Function.Surjective j := b.repr.symm.surjective
  have hf' : IsLocalizedModule S f := by dsimp [f, S, U]; infer_instance
  have hg' : IsLocalizedModule S g := by dsimp [g]; infer_instance
  obtain ⟨φ, -, -, hs⟩ := Module.exists_localizedMap_surjective_of_surjective
    (M := Fin n →₀ T) (N := ↥L.module) (Mₚ := Fin n →₀ U) (Nₚ := LocalizedModule S M)
    S f g (ϕ := j) hj
  have hloc : Function.Surjective (LocalizedModule.map S φ) := by
    rw [LocalizedModule.coe_map_eq f g]
    exact (IsLocalizedModule.iso S g).symm.surjective.comp
      (hs.comp (IsLocalizedModule.iso S f).surjective)
  have hor : x ∉ Module.support T (M ⧸ φ.range) := Module.notMem_support_iff.mpr
    ((φ.localizedMap_surjective_iff_subsingleton_localized_coker S).mp hloc)
  obtain ⟨a, ha, hx⟩ := Set.not_subset.mp (mt Module.mem_support_iff_of_finite.mpr hor)
  refine ⟨a, hx, fun i ↦ φ (Finsupp.single i 1), ?_⟩
  intro l
  have he : a • l ∈ φ.range := (Submodule.Quotient.mk_eq_zero _).mp
    (Module.mem_annihilator.mp ha (Submodule.Quotient.mk l))
  have hspan := (Finsupp.basisSingleOne (ι := Fin n) (R := T)).span_eq
  rw [← Submodule.map_top, ← hspan, Submodule.map_span, ← Set.range_comp] at he
  exact he

/-- **The image of the standard module is the column span.** Let $S=T[1/r]$, and let $L_0$
be the image of $T^n\to S^n$. For any $n\times n$ matrix $G$ over $S$, the image $G(L_0)$
is the $T$-span of its columns; $G$ need not be invertible. This matrix calculation applies
to the standard Witt lattice in Zhu's description and is proved here for any commutative $T$.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(§1.2.1, p. 9)][zhu2014affine]. -/
theorem image_standard (G : Matrix (Fin n) (Fin n) (FractionRing T r)) :
    (standard T r n).map (G.mulVecLin.restrictScalars T) = Submodule.span T (Set.range G.col) := by
  classical
  change (LinearMap.range (standardMap T r n)).map _ = _
  rw [← LinearMap.range_comp, ← Submodule.map_top,
    ← (Pi.basisFun T (Fin n)).span_eq, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  change G.mulVec ((standardMap T r n) (Pi.basisFun T (Fin n) i)) = G.col i
  have col : (standardMap T r n) (Pi.basisFun T (Fin n) i) = Pi.single i 1 := by
    ext j
    change algebraMap T (FractionRing T r) (Pi.basisFun T (Fin n) i j) = _
    by_cases h : j = i <;> simp [Pi.basisFun_apply, h]
  rw [col, Matrix.mulVec_single_one]

/-- **A full lattice with a frame is a matrix translate.** Put $S=T[1/r]$, and let $L_0$ be
the image of $T^n$ in $S^n$. If $n$ vectors span a full lattice $L$ over $T$, then some
$g\in\mathrm{GL}_n(S)$ satisfies $g(L_0)=L$. Fullness makes the matrix of the spanning
vectors surjective over $S$. This argument is derived here for general $T$; Zhu gives the
Witt-lattice interpretation.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(§1.2.1, p. 9)][zhu2014affine]. -/
theorem exists_matrix (L : Lattice T r n) (v : Fin n → Ambient T r n)
    (hv : Submodule.span T (Set.range v) = L.module) :
    ∃ g : GL (Fin n) (FractionRing T r),
      (standard T r n).map (g.val.mulVecLin.restrictScalars T) = L.module := by
  let G : Matrix (Fin n) (Fin n) (FractionRing T r) := fun i j ↦ v j i
  let U := Submodule.span (FractionRing T r) (Set.range v)
  have hle : L.module ≤ U.restrictScalars T := by
    rw [← hv]; exact Submodule.span_le.mpr Submodule.subset_span
  have htop : U = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    obtain ⟨t, rfl⟩ := L.full.2 z
    induction t using TensorProduct.inductionOn with
    | tmul a l => exact U.smul_mem a (hle l.property)
    | add y z hy hz => rw [map_add]; exact U.add_mem hy hz
  have hg : IsUnit G := Matrix.mulVec_surjective_iff_isUnit.mp
    (LinearMap.range_eq_top.mp (G.range_mulVecLin.trans htop))
  exact ⟨hg.unit, (image_standard G).trans hv⟩

end MathlibExt.LinearAlgebra.LocalizedLatticeFrames

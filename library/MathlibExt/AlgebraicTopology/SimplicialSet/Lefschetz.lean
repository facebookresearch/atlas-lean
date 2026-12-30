/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.HopfTrace
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Lefschetz numbers of finite simplicial endomorphisms

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.C,
  Theorem 2C.3 and its proof, pp. 179–181. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite Module
open scoped Simplicial

universe u

namespace SSet

section CommRing

variable {X : SSet.{u}} (f : X ⟶ X) (k : Type u) [CommRing k]

private abbrev R := ModuleCat.of k k

private def coords (n : ℕ) :
    ((X.normalizedChainComplex (R k)).X n : ModuleCat k) ≅
      ModuleCat.of k (X.nonDegenerate n →₀ k) :=
  (X.isColimitCofanNormalizedChainComplex (R k) n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit k k _)

private theorem coords_single {n : ℕ} (x : X.nonDegenerate n) :
    (coords k (X := X) n).hom (X.ιNormalizedChainComplex (R := R k) x.val (1 : k)) =
      Finsupp.single x 1 :=
  ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom
    (X.isColimitCofanNormalizedChainComplex (R k) n) (ModuleCat.finsuppCoconeIsColimit k k _)
    (Discrete.mk x)) (1 : k)

private def ndBasis (n : ℕ) := Basis.ofRepr (coords (X := X) k n).toLinearEquiv

private theorem ndBasis_apply {n : ℕ} (x : X.nonDegenerate n) : ndBasis k n x =
    X.ιNormalizedChainComplex (R := R k) x.val (1 : k) := by
  apply (coords k n).toLinearEquiv.injective
  exact ((ndBasis k n).repr_self x).trans (coords_single k x).symm

/-- **The normalized chain trace counts fixed nondegenerate simplices.** Let $X$ be a
simplicial set with finitely many nondegenerate $n$-simplices and $f:X\to X$ a simplicial map.
On the normalized $n$-chains over a commutative ring $k$, the trace of $f$ equals the number,
viewed in $k$, of nondegenerate $n$-simplices sent to themselves.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, proof of Theorem 2C.3, p. 181, for the cellular diagonal-trace argument.
The fixed-simplex count here is for endomorphisms of simplicial sets. -/
theorem trace_normalizedChains_eq_card_fixed (n : ℕ) [Finite (X.nonDegenerate n)] :
    LinearMap.trace k _ ((normalizedChainComplexMap f (ModuleCat.of k k)).f n).hom =
      (Nat.card {x : X.nonDegenerate n // f.app _ x.val = x.val} : k) := by
  classical
  let _ := Fintype.ofFinite (X.nonDegenerate n)
  let g := (normalizedChainComplexMap f (R k)).f n
  let b := ndBasis (X := X) k n
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (b.repr (g (b x))) x = _
  have hg : g (b x) = X.ιNormalizedChainComplex (R := R k) (f.app _ x.val) (1 : k) := by
    rw [show b x = _ from ndBasis_apply k x]
    exact ConcreteCategory.congr_hom (ι_normalizedChainComplexMap_f f (R k) x.val) (1 : k)
  rw [hg]
  by_cases h : f.app _ x.val ∈ X.nonDegenerate n
  · let y : X.nonDegenerate n := ⟨_, h⟩
    have hy : (b.repr (X.ιNormalizedChainComplex (R := R k) y.val (1 : k))) =
        Finsupp.single y 1 := coords_single k y
    change b.repr (X.ιNormalizedChainComplex (R := R k) y.val (1 : k)) x = _
    rw [hy, Finsupp.single_apply]
    simp only [Subtype.ext_iff, y]
  · have ne : f.app _ x.val ≠ x.val := fun e => h (e.symm ▸ x.property)
    rw [X.ιNormalizedChainComplex_eq_zero _ ((X.mem_degenerate_iff_notMem_nonDegenerate _).mpr h)]
    simp [ne]

private theorem ordinary_trace_eq_normalized (n : ℕ) :
    LinearMap.trace k _ (homologyMap (chainComplexMap f (R k)) n).hom =
      LinearMap.trace k _ (homologyMap (normalizedChainComplexMap f (R k)) n).hom := by
  let e := (asIso (HomologicalComplex.homologyMap
    (X.toNormalizedChainComplex (R k)) n)).toLinearEquiv
  let g := homologyMap (chainComplexMap f (R k)) n
  let h := homologyMap (normalizedChainComplexMap f (R k)) n
  have w : homologyMap (X.toNormalizedChainComplex (R k)) n ≫ h =
      g ≫ homologyMap (X.toNormalizedChainComplex (R k)) n := by
    dsimp only [g, h]
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      toNormalizedChainComplex_normalizedChainComplexMap]
  have he : e.conj g.hom = h.hom := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact (ConcreteCategory.congr_hom w x).symm
  exact (LinearMap.trace_conj' g.hom e).symm.trans (congrArg (LinearMap.trace k _) he)

end CommRing

section Field

variable {X : SSet.{u}} (f : X ⟶ X) (k : Type u) [Field k]

/-- **The simplicial Lefschetz number counts fixed simplices with alternating signs.**
Let $X$ be a finite simplicial set with no nondegenerate simplices above degree $N$ and
$f:X\to X$ a simplicial map. Over a field $k$, the alternating trace of the induced maps on
simplicial homology equals the alternating count, in $k$, of the nondegenerate simplices
fixed by $f$ in degrees $0$ through $N$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, proof of Theorem 2C.3, pp. 180–181, for the chain trace formula.
The counting formula for finite simplicial sets over a field is derived here. -/
theorem lefschetz_eq_alternating_fixed_simplices [X.Finite] (N : ℕ) [X.HasDimensionLT (N + 1)] :
    ∑ n ∈ Finset.range (N + 1), (-1 : k) ^ n *
        LinearMap.trace k _ (homologyMap (chainComplexMap f (ModuleCat.of k k)) n).hom =
      ∑ n ∈ Finset.range (N + 1), (-1 : k) ^ n *
        (Nat.card {x : X.nonDegenerate n // f.app _ x.val = x.val} : k) := by
  let K := X.normalizedChainComplex (R k)
  have (n : ℕ) : FiniteDimensional k (K.X n) := Module.Finite.equiv (coords k n).symm.toLinearEquiv
  simp_rw [ordinary_trace_eq_normalized f k, ← trace_normalizedChains_eq_card_fixed f k]
  exact (ChainComplex.alternating_trace_eq_homology_trace (normalizedChainComplexMap f (R k)) N
    (fun i hi => X.isZero_normalizedChainComplex_X_of_hasDimensionLT (R k) i (N + 1) hi)).symm

/-- **Nonzero Lefschetz number forces a fixed vertex and a fixed point of the realization.**
Let $f:X\to X$ be a simplicial endomorphism of a finite simplicial set with no nondegenerate
simplices above degree $N$. If the alternating trace on simplicial homology over a field $k$
is nonzero, then $f$ fixes a vertex of $X$ and the induced continuous map $|f|$ fixes a point
of the geometric realization $|X|$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, Theorem 2C.3, pp. 179–181, for the fixed-point theorem on finite
simplicial complexes. The simplicial-set and fixed-vertex formulations are derived here. -/
theorem exists_fixed_of_lefschetz_ne_zero [X.Finite] (N : ℕ) [X.HasDimensionLT (N + 1)]
    (h : ∑ n ∈ Finset.range (N + 1), (-1 : k) ^ n *
      LinearMap.trace k _ (homologyMap (chainComplexMap f (ModuleCat.of k k)) n).hom ≠ 0) :
    (∃ v : X _⦋0⦌, f.app _ v = v) ∧ ∃ x : toTop.obj X, toTop.map f x = x := by
  classical
  have hv : ∃ v : X _⦋0⦌, f.app _ v = v := by
    by_contra! hn
    apply h
    rw [lefschetz_eq_alternating_fixed_simplices]
    apply Finset.sum_eq_zero
    intro i _
    have : IsEmpty {x : X.nonDegenerate i // f.app _ x.val = x.val} := ⟨fun ⟨x, hx⟩ => by
      let δ := SimplexCategory.const ⦋0⦌ ⦋i⦌ 0
      apply hn (X.map δ.op x.val)
      exact (ConcreteCategory.congr_hom (f.naturality δ.op) x.val).trans (congrArg (X.map δ.op) hx)⟩
    simp
  obtain ⟨v, hfix⟩ := hv
  let a : stdSimplex.obj ⦋0⦌ ⟶ X := yonedaEquiv.symm v
  have ha : a ≫ f = a := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv a = v from SSet.yonedaEquiv.apply_symm_apply v]
    exact hfix
  exact ⟨⟨v, hfix⟩, toTop.map a default,
    ConcreteCategory.congr_hom ((toTop.map_comp a f).symm.trans (congrArg toTop.map ha)) default⟩

end Field

end SSet

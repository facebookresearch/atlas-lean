/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.Orthogonal.Coordinates
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Homology of the orthogonal cell complex

The complex uses all integer degrees (negative terms vanish). Under the explicit change of
basis its integral cycles modulo boundaries are read by integer and parity coordinates.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace OrthogonalCells

variable (s : Shape)

abbrev term (n : ℤ) := ModuleCat.of ℤ (degree s n)
abbrev timesTwo := (2 : ℤ) • halfMap s

@[expose] def incidence (n : ℤ) : term s (n+1) ⟶ term s n := ModuleCat.ofHom <|
  ((timesTwo s).comp (degree s (n+1)).subtype).codRestrict _ fun x => by
    apply (degree s n).smul_mem 2; change half s x.val ∈ degree s n
    simpa using half_grade s (n+1) x.property

/-- **The integral cellular complex for the orthogonal word boundary.** Its term in degree
$n$ is freely indexed by the words of total dimension $n$, and its differential is twice
the signed half-boundary on adjacent degrees. In a complete pair, lowering the even index
would duplicate the odd index and contributes no boundary term.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3, printed pp. 299–300, for the integral
cellular complex of the special orthogonal groups. -/
abbrev chains : ChainComplex (ModuleCat ℤ) ℤ := ChainComplex.of (term s) (incidence s) fun n => by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext
  change (2 : ℤ) • halfMap s ((2 : ℤ) • halfMap s x.val) = 0
  rw [map_smul]; change (2 : ℤ) • ((2 : ℤ) • half s (half s _)) = _; rw [square]; simp

lemma incidence_read {i j : ℤ} (h : i = j + 1) (x : term s i) :
    ((chains s).d i j x).val = (2 : ℤ) • half s x.val := by
  subst i; rw [show (chains s).d (j+1) j = incidence s j from ChainComplex.of_d ..]; rfl

lemma convert_diff (v : V s) : (2 : ℤ) • half s (basisChange s v) =
    basisChange s ((2 : ℤ) • diagonal s v) := by rw [intertwines, map_smul]

abbrev Cycles (n : ℤ) := LinearMap.ker ((chains s).d n (n-1)).hom
abbrev cls (n : ℤ) : Cycles s n →ₗ[ℤ] (chains s).homology n :=
  (chains s).moduleCatKerHomologyClass (ChainComplex.next ℤ n)

@[expose] def cycleRead (n : ℤ) : Cycles s n →ₗ[ℤ] Answer s n :=
  (read s n).comp ((basisChange s).symm.toLinearMap.comp
    ((degree s n).subtype.comp (LinearMap.ker ((chains s).d n (n-1)).hom).subtype))

private lemma cycle_closed (n : ℤ) (x : Cycles s n) :
    (2 : ℤ) • diagonal s ((basisChange s).symm x.val.val) = (0 : V s) := by
  apply (basisChange s).injective
  rw [← convert_diff, LinearEquiv.apply_symm_apply, map_zero]
  rw [← incidence_read s (show n = n-1+1 by omega) x.val]
  exact congrArg Subtype.val x.property

private lemma read_surjective (n : ℤ) : Function.Surjective (cycleRead s n) := by
  intro z; let v := representative s n z
  let w : degree s n := ⟨basisChange s v, shear_grade s 1 n (representative_grade s n z)⟩
  have hw : (chains s).d n (n-1) w = 0 := by
    apply Subtype.ext; rw [incidence_read s (by omega)]
    change (2 : ℤ) • half s (basisChange s v) = 0
    rw [convert_diff, show (2 : ℤ) • diagonal s v = 0 from representative_closed .., map_zero]
  refine ⟨⟨w,hw⟩, ?_⟩; change read s n ((basisChange s).symm (basisChange s v)) = _
  rw [LinearEquiv.symm_apply_apply]; exact read_representative ..

private lemma same_kernel (n : ℤ) : LinearMap.ker (cls s n) = LinearMap.ker (cycleRead s n) := by
  ext x; change cls s n x = 0 ↔ read s n ((basisChange s).symm x.val.val) = 0
  let v := (basisChange s).symm x.val.val
  have hg : v ∈ degree s n := shear_grade s (-1) n x.val.property
  rw [← boundary_iff s n _ hg (cycle_closed s n x)]
  have hc : cls s n x = 0 ↔ ∃ y : term s (n+1), (chains s).d (n+1) n y = x.val := by
    rw [cls, moduleCatKerHomologyClass_eq_moduleCatHomologyClass]
    exact (chains s).moduleCatHomologyClass_eq_zero_iff (ChainComplex.next ℤ n) (Cycles s n).subtype
      (fun z => z.property) (ChainComplex.prev ℤ n) x
  rw [hc]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨(basisChange s).symm y.val, shear_grade s (-1) _ y.property, ?_⟩
    apply (basisChange s).injective; rw [← convert_diff, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, ← incidence_read s rfl y]; exact congrArg Subtype.val hy
  · rintro ⟨y,hy,he⟩
    refine ⟨⟨basisChange s y, shear_grade s 1 _ hy⟩, ?_⟩
    apply Subtype.ext; rw [incidence_read s rfl]
    change (2 : ℤ) • half s (basisChange s y) = x.val.val
    rw [convert_diff, he, LinearEquiv.apply_symm_apply]

/-- **Integral homology coordinates for orthogonal cell words.** In degree $n$, each word
of that weight with no unmatched pair contributes an integer and each lower end contributes
an integer modulo two. Upper ends contribute nothing. These finitely generated coordinate groups are
linearly isomorphic over the integers to the native homology of the signed cell complex.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3, printed pp. 299–300, for the direct sum of
infinite cyclic and order-two groups. The indexing and coordinate isomorphism are derived here. -/
def homologyEquiv (n : ℤ) : (chains s).homology n ≃ₗ[ℤ] Answer s n :=
  ((cls s n).quotKerEquivOfSurjective
    ((chains s).moduleCatKerHomologyClass_surjective _)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (same_kernel s n)).trans
      ((cycleRead s n).quotKerEquivOfSurjective (read_surjective s n)))

lemma homologyEquiv_cls (n : ℤ) (x : Cycles s n) :
    homologyEquiv s n (cls s n x) = cycleRead s n x := by
  simp only [homologyEquiv, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- **Reading an orthogonal homology class on an arbitrary cycle.** On a native cycle of
weight $n$, undo the integral shear, keep its free coordinates as integers, and reduce the
lower coordinates modulo two. The result is exactly the coordinate image of its homology
class, independently of which cycle representative was chosen.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3, printed pp. 299–300, for the additive
homology groups. The readout on representatives is derived here. -/
theorem homologyEquiv_cycle (n : ℤ) (x : (chains s).cycles n) :
    homologyEquiv s n ((chains s).homologyπ n x) = read s n
      ((basisChange s).symm ((chains s).iCycles n x).val) := by
  rw [← (chains s).moduleCatKerHomologyClass_moduleCatCyclesToKer (ChainComplex.next ℤ n) x]
  rw [show (chains s).moduleCatKerHomologyClass (ChainComplex.next ℤ n) = cls s n from rfl,
    homologyEquiv_cls]
  exact congrArg (fun z : term s n => read s n ((basisChange s).symm z.val))
    ((chains s).coe_moduleCatCyclesToKer n (n-1) x)

end OrthogonalCells

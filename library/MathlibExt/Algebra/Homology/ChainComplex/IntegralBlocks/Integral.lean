/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.IntegralBlocks.Diagonal
public import MathlibExt.LinearAlgebra.SmithNormalForm
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic

/-!
# The finite-rank integral chain decomposition
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace ChainComplex.AdjacentBlocks

-- The integral refinement records positive, successive-divisor diagonal entries. The actual
-- two bases, embedding of the matched indices, and its equation are Mathlib's Smith data.
structure PositiveLayer {V : Type*} [AddCommGroup V] [Module ℤ V] (N : Submodule ℤ V) where
  rows : ℕ
  columns : ℕ
  bases : Module.Basis.SmithNormalForm N (Fin rows) columns
  positive : ∀ j, 0 < bases.a j
  divides : ∀ (i : ℕ) (hi : i < columns) (hs : i + 1 < columns),
    bases.a ⟨i, hi⟩ ∣ bases.a ⟨i + 1, hs⟩

private lemma positiveLayer_exists {V : Type*} [AddCommGroup V] [vmod : Module ℤ V]
    [Module.Free ℤ V]
    [Module.Finite ℤ V] (N : Submodule ℤ V) : Nonempty (PositiveLayer N) := by
  have hv : vmod = AddCommGroup.toIntModule V := Subsingleton.elim ..
  subst vmod
  obtain ⟨m, o, h, v, w, a, hw, hn, hd⟩ := N.exists_smith_normal_form_dvd_chain
  let s (j : Fin m) : ℤˣ := normUnit (a j)
  let z : Module.Basis.SmithNormalForm N (Fin o) m := {
    bM := v, bN := w.unitsSMul s, f := Fin.castLEEmb h, a := fun j => |a j|
    snf := fun j => by
      rw [Module.Basis.unitsSMul_apply, Units.smul_def]
      change (s j : ℤ) • (w j).val = |a j| • v (Fin.castLE h j)
      rw [hw, smul_smul]
      rw [Int.abs_eq_normalize, normalize_apply, mul_comm (a j)] }
  exact ⟨⟨o, m, z, fun j => abs_pos.mpr (hn j), fun i hi hs =>
    (abs_dvd_abs ..).mpr (hd i hi hs)⟩⟩

variable (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) [∀ i, Module.Free ℤ (K.X i)]
variable [∀ i, Module.Finite ℤ (K.X i)]

def layer (n : ℕ) : PositiveLayer (edge K n).hom.range := by
  let _ := cycles_free K n
  let _ : Module.Finite ℤ (K.cycles n) := Module.Finite.of_injective (K.iCycles n).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact (positiveLayer_exists _).some

private instance edge_mono (n : ℕ) : Mono (edge K n) :=
  mono_of_mono_fac (boundaryCyclesMap_i K (n + 1) n)

@[expose] def elementary (j : Σ n, slot (edge K n) (layer K n).bases) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  piece (edge K j.1) (layer K j.1).bases j.1 j.2

def generatorLeg (j : Σ n, slot (edge K n) (layer K n).bases) : elementary K j ⟶ K :=
  pieceLeg (edge K j.1) (layer K j.1).bases j.1 j.2 ≫ leg K (termSplitting K) j.1

/-- **A degreewise finite free integral chain complex is a sum of elementary complexes.**
Let $C$ be a nonnegatively graded chain complex of finite-rank free abelian groups.
There is a chain isomorphism from a direct sum of two kinds of complexes to $C$:
single copies of $\mathbb Z$ in one degree, and pairs $\mathbb Z\to\mathbb Z$ in
adjacent degrees with differential multiplication by a positive integer. Unit coefficients
are retained. For each fixed $n$, the coefficients of the paired summands in degrees $n+1,n$
form a divisibility chain. The complex need not be bounded above.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 43(b), printed p. 159. The positive divisibility-chain choice is derived here
using the Smith normal form of boundaries inside cycles. -/
def elementaryDecomposition : (∐ elementary K) ≅ K := by
  let c := Cofan.mk K (leg K (termSplitting K))
  let h := Cofan.isColimitTrans c (isCoproduct K (termSplitting K))
    (fun n => pieceLeg (edge K n) (layer K n).bases n) (fun n => piecesColimit ..)
  exact (colimit.isColimit _).coconePointUniqueUpToIso h

lemma generatorLeg_read (j : Σ n, slot (edge K n) (layer K n).bases) :
    Sigma.ι (elementary K) j ≫ (elementaryDecomposition K).hom = generatorLeg K j := by
  unfold elementaryDecomposition generatorLeg
  apply IsColimit.comp_coconePointUniqueUpToIso_hom (j := Discrete.mk j)

-- Each summand is a subcomplex: its own projection is a chain retraction.
def generatorProjection (j : Σ n, slot (edge K n) (layer K n).bases) : K ⟶ elementary K j := by
  classical
  exact (elementaryDecomposition K).inv ≫ Sigma.π (elementary K) j

lemma generatorLeg_projection (j : Σ n, slot (edge K n) (layer K n).bases) :
    generatorLeg K j ≫ generatorProjection K j = 𝟙 _ := by
  classical
  rw [← generatorLeg_read, generatorProjection, Category.assoc, Iso.hom_inv_id_assoc,
    Sigma.ι_π_eq_id]

lemma generatorLeg_other {i j : Σ n, slot (edge K n) (layer K n).bases} (h : i ≠ j) :
    generatorLeg K i ≫ generatorProjection K j = 0 := by
  classical
  rw [← generatorLeg_read, generatorProjection, Category.assoc, Iso.hom_inv_id_assoc]
  exact Sigma.ι_π_of_ne _ h

end ChainComplex.AdjacentBlocks

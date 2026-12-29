/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerResidueBase
import MathlibExt.AlgebraicGeometry.BrauerFiniteFieldPair
import MathlibExt.AlgebraicGeometry.BrauerTransversalTransfer

/-!
# Brauer transfer at zero-points

For a finite-type scheme over a perfect field, each zero-point has a residue field that
embeds in the separable closure of the base field. Fix such an embedding and choose a
left coset section to define corestriction on Brauer classes. For every left section and
every continuous residue-field two-cocycle, there is a cocycle over the base field with
the prescribed transfer values representing the corestricted class.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

open _root_.AlgebraicGeometry
open BrauerCoefficients BrauerCorestriction BrauerZeroCycles IntegerSchemeChow

/-- For a perfect field $k$ and a scheme $X$ of finite type over $k$: residue-field data
(`ResidueFieldData`) at every dimension-zero point $x$ of $X$, that is, a $k$-embedding of
$\kappa(x)$ into the separable closure of $k$ with its identifications of separable closures and
Galois groups, and a corestriction $\mathrm{Br}(\kappa(x)) \to \mathrm{Br}(k)$ given on cocycle
classes by the transfer formula. -/
@[nolint defsWithUnderscore]
public def source_residue_field_data (k : Type) [Field k] [PerfectField k]
    (X : FieldScheme k) : ∀ x : ZeroPoint X, ResidueFieldData X x := by
  intro x
  let L := X.scheme.left.residueField x.val
  letI := (residueBaseMap X x).toAlgebra
  haveI : FiniteDimensional k L := residueBaseMap_finite X x
  haveI : PerfectField L := Algebra.IsAlgebraic.perfectField k
  let σ := residueEmbedding X x
  let P := source_finite_field_pair k L σ
  let Q := Field.absoluteGaloisGroup k ⧸ fixingSubgroup k L σ
  haveI : Finite Q := P.finite_cosets
  letI := Fintype.ofFinite Q
  let t : {t : Q → Field.absoluteGaloisGroup k // ∀ u, (QuotientGroup.mk (t u) : Q) = u} :=
    ⟨Quotient.out, Quotient.out_eq⟩
  let f := (cocycleClass k).comp (transferCocycles P t)
  have hker : (cocycleClass L).ker ≤ f.ker := by
    intro c hc
    have h : cocycleClass L c = cocycleClass L 0 := by
      rw [map_zero]
      exact hc
    exact (transfer_congr P t h).trans (map_zero f)
  let cor := (cocycleClass L).liftOfSurjective (cocycleClass_surjective L) ⟨f, hker⟩
  refine ⟨σ, P, cor, ?_⟩
  intro s hs c
  refine ⟨transferCocycles P ⟨s, hs⟩ c, transfer_value P ⟨s, hs⟩ c, ?_⟩
  have hc : cor (cocycleClass L c) = f c :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f, hker⟩ c
  exact hc.trans (transfer_independent P ⟨s, hs⟩ t c)

end WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

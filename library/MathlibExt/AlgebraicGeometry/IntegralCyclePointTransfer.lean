/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
public import MathlibExt.AlgebraicGeometry.FieldEtalePushExact
public import MathlibExt.AlgebraicGeometry.FieldCoefficientTrace

/-!
# Finite flat transfers on dimension-zero points

The dimension condition makes the point closed. Its residue field is finite
over the base by the finite type criterion over a Jacobson scheme. Use the
field trace and the exactness of the finite direct image.
-/

@[expose] public noncomputable section
namespace MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.IntegerSchemeChow
open MathlibExt.AlgebraicGeometry.SmallEtaleCohomologySystem
open MathlibExt.AlgebraicGeometry.GeometricUnramifiedEvaluation
open MathlibExt.AlgebraicGeometry.LogPairs
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace

/-- **Finite flat transfers at the points of dimension zero.** Let $k$ be a field, $l$ a prime
invertible in $k$, `S` étale cohomology data with mod-$l$ Tate coefficients, $X$ a Noetherian
scheme of finite type over $k$, and `P` stalk comparison data for `S`, assuming for all schemes
and morphisms that sheafification exists on small étale sites, that étale base change is
continuous, and that derived global sections and derived direct images exist. Then there are
point transfers for $X$, whose stalk comparison data is `P` at every point: for every point $x$ of
dimension zero, a finite flat transfer along
$\operatorname{Spec} \kappa(x) \to \operatorname{Spec} k$, given by a coefficient trace normalized
by weighted sums over geometric fibres. -/
def nativePointTransferComparison
    [AllSheafificationSources] [AllContinuousSources]
    [AllDerivedSectionsSources] [AllDerivedPushSources]
    {k : Type} [Field k] (l : ℕ) [Fact l.Prime] (invertible : IsUnit (l : k))
    (S : Data l) (X : FieldScheme k) (P : StalkSources S) :
    {T : PointTransfers S X // ∀ p, (T.transfer p).stalks = P} := by
  let g (p : BrauerZeroCycles.ZeroPoint X) :
      {T : SmallEtaleCorestriction.FiniteTransfer S (pointStructure X p) // T.stalks = P} := by
    have hc : IsClosed ({p.val} : Set X.scheme.left) := by
      obtain ⟨n, hn, h⟩ := p.property
      have hn0 : n = 0 := by omega
      rw [hn0, Nat.cast_zero, Order.height_eq_zero] at h
      apply isClosed_of_closure_subset
      intro y hy
      have he : y ≤ p.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
      exact ((Scheme.le_iff_specializes.mp (h he)).antisymm (Scheme.le_iff_specializes.mp he)).eq
    have := isClosed_singleton_iff_isClosedImmersion.mp hc
    have := X.finiteType
    have hf : IsFinite (pointStructure X p) := by
      apply isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr
      unfold pointStructure
      infer_instance
    let L : Type := X.scheme.left.residueField p.val
    let r := Spec.preimage (pointStructure X p)
    let : Algebra k L := r.hom.toAlgebra
    have he : Spec.algebraMap k L = pointStructure X p := Spec.map_preimage _
    rw [← he] at hf ⊢
    have : Module.Finite k L := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hf)
    have : Flat (Spec.algebraMap k L) :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have := fieldPushUnitIso k L
    have hu : IsUnit (l : Γ(Spec (.of k), ⊤)) := by
      simpa using invertible.map (Scheme.ΓSpecIso (.of k)).inv.hom
    exact ⟨⟨P, hu, fieldCoefficientTrace S P L invertible, fun _ => inferInstance⟩, rfl⟩
  exact ⟨⟨fun p => (g p).val⟩, fun p => (g p).property⟩

end MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

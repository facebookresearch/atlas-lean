/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.BundlePencil
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.BundleSectionPairs

@[expose] public noncomputable section

/-!
# Scalar pencil morphisms on the curve
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.PointCharts

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.LinearAlgebra.SectionPencil.Internal

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
  {f : X ⟶ Spec (.of k)} [IsProperCurve f] [SmoothOfRelativeDimension 1 f] {T : PointCharts X}
  [Algebra k X.functionField] {hf : algebraMap k X.functionField = kK f}
  {r n q : ℕ} {a : X.functionField} {d : ℤ}

-- Multiplication by a section of the auxiliary line.
def mulSection (M : Matrix (Fin r) (Fin r) X.functionField) (j : ℤ) (ha : a ∈ T.space f hf q) :
    T.twist M j ⟶ T.twist M (j + q) :=
  mulHom (S := a • 1) (M := (T.τ ^ q * a) • 1) le_rfl le_rfl
    (isRegularOn_smul_entries ha.1 (isRegularOn_one_matrix _))
    (isRegularOn_smul_entries ha.2 (isRegularOn_one_matrix _)) (by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, smul_smul,
        zpow_add₀ T.ne, zpow_natCast]
      congr 1
      ring)

omit [IsAlgClosed k] [IsProperCurve f] [SmoothOfRelativeDimension 1 f] in
-- The multiplier in rational coordinates.
theorem tuple_mulSection (M : Matrix (Fin r) (Fin r) X.functionField) (j : ℤ)
    (ha : a ∈ T.space f hf q) {O : X.Opens} (ho : Nonempty O) (x : Γ(T.twist M j, O)) :
    gluedTuple ho ((mulSection M j ha).app O x) = a • gluedTuple ho x := by
  unfold gluedTuple mulSection
  erw [mulHom_app, ratTuple_mulFun, Matrix.smul_mulVec, Matrix.one_mulVec]

namespace Presentation

variable (P : T.Presentation f hf r d)

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 f] in
-- The constant one is a section of the auxiliary line.
theorem one_mem : (1 : X.functionField) ∈ T.space f hf P.q := by
  rw [space, Charts.mem_scalars, mul_one]
  exact ⟨(T.rings f hf).B.one_mem, P.scalar.integral⟩

-- The five coefficient maps in any common twist.
def five (j : ℤ) : Five (T.twist P.M j) (T.twist P.M (j + P.q)) :=
  ⟨mulSection P.M j P.one_mem, mulSection P.M j P.scalar.sec.1,
    mulSection P.M j P.scalar.sec.2.1, mulSection P.M j P.scalar.sec.2.2.1,
    mulSection P.M j P.scalar.sec.2.2.2⟩

end Presentation

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.PointCharts

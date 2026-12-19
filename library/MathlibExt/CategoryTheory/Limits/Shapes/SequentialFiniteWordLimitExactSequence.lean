/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordConnectingObstruction

/-!
# Actual finite-word limit sequences and their coefficient obstruction

For actual short exact coefficient rows \(M_\bullet,N_\bullet\), suppose the
three original homogeneous left towers have zero chosen limits. The published
finite-word kernel charts identify each actual triangular tower limit with the
kernel of its original relation. Their existing coefficient naturality makes
the entire three-limit sequence isomorphic to the native kernel row.

This earns exactness at the middle limit and a monic first limit map. The last
limit map is epic precisely when the actual connecting obstruction vanishes.
The obstruction still lands in the original relation quotient; no assertion
about a native right-derived connecting map is made.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

variable {R : Type uR} [Ring R] {d : ℕ}
  (D : CoefficientSequence.{uR, vM} R d) (hd : 0 < d)

/-- **The first actual limit coefficient map.** For \(D\) and \(d>0\), use
the original finite-word tower map determined by \((M.f,N.f)\):
\[
\ell_{12}:\lim B_1\to\lim B_2.
\]
It is the native chosen-limit map and needs no zero-limit hypothesis to exist.

Source: derived here. -/
abbrev limitMap₁₂ := limMap (finiteTowerMap D.t.τ₁ D.t.τ₂ d hd
  (fun i => (D.w i).τ₁) (fun i => (D.w i).τ₂)
  D.M.f D.N.f D.t.comm₁₂ (fun i => (D.w i).comm₁₂))

/-- **The last actual limit coefficient map.** For \(D\), use the original
tower map from \((M.g,N.g)\):
\[
\ell_{23}:\lim B_2\to\lim B_3.
\]
No surjectivity is assumed.

Source: derived here. -/
abbrev limitMap₂₃ := limMap (finiteTowerMap D.t.τ₂ D.t.τ₃ d hd
  (fun i => (D.w i).τ₂) (fun i => (D.w i).τ₃)
  D.M.g D.N.g D.t.comm₂₃ (fun i => (D.w i).comm₂₃))

/-- **The first finite-word chart is natural for actual coefficient maps.**
For \(D\), assume the first two homogeneous left limits are zero. The
constructed charts satisfy
\[
\ell_{12}J_2=J_1k_{12}.
\]

Source: derived here. -/
theorem limitMap₁₂_chart
    (h₁ : IsZero (limit (PeriodTwo.leftTower D.M.X₁ D.t.τ₁)))
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂))) :
    D.limitMap₁₂ hd ≫
      (finiteLimitNativeKernelIso D.M.X₂ D.N.X₂ D.t.τ₂ d hd
        (fun i => (D.w i).τ₂) h₂).hom =
    (finiteLimitNativeKernelIso D.M.X₁ D.N.X₁ D.t.τ₁ d hd
      (fun i => (D.w i).τ₁) h₁).hom ≫ D.kernelMap₁₂ hd :=
  finiteLimitKernelIso_naturality _ _ _ _ _ _ _ _ _ _ h₁ h₂

/-- **The last finite-word chart is natural for actual coefficient maps.**
For \(D\), assume the last two homogeneous left limits are zero. Then
\[
\ell_{23}J_3=J_2k_{23}.
\]

Source: derived here. -/
theorem limitMap₂₃_chart
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    D.limitMap₂₃ hd ≫
      (finiteLimitNativeKernelIso D.M.X₃ D.N.X₃ D.t.τ₃ d hd
        (fun i => (D.w i).τ₃) h₃).hom =
    (finiteLimitNativeKernelIso D.M.X₂ D.N.X₂ D.t.τ₂ d hd
      (fun i => (D.w i).τ₂) h₂).hom ≫ D.kernelMap₂₃ hd :=
  finiteLimitKernelIso_naturality _ _ _ _ _ _ _ _ _ _ h₂ h₃

/-- **The actual limit coefficient maps form a complex.** For \(D\), assume
all three homogeneous left limits are zero. The original chosen-limit maps
satisfy
\[
\ell_{12}\ell_{23}=0.
\]
This follows through the constructed finite-word charts.

Source: derived here. -/
theorem limitMap_comp_zero
    (h₁ : IsZero (limit (PeriodTwo.leftTower D.M.X₁ D.t.τ₁)))
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    D.limitMap₁₂ hd ≫ D.limitMap₂₃ hd = 0 := by
  apply (cancel_mono (finiteLimitNativeKernelIso D.M.X₃ D.N.X₃ D.t.τ₃ d hd
    (fun i => (D.w i).τ₃) h₃).hom).1
  rw [Category.assoc, D.limitMap₂₃_chart hd h₂ h₃, ← Category.assoc,
    D.limitMap₁₂_chart hd h₁ h₂, Category.assoc, D.kernelMap_comp_zero hd,
    comp_zero, zero_comp]

/-- **The actual three-limit coefficient sequence.** For \(D\), with the
three original homogeneous left limits zero, use the native short complex
\[
L_\bullet=(\lim B_1\xrightarrow{\ell_{12}}\lim B_2
\xrightarrow{\ell_{23}}\lim B_3).
\]

Source: derived here. -/
def limitRow
    (h₁ : IsZero (limit (PeriodTwo.leftTower D.M.X₁ D.t.τ₁)))
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :=
  ShortComplex.mk (D.limitMap₁₂ hd) (D.limitMap₂₃ hd)
    (D.limitMap_comp_zero hd h₁ h₂ h₃)

/-- **The actual limit row is the original kernel row.** For \(D\), assume
all three homogeneous left limits zero. The constructed charts give
\[
J:L_\bullet\cong K_\bullet.
\]
Every forward map is the native map of the original triangular towers.

Source: derived here. -/
def limitRowIso
    (h₁ : IsZero (limit (PeriodTwo.leftTower D.M.X₁ D.t.τ₁)))
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    D.limitRow hd h₁ h₂ h₃ ≅ D.kernelRow hd :=
  ShortComplex.isoMk
    (finiteLimitNativeKernelIso D.M.X₁ D.N.X₁ D.t.τ₁ d hd (fun i => (D.w i).τ₁) h₁)
    (finiteLimitNativeKernelIso D.M.X₂ D.N.X₂ D.t.τ₂ d hd (fun i => (D.w i).τ₂) h₂)
    (finiteLimitNativeKernelIso D.M.X₃ D.N.X₃ D.t.τ₃ d hd (fun i => (D.w i).τ₃) h₃)
    (D.limitMap₁₂_chart hd h₁ h₂).symm (D.limitMap₂₃_chart hd h₂ h₃).symm

/-- **Exactness of the actual finite-word limit row.** For \(D\), with all
three homogeneous left limits zero,
\[
\operatorname{im}\ell_{12}=\ker\ell_{23}.
\]
This is a statement about the original chosen limits, not just their models.

Source: derived here. -/
theorem limitRow_exact
    (h₁ : IsZero (limit (PeriodTwo.leftTower D.M.X₁ D.t.τ₁)))
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    (D.limitRow hd h₁ h₂ h₃).Exact :=
  ShortComplex.exact_of_iso (D.limitRowIso hd h₁ h₂ h₃).symm (D.kernelRow_exact hd)

/-- **The actual last-limit obstruction.** For \(D\), assume only that the
last homogeneous left limit is zero. Its actual finite-word chart gives
\[
\partial_L=J_3\partial:\lim B_3\to\operatorname{coker}\rho_1.
\]
No zero-limit hypothesis at the first or middle coefficient module is needed
for this map to exist.

Source: derived here. -/
def limitBoundary
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :=
  (finiteLimitNativeKernelIso D.M.X₃ D.N.X₃ D.t.τ₃ d hd
    (fun i => (D.w i).τ₃) h₃).hom ≫ D.boundary hd

/-- **The last-limit obstruction kills the actual middle-limit image.**
For \(D\), assume the last two homogeneous left limits zero. Then
\[
\ell_{23}\partial_L=0.
\]

Source: derived here. -/
theorem limitMap_limitBoundary
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    D.limitMap₂₃ hd ≫ D.limitBoundary hd h₃ = 0 := by
  rw [limitBoundary, ← Category.assoc, D.limitMap₂₃_chart hd h₂ h₃,
    Category.assoc, D.kernelMap_boundary hd, comp_zero]

/-- **The actual last-limit obstruction row.** For \(D\), with the last
two homogeneous left limits zero, retain
\[
\lim B_2\xrightarrow{\ell_{23}}\lim B_3\xrightarrow{\partial_L}
\operatorname{coker}\rho_1.
\]

Source: derived here. -/
def limitBoundaryRow
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :=
  ShortComplex.mk (D.limitMap₂₃ hd) (D.limitBoundary hd h₃)
    (D.limitMap_limitBoundary hd h₂ h₃)

/-- **Exactness at the actual last limit.** For \(D\), with only the last
two homogeneous left limits zero,
\[
\operatorname{im}\ell_{23}=\ker\partial_L.
\]

Source: derived here. -/
theorem limitBoundaryRow_exact
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    (D.limitBoundaryRow hd h₂ h₃).Exact := by
  let e : D.limitBoundaryRow hd h₂ h₃ ≅ D.boundaryLeftRow hd :=
    ShortComplex.isoMk
      (finiteLimitNativeKernelIso D.M.X₂ D.N.X₂ D.t.τ₂ d hd (fun i => (D.w i).τ₂) h₂)
      (finiteLimitNativeKernelIso D.M.X₃ D.N.X₃ D.t.τ₃ d hd (fun i => (D.w i).τ₃) h₃)
      (Iso.refl _) (D.limitMap₂₃_chart hd h₂ h₃).symm (by simp [limitBoundary])
  exact ShortComplex.exact_of_iso e.symm (D.boundaryLeftRow_exact hd)

/-- **A projective test module lifts exactly when its actual obstruction dies.**
Let \(U\) be projective in the chosen \(R\)-module category. For \(D\), assume
the last two homogeneous left limits zero and let \(x:U\to\lim B_3\) satisfy
\(x\partial_L=0\). Native exactness supplies an actual lift
\[
\widetilde x:U\to\lim B_2,\qquad \widetilde x\ell_{23}=x.
\]
Projectivity is retained because this is a morphism-lifting assertion.

Source: derived here. -/
def projectiveLimitLift
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃)))
    {U : ModuleCat.{vM} R} [Projective U]
    (x : U ⟶ limit (finiteTower D.M.X₃ D.N.X₃ D.t.τ₃ d hd (fun i => (D.w i).τ₃)))
    (hx : x ≫ D.limitBoundary hd h₃ = 0) :=
  (D.limitBoundaryRow_exact hd h₂ h₃).liftFromProjective x hx

/-- **The projective lift is a lift of the original limit map.** Under the
actual hypotheses of \(\widetilde x\),
\[
\widetilde x\ell_{23}=x.
\]

Source: derived here. -/
theorem projectiveLimitLift_comp
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃)))
    {U : ModuleCat.{vM} R} [Projective U]
    (x : U ⟶ limit (finiteTower D.M.X₃ D.N.X₃ D.t.τ₃ d hd (fun i => (D.w i).τ₃)))
    (hx : x ≫ D.limitBoundary hd h₃ = 0) :
    D.projectiveLimitLift hd h₂ h₃ x hx ≫ D.limitMap₂₃ hd = x :=
  (D.limitBoundaryRow_exact hd h₂ h₃).liftFromProjective_comp x hx

/-- **Short exactness of the actual limit coefficient sequence.** For \(D\),
assume all three homogeneous left limits zero. Then
\[
0\to\lim B_1\to\lim B_2\to\lim B_3\to0
\quad\Longleftrightarrow\quad\partial=0.
\]
The criterion uses the actual native connecting obstruction and the constructed
finite-word charts, with no expected-isomorphism hypothesis.

Source: derived here. -/
theorem limitRow_shortExact_iff
    (h₁ : IsZero (limit (PeriodTwo.leftTower D.M.X₁ D.t.τ₁)))
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    (D.limitRow hd h₁ h₂ h₃).ShortExact ↔ D.boundary hd = 0 :=
  (ShortComplex.shortExact_iff_of_iso (D.limitRowIso hd h₁ h₂ h₃)).trans
    (D.kernelRow_shortExact_iff_boundary_zero hd)

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductActionCentralDefect
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Actual scalar restriction retains independent ring and monoid coefficient worlds

Native restriction along any ring homomorphism carries the same original
module values and product actions. Its actual finite kernel/cokernel
preservation is structural; no flatness or expected-isomorphism premise is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uT uM uN vC

namespace MathlibExt.ProductActionScalar

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "P" => M × N
local notation "CR" => ModuleCat.{vC} R
local notation "CS" => ModuleCat.{vC} S
local notation "CT" => ModuleCat.{vC} T

/-- **Native product-action scalar restriction keeps the actual independent scalar worlds.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For arbitrary rings \(R,S\), \(\phi:R\to S\), and monoids \(M,N\), native mapAction
of restriction gives \(H_\phi:\operatorname{Action}(\mathrm{Mod}_S,M\times N)\to
\operatorname{Action}(\mathrm{Mod}_R,M\times N)\). The module universe is unchanged and
independent of both ring and both monoid universes.

Source: derived here.
-/
def scalarActionRestriction (φ : R →+* S) : Action CS P ⥤ Action CR P :=
  (ModuleCat.restrictScalars φ).mapAction P

/-- **The actual scalar restriction is additive on original action coefficients.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For \(\phi\) above, the native module restriction and native action hom groups
give \(H_\phi(f+g)=H_\phi(f)+H_\phi(g)\), with no noncommutative scalar-linearity claim.

Source: derived here.
-/
instance scalarActionRestriction_additive (φ : R →+* S) :
    (scalarActionRestriction φ : Action CS P ⥤ Action CR P).Additive := by
  dsimp [scalarActionRestriction]
  infer_instance

/-- **The original coefficient value is unchanged by scalar restriction.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For an actual \(S\)-linear product-action coefficient \(f:X\to Y\), the restricted
map has exactly the same original function value \(H_\phi(f).\mathrm{hom}(q)=f.\mathrm{hom}(q)\).

Source: derived here.
-/
theorem scalarActionRestriction_coefficient_value (φ : R →+* S)
    {X Y : Action CS P} (f : X ⟶ Y) (q : X.V) :
    ((scalarActionRestriction φ).map f).hom q = f.hom q := rfl

/-- **The restricted scalar action is the actual ring-homomorphism action.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For \(r\in R\), an original \(q\in X.V\) has restricted scalar value
\(r\cdot q=\phi(r)\cdot q\), with the original module carrier retained.

Source: derived here.
-/
theorem scalarActionRestriction_smul (φ : R →+* S) (X : Action CS P)
    (r : R) (q : ((scalarActionRestriction φ).obj X).V) :
    r • q = (φ r) • (show X.V from q) := rfl

/-- **Both original monoid actions retain the same values under scalar restriction.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For \(p\in M\times N\) and original \(q\in X.V\), the restricted action
has value \(\rho_{H_\phi X}(p)(q)=\rho_X(p)(q)\), independently of the two scalar universes.

Source: derived here.
-/
theorem scalarActionRestriction_action_value (φ : R →+* S) (X : Action CS P)
    (p : P) (q : X.V) : (((scalarActionRestriction φ).obj X).ρ p).asHom q =
      (X.ρ p).asHom q := rfl

/-- **Actual scalar restriction maps the original defect to the restricted defect.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For central \(z\in M\) and \(X\), the original action morphism satisfies
\(H_\phi(d_X)=d_{H_\phi X}\), preserving both action structures and every carrier value.

Source: derived here.
-/
theorem scalarActionRestriction_defect (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    (scalarActionRestriction φ).map (firstLoopActionDefect z hz X) =
      firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X) := by
  apply Action.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  rfl

/-- **The actual scalar restriction preserves each native action kernel.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For any product-action morphism \(f:X\to Y\), native scalar restriction and
pointwise native action limits preserve its kernel diagram. This is an earned
property of \(H_\phi\), not a user-supplied expected kernel-preservation hypothesis.

Source: derived here.
-/
theorem scalarActionRestriction_preservesKernel (φ : R →+* S)
    {X Y : Action CS P} (f : X ⟶ Y) :
    PreservesLimit (parallelPair f 0) (scalarActionRestriction φ) := by
  dsimp [scalarActionRestriction]
  infer_instance

/-- **The actual scalar restriction preserves each native action cokernel.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For the same \(\phi,f\), native scalar and pointwise action colimits preserve
the actual cokernel diagram, without any flatness assumption on the ring homomorphism.

Source: derived here.
-/
theorem scalarActionRestriction_preservesCokernel (φ : R →+* S)
    {X Y : Action CS P} (f : X ⟶ Y) :
    PreservesColimit (parallelPair f 0) (scalarActionRestriction φ) := by
  dsimp [scalarActionRestriction]
  infer_instance

/-- **Composed scalar restrictions retain their actual native coefficient functor law.**
Let \(R,S\) be arbitrary rings, \(M,N\) monoids, and the original module carrier universe
independent of both ring and monoid universes. The actual scalar map is \(\phi:R\to S\), and
\(z\in M\) is central where its defect action is used.

For \(\phi:R\to S\) and \(\psi:S\to T\), native restriction composition gives
\(H_{\psi\phi}\simeq H_\phi\mathbin{\circ}H_\psi\), with identical original carrier values
and the full product action retained.

Source: derived here.
-/
def scalarActionRestrictionComp (φ : R →+* S) (ψ : S →+* T) :
    scalarActionRestriction (M := M) (N := N) (ψ.comp φ) ≅
      scalarActionRestriction ψ ⋙ scalarActionRestriction φ :=
  Functor.mapActionCongr P (ModuleCat.restrictScalarsComp φ ψ) ≪≫
    Functor.mapActionComp P (ModuleCat.restrictScalars ψ) (ModuleCat.restrictScalars φ)

end MathlibExt.ProductActionScalar

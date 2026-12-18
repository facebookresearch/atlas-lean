/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ActionSelectedLoopDefectFamilies
public import MathlibExt.Algebra.Homology.OperatorNativeExactDiagramIntertwiners

/-!
# A central selected loop retains its actual whole monoid-action diagram

The native Action/SingleObj equivalence supplies the original monoid
diagram. Centrality of the selected loop earns its diagram endomorphism
and defect, with all actual action coefficient maps retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM vC

namespace MathlibExt.ActionCentralLoop

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {M : Type uM} [Monoid M]

local notation "C" => ModuleCat.{vC} R
local notation "A" => (Action.functorCategoryEquivalence C M).functor

/-- **A genuinely central loop gives the original action-diagram endomorphism.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

Let \(R\) be a ring, \(M\) a monoid, and \(z\in M\) satisfy \(zm=mz\) for every \(m\).
For a native action \(X\), its canonical SingleObj diagram has the actual constant
operator \(\rho_X(z).\mathrm{asHom}\); centrality earns its naturality over all action arrows.

Source: derived here.
-/
def centralLoopDiagramOperator (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C M) : A.obj X ⟶ A.obj X where
  app _ := (X.ρ z).asHom
  naturality i j m := by
    change (X.ρ m).asHom ≫ (X.ρ z).asHom = (X.ρ z).asHom ≫ (X.ρ m).asHom
    have h : X.ρ z * X.ρ m = X.ρ m * X.ρ z := by
      rw [← map_mul, ← map_mul, hz m]
    exact congrArg (fun e : End X.V => e.asHom) h

/-- **The original central-loop diagram defect retains its actual operator difference.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(R,M,z,h_z,X\) above, the native diagram endomorphism is
\(B_z(X)=\rho_X(z).\mathrm{asHom}-\mathrm{id}\), with the same original action diagram.

Source: derived here.
-/
def centralLoopDiagramDefect (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C M) : A.obj X ⟶ A.obj X :=
  centralLoopDiagramOperator z hz X - 𝟙 (A.obj X)

/-- **The whole monoid diagram defect has the original parameter-family component.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For an actual action \(X\) and \(i\in\operatorname{SingleObj}M\), the diagram
component of \(B_z(X)\) is exactly the original module defect \(D_z(X)\).

Source: derived here.
-/
theorem centralLoopDiagramDefect_app (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C M) (i : SingleObj M) :
    (centralLoopDiagramDefect z hz X).app i = (selectedLoopDefectFamily z).app X := rfl

/-- **Every actual action coefficient intertwines the full central-loop diagram defects.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For a native coefficient \(f:X\to Y\), its actual SingleObj natural map satisfies
\(B_z(X)A(f)=A(f)B_z(Y)\). This follows from the original module coefficient square.

Source: derived here.
-/
theorem centralLoopDiagramDefect_coefficient_square (z : M)
    (hz : ∀ m : M, z * m = m * z) {X Y : Action C M} (f : X ⟶ Y) :
    centralLoopDiagramDefect z hz X ≫ A.map f =
      A.map f ≫ centralLoopDiagramDefect z hz Y := by
  apply NatTrans.ext'
  funext i
  exact selectedLoopDefect_coefficient_square z f

end MathlibExt.ActionCentralLoop

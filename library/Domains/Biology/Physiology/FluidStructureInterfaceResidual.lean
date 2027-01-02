/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Defs

/-!
# Interface residual for implicit fluid–structure coupling

`interfaceResidual F S x` is the proposed interface displacement `x` minus the displacement
`S (F x)` that the structure solve returns from the fluid load `F x`, and
`SolvesInterfaceEquation F S x` is the implicit interface equation `x = S (F x)`.
-/

@[expose] public section

namespace Domains.Biology.Physiology.FluidStructureInteraction

/-- **Interface residual for implicit fluid–structure coupling.** Fix one time step and the state
at its start. Let $D$ be the space of interface displacements and $L$ that of interface loads.
The fluid operator $\mathcal F : D \to L$ takes a proposed interface displacement $x$ to the
force $\mathcal F(x)$ exerted on the structure, and the structure operator
$\mathcal S : L \to D$ takes that load to the interface displacement $\mathcal S(\mathcal F(x))$
returned by the structure solve. The interface residual is the proposed displacement minus the
returned displacement:

$$R(x) = x - \mathcal S(\mathcal F(x)).$$

The page takes $D$ to be a real vector space; only subtraction is used, so the definition asks
only for an additive group, which is introduced here; the page's setting is the intended one.

Source: as defined on the repository page `graph/roadmap/Biology/physiology/circulation/`
`mathematical-hemodynamics/fluid-structure-interaction/partitioned-coupling-schemes/`
`interface-residual.md`, which credits [J.-F. Gerbeau and M. Vidrascu, *A quasi-Newton algorithm
based on a reduced model for fluid-structure interaction problems in blood flows* (§4.1, p. 637,
(19)–(21), and §4.3, p. 638, definition of $R$)][gerbeau2003quasinewton] (not read; unverified).
-/
def interfaceResidual {D L : Type*} [AddCommGroup D] (F : D → L) (S : L → D) (x : D) : D :=
  x - S (F x)

/-- **Implicit interface equation.** Fix one time step and the state at its start. Let $D$ be the
space of interface displacements and $L$ that of interface loads, with fluid operator
$\mathcal F : D \to L$ and structure operator $\mathcal S : L \to D$. A proposed interface
displacement $x$ satisfies the implicit interface equation at the end of the step when

$$x = \mathcal S(\mathcal F(x)).$$

The page takes $D$ to be a real vector space; the equation uses no operation on $D$, so the
definition allows any type, which is introduced here; the page's setting is the intended one.

Source: as defined on the repository page `graph/roadmap/Biology/physiology/circulation/`
`mathematical-hemodynamics/fluid-structure-interaction/partitioned-coupling-schemes/`
`interface-residual.md`, which credits [J.-F. Gerbeau and M. Vidrascu, *A quasi-Newton algorithm
based on a reduced model for fluid-structure interaction problems in blood flows* (§4.1, p. 637,
(19)–(21), and §4.3, p. 638)][gerbeau2003quasinewton] (not read; unverified). -/
def SolvesInterfaceEquation {D L : Type*} (F : D → L) (S : L → D) (x : D) : Prop :=
  x = S (F x)

end Domains.Biology.Physiology.FluidStructureInteraction

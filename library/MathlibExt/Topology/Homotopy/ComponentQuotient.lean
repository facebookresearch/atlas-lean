/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.ComponentRestriction
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homotopy.Path

/-!
# Homotopy equivalence on the two component quotients

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Chapter 0, Exercise 12, printed p. 19.
-/

public noncomputable section

open Set Function Topology

namespace ContinuousMap.HomotopyEquiv

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A homotopy equivalence induces a homeomorphism of path-component quotients.**
The bijection on path components induced by a homotopy equivalence is a homeomorphism
for the quotient topologies. Its inverse sends each point class to the class of its
image under the given homotopy inverse.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 12, p. 19, poses the bijection on path
components. The homeomorphism for the quotient topologies is derived here. -/
def pathComponentQuotient (e : X ≃ₕ Y) : ZerothHomotopy X ≃ₜ ZerothHomotopy Y where
  toFun := TopCat.zerothHomotopyMap (TopCat.ofHom e.toFun)
  invFun := TopCat.zerothHomotopyMap (TopCat.ofHom e.invFun)
  left_inv q := by
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
    exact ZerothHomotopy.sound (e.left_inv.some.evalAt x)
  right_inv q := by
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective q
    exact ZerothHomotopy.sound (e.right_inv.some.evalAt y)
  continuous_toFun := ZerothHomotopy.isQuotientMap_mk.continuous_iff.mpr
    (ZerothHomotopy.isQuotientMap_mk.continuous.comp e.continuous)
  continuous_invFun := ZerothHomotopy.isQuotientMap_mk.continuous_iff.mpr
    (ZerothHomotopy.isQuotientMap_mk.continuous.comp e.symm.continuous)

@[simp] lemma pathComponentQuotient_mk (e : X ≃ₕ Y) (x : X) :
    e.pathComponentQuotient (.mk x) = .mk (e x) := by rfl

/-- **A homotopy equivalence induces a homeomorphism of connected-component quotients.**
The map of connected-component quotients induced by a homotopy equivalence is a
homeomorphism. Neither space needs to be locally connected or locally path-connected.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 12, p. 19, poses the connected-component
bijection. The assertion for the quotient topologies is derived here. -/
def connectedComponentQuotient (e : X ≃ₕ Y) : ConnectedComponents X ≃ₜ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv q := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    exact congrArg ZerothHomotopy.toConnectedComponents (ZerothHomotopy.sound
      (e.left_inv.some.evalAt x))
  right_inv q := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
    exact congrArg ZerothHomotopy.toConnectedComponents (ZerothHomotopy.sound
      (e.right_inv.some.evalAt y))
  continuous_toFun := e.continuous.connectedComponentsMap_continuous
  continuous_invFun := e.symm.continuous.connectedComponentsMap_continuous

@[simp] lemma connectedComponentQuotient_mk (e : X ≃ₕ Y) (x : X) :
    e.connectedComponentQuotient (.mk x) = .mk (e x) := by rfl

/-- **Passing from path components to connected components respects homotopy equivalences.**
Sending a path component to its containing connected component before applying the induced
homeomorphism gives the same connected component as applying the path-component
homeomorphism first and then passing to the containing component.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 12, p. 19, poses the two component bijections.
Their compatibility with the comparison map is recorded here. -/
lemma componentQuotient_square (e : X ≃ₕ Y) (q : ZerothHomotopy X) :
    (e.pathComponentQuotient q).toConnectedComponents =
      e.connectedComponentQuotient q.toConnectedComponents := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q; rfl

/-- **The path components inside one connected component are a homotopy invariant.**
A homotopy equivalence gives a homeomorphism between the spaces of path components
lying over corresponding connected components. Each of these spaces has the subspace
topology of the full path-component quotient.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 12, p. 19, poses the component bijections
and the invariance of coincidence. The fiberwise homeomorphisms are derived here. -/
def pathComponentsOver (e : X ≃ₕ Y) (c : ConnectedComponents X) :
    {q : ZerothHomotopy X // q.toConnectedComponents = c} ≃ₜ
      {q : ZerothHomotopy Y // q.toConnectedComponents = e.connectedComponentQuotient c} :=
  e.pathComponentQuotient.subtype fun q => by
    rw [e.componentQuotient_square, e.connectedComponentQuotient.injective.eq_iff]

lemma pathComponentsOver_apply (e : X ≃ₕ Y) (c : ConnectedComponents X) (q) :
    (e.pathComponentsOver c q).val = e.pathComponentQuotient q.val := by rfl

end ContinuousMap.HomotopyEquiv

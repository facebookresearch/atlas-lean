/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.FourierMukai

/-!
# Unresolved existence of Fourier–Mukai derived functors

Completed ordinary constructions and conditional Kan-extension implementations
are in `MathlibExt.AlgebraicGeometry.FourierMukai`. This file asks for the
missing existence instances.
No completed construction is marked wanted.

The derived operators have fixed cochain tensor, pullback and pushforward
sources, with genuine Kan universal properties. The classes in the proved
core carry only these actual derived-existence assumptions.

The flat special case of Stacks 0FYS, composition of Fourier–Mukai functors on
quasi-coherent inputs, is proved under these assumptions in
`MathlibExt.AlgebraicGeometry.FourierMukai.Composition`, with derived base
change (08IB) and the projection formula (08EU) for flat morphisms.

## References

* The Stacks Project, Tags 06YJ, 06YU, 0FYQ, 0FYS, 08IB and 08EU.
* AxiomMath/Stacks at commit c496df0d9beea9deaeabcea8492605f9a0a2313b,
  `StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/Basic.lean`,
  `Composition.lean` and `CompositionIso.lean`. The adapted completed
  constructions and their Apache-2.0 notice are in the proved core.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry.FourierMukai

namespace WantedExt.AlgebraicGeometry.FourierMukaiWanted

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Existence of the actual left derived module-sheaf pullbacks. Source:
Stacks 06YJ; their cochain sources are fixed in the proved core. -/
public instance_wanted derivedPullbacks_exists : HasDerivedPullbacks.{u}

/-- Existence of the actual unbounded right derived module-sheaf direct
images. Source: Stacks 0FYQ's direct-image factor. -/
public instance_wanted derivedPushforwards_exists : HasDerivedPushforwards.{u}

/-- Existence of the left derived total cochain tensor along `Q × Q`,
deriving both variables. Source: Stacks 06YU. -/
public instance_wanted derivedTensors_exists : HasDerivedTensors.{u}

end WantedExt.AlgebraicGeometry.FourierMukaiWanted

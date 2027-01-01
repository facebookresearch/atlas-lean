/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.SimplicialHomotopyLimits

/-!
# Wanted fibrant replacement of a simplicial-set diagram

For a diagram of simplicial sets indexed by a small category, the replacement map must be an
objectwise weak equivalence and the replacement diagram must have the injective fibrancy lifting
property. Its limit and the comparison from a cone are already defined in the public module.
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialHomotopyLimits

universe u

/-- Choose the actual injectively fibrant replacement of a small space diagram. -/
def_wanted simplicial_fibrant_diagram_replacement (J : Type u) [Category.{u} J]
    (D : J ⥤ SSet.{u}) : FibrantDiagramReplacement D

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.JetArcFunctors

/-!
# Representing the actual jet and formal arc functors

Ein--Mustata, arXiv:math/0612862, equation (2.1), Proposition 2.2,
Remark 2.4 and section 3. The coefficient equations and nilpotent-open
gluing of Proposition 2.2 work over any field; algebraic closure is not
used in that construction. The endpoint retains finite type over a field.

The functors, nilpotent discs and their restriction maps are already
fixed native constructions. The requests supply representing schemes
for the jet and arc functors. An arc scheme is not required to have
finite type. This does not request generic scheme gluing or generic
polynomial-ring/derived-limit constructors again.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.JetArcRepresentability

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.JetArcFunctors

universe u

/-- Finite-type representation of the actual nilpotent-disc test functor. -/
public def_wanted jetScheme (k : Type u) [Field k] (X : OverBase k)
    (finite : IsFiniteTypeOverBase k X) (n : ℕ) :
    {M : JetModel k n X // IsFiniteTypeOverBase k M.scheme}

/-- The formal compatible jet limit is represented by an actual scheme. -/
public def_wanted arcScheme (k : Type u) [Field k] (X : OverBase k)
    (finite : IsFiniteTypeOverBase k X) (jets : ∀ n : ℕ, JetModel k n X) : ArcModel k X

end WantedExt.AlgebraicGeometry.JetArcRepresentability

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
# Finite-type representation of the jet functor

For a finite-type scheme over a field, `jetScheme` asks for a finite-type scheme
representing maps from test schemes thickened by the order-`n` disc.

## References

* [L. Ein and M. Mustață, *Jet schemes and singularities*
  (equation (2.1), Proposition 2.2)][ein-mustata-jet-schemes] (not read; unverified).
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

end WantedExt.AlgebraicGeometry.JetArcRepresentability

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.ModelTheory.AlgebraCongruence

@[expose] public section

namespace WantedExt.Algebra.SimpleAlgebrasWanted

open FirstOrder FirstOrder.Language

universe u v w

/-- **Simple algebras.** An algebra $A$ of a finite type is simple precisely when $A$ has
at least two elements and every congruence on $A$ is either the identity relation
$\{(a, a) : a \in A\}$ or the full relation $A \times A$.

Sources: S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra* (1981),
Millennium Edition (2012 update), Chapter II, §8, Definition 8.8, p. 59. -/
def_wanted IsSimpleAlgebra (L : Language.{u, v}) (A : Type w)
    [L.Structure A] [L.IsFiniteTypeAlgebra A] :
    {p : Prop // p ↔ Nontrivial A ∧
      ∀ r : A → A → Prop, IsAlgebraCongruence L A r →
        r = (fun a b => a = b) ∨ r = (fun _ _ => True)}

end WantedExt.Algebra.SimpleAlgebrasWanted

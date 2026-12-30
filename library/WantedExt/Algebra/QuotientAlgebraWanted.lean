/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.ModelTheory.FiniteTypeAlgebra
public import MathlibExt.ModelTheory.AlgebraCongruence

@[expose] public section

namespace WantedExt.Algebra.QuotientAlgebraWanted

open FirstOrder FirstOrder.Language

universe u v w

/-- **Quotient algebra.** Let $A$ be an algebra of a finite type $\tau$ and $\theta$ a congruence of
$A$. The quotient algebra $A/\theta$ is the algebra of the same finite type $\tau$ whose universe is
the set $\{a/\theta : a \in A\}$ of classes $a/\theta = \{b \in A : (a, b) \in \theta\}$ and whose
operations satisfy $\omega^{A/\theta}(a_1/\theta, \dots, a_n/\theta) = \omega^A(a_1, \dots,
a_n)/\theta$ for each operation symbol $\omega$ of arity $n$; the right-hand side is independent of
the representatives since $\theta$ is a congruence. The natural map $\nu_\theta \colon A \to
A/\theta$ is $a \mapsto a/\theta$. (Burris and Sankappanavar, *A Course in Universal Algebra*
(1981), Chapter II, §5, Definition 5.2, p. 36, and §6, Definition 6.9, p. 45.) -/
def_wanted quotientAlgebra (L : Language.{u, v}) (A : Type w) [L.Structure A]
    [L.IsFiniteTypeAlgebra A] (θ : A → A → Prop) (hθ : L.IsAlgebraCongruence A θ) :
    { p : L.Structure (Quot θ) × (A → Quot θ) //
      (∀ (n : ℕ) (f : L.Functions n) (x : Fin n → A),
        @Structure.funMap L (Quot θ) p.1 n f (fun i => p.2 (x i)) =
          p.2 (@Structure.funMap L A _ n f x)) ∧
      (∀ a, p.2 a = Quot.mk θ a) ∧
      @IsFiniteTypeAlgebra L (Quot θ) p.1 }

end WantedExt.Algebra.QuotientAlgebraWanted

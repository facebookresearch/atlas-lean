/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.SystemF.SemiUnification
public import CSLibExt.Languages.LambdaCalculus.SystemF.SimpleTypeEncoding
public import Mathlib.Computability.RE

/-!
# Semi-unification is undecidable

Two-inequality semi-unification (`Cslib.Unification.TwoInequalitySemiUnifiable`) is undecidable,
and so is its left-uniform restriction, in which the two left-hand types are the same. An instance
is a tuple of simple types, read by algorithms through the numbering of simple types
(`Cslib.Unification.Term.instDenumerableEmpty`) and Mathlib's encoding of pairs, and
undecidability is the failure of Mathlib's `ComputablePred`: no computable function of the codes
decides the problem.

## References

* A. Dudenhefner, *The Undecidability of System F Typability and Type Checking for
  Reductionists*, Proceedings of the 36th Annual ACM/IEEE Symposium on Logic in Computer Science
  (LICS), 2021, § IV, Problem 30, Theorem 31, Problem 34 and Corollary 36.
  https://ps.uni-saarland.de/Publications/documents/Dudenhefner_2021_SystemF.pdf
-/

namespace Cslib.Unification

/-- **Undecidability of two-inequality semi-unification.** Simple types are built from the type
variables $0, 1, 2, \dots$ by the arrow $\to$ alone. Two pairs $(\sigma_1, \tau_1)$ and
$(\sigma_2, \tau_2)$ of simple types are semi-unifiable if there are substitutions $\varphi$,
$\psi_1$ and $\psi_2$, each replacing every type variable by a simple type, with
$\psi_1(\varphi(\sigma_1)) = \varphi(\tau_1)$ and $\psi_2(\varphi(\sigma_2)) = \varphi(\tau_2)$.
Algorithms read simple types through their codes: the type variable $x$ has code $2x$, and the
arrow $\sigma \to \tau$ has code $2\langle a, b\rangle + 1$ when $\sigma$ and $\tau$ have codes $a$
and $b$, where $\langle a, b\rangle$ is the pairing of natural numbers equal to $b^2 + a$ if
$a < b$ and to $a^2 + a + b$ otherwise. A pair of objects with codes $a$ and $b$ has code
$\langle a, b\rangle$, and a triple $(u_1, u_2, u_3)$ and a quadruple $(u_1, u_2, u_3, u_4)$ are
read as the nested pairs $(u_1, (u_2, u_3))$ and $(u_1, (u_2, (u_3, u_4)))$.

No computable (partial recursive) function of the codes decides semi-unifiability, either for all
instances or for the left-uniform ones. None decides, for every quadruple
$(\sigma_1, \tau_1, \sigma_2, \tau_2)$ of simple types, whether the pairs $(\sigma_1, \tau_1)$ and
$(\sigma_2, \tau_2)$ are semi-unifiable. None decides, for every triple $(\sigma, \tau_1, \tau_2)$
of simple types, whether the pairs $(\sigma, \tau_1)$ and $(\sigma, \tau_2)$, which have the same
left-hand type, are semi-unifiable.

Source: A. Dudenhefner, *The Undecidability of System F Typability and Type Checking for
Reductionists*, Proceedings of the 36th Annual ACM/IEEE Symposium on Logic in Computer Science
(LICS), 2021, § IV, Problem 30, Theorem 31, Problem 34 and Corollary 36, which credits
Theorem 31 to A. J. Kfoury, J. Tiuryn and P. Urzyczyn. -/
public theorem_wanted twoInequalitySemiUnifiable_undecidable :
    ¬ ComputablePred (fun p : Term Empty × Term Empty × Term Empty × Term Empty =>
        TwoInequalitySemiUnifiable p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ¬ ComputablePred (fun p : Term Empty × Term Empty × Term Empty =>
        TwoInequalitySemiUnifiable p.1 p.2.1 p.1 p.2.2)

end Cslib.Unification

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Part

/-!
# Partial combinatory algebras

A partial combinatory algebra (pca) is a set `A` with a partial binary application `a · b` and two
elements `k` and `s` satisfying three axioms. `PartialCombinatoryAlgebra A` is the type of such
structures on `A`.

## Implementation notes

The application is a map `app : A → A → Part A`: `a · b` is defined when `(app a b).Dom`, and its
value is then `(app a b).get _`. Application associates to the left, and an application expression
is defined only if all its subexpressions are: the value of an expression `e · e'` is obtained with
`Part.bind`, which is defined exactly when `e` and `e'` are defined and the application of their
values is defined. So `k · a · b = (k · a) · b` is `(app k a).bind fun f => app f b`, and
`(a · c) · (b · c)` is `(app a c).bind fun x => (app b c).bind fun y => app x y`. Kleene equality
of two expressions, both undefined or both defined with equal values, is equality in `Part A`
(`Part.ext'`).

## References

* J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Studies in Logic and the
  Foundations of Mathematics 152, Elsevier, 2008 (not read; unverified).
* J. Longley and D. Normann, *Higher-Order Computability*, Theory and Applications of
  Computability, Springer, 2015 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Languages.CombinatoryLogic

/-- **Partial combinatory algebra.** A partial combinatory algebra (pca) is a set $A$ with a partial
binary operation $(a, b) \mapsto a \cdot b$ on $A$, the application, which associates to the left,
and two elements $\mathsf{k}, \mathsf{s} \in A$ such that for all $a, b, c \in A$:

1. $\mathsf{k} \cdot a \cdot b$ is defined and equals $a$;
2. $\mathsf{s} \cdot a \cdot b$ is defined; and
3. $\mathsf{s} \cdot a \cdot b \cdot c \simeq (a \cdot c) \cdot (b \cdot c)$,

where $\simeq$ is Kleene equality: one side is defined if and only if the other is, and then they
are equal. An application expression is defined only if all its subexpressions are defined: an
expression $e \cdot e'$ is defined exactly when $e$ and $e'$ are defined and the application of the
value of $e$ to the value of $e'$ is defined, and its value is then that application.

Source: J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Studies in Logic
and the Foundations of Mathematics 152, Elsevier, 2008 (not read; unverified); J. Longley and
D. Normann, *Higher-Order Computability*, Theory and Applications of Computability, Springer, 2015
(not read; unverified). -/
structure PartialCombinatoryAlgebra (A : Type*) where
  /-- The partial application: `a · b` is defined when `(app a b).Dom`, with value
  `(app a b).get _`. -/
  app : A → A → Part A
  /-- The element `k`. -/
  k : A
  /-- The element `s`. -/
  s : A
  /-- `k · a · b` is defined and equals `a`. -/
  k_app_app (a b : A) : (app k a).bind (fun f => app f b) = Part.some a
  /-- `s · a · b` is defined. -/
  dom_s_app_app (a b : A) : ((app s a).bind fun f => app f b).Dom
  /-- `s · a · b · c ≃ (a · c) · (b · c)`, as an equality in `Part A`. -/
  s_app_app_app (a b c : A) :
    ((app s a).bind fun f => app f b).bind (fun g => app g c) =
      (app a c).bind fun x => (app b c).bind fun y => app x y

end Cslib.Languages.CombinatoryLogic

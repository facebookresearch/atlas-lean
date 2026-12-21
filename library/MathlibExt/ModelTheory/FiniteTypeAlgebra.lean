/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Basic

/-!
# Algebras of a finite type

An algebra in the sense of universal algebra is a nonempty set with one operation for each symbol
of its type. This file states the notion for a finite type with Mathlib's first-order languages and
structures: the type is a language with finitely many function symbols and no relation symbols,
and the algebra is a structure for it on a nonempty type, whose operations are the
interpretations `funMap f` of the function symbols `f`.

## Main definitions

* `FirstOrder.Language.IsFiniteTypeAlgebra`: an `L`-structure on `A` is an algebra of a finite
  type.

## References

* S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics 78, Springer, 1981, Chapter II, Definitions 1.1–1.3.
* M. Moore, *The undecidability of the definability of principal subcongruences*, J. Symbolic
  Logic 80 (2015), 384–432, Section 1.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w

/-- **Algebra of a finite type.** An `L`-structure on a type `A` is an algebra of a finite type
when the language `L` is a finite type and `A` is nonempty. A finite type is a finite set of
operation symbols, each with an arity $n \ge 0$: here `L` has no relation symbols and finitely
many function symbols, counted with their arities. The algebra is the nonempty set `A` with the
operation `funMap f` $\colon A^n \to A$ for each function symbol `f` of arity $n$; a symbol of
arity $0$ names an element of `A`. The algebra is finite when `A` is finite, and it is then given
by `L` and the tables of its operations.
(Burris and Sankappanavar, *A Course in Universal Algebra* (1981), Chapter II,
Definitions 1.1–1.3; Moore, *J. Symbolic Logic* 80 (2015), Section 1.) -/
class IsFiniteTypeAlgebra (L : Language.{u, v}) (A : Type w) [L.Structure A] : Prop where
  /-- The language has no relation symbols. -/
  isAlgebraic : L.IsAlgebraic
  /-- The language has finitely many function symbols, counted with their arities. -/
  finite_functions : Finite (Σ n, L.Functions n)
  /-- The carrier is nonempty. -/
  nonempty : Nonempty A

end FirstOrder.Language

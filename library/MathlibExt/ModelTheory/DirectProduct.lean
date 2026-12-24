/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.FiniteTypeAlgebra

/-!
# Direct products of algebras

For a family $(A_i)_{i \in I}$ of structures for a first-order language $L$, for instance algebras
of a finite type, the direct product $\prod_{i \in I} A_i$ is the structure on the functions $a$ on
$I$ with $a(i) \in A_i$ for every $i \in I$, whose operations are defined coordinatewise. When
$L$ is a finite type and every $A_i$ is an algebra of type $L$, the product is again an algebra of
type $L$; when $I$ is empty it has exactly one element, the empty function.
-/

namespace FirstOrder.Language

universe u v w x

/-- **Direct product of algebras.** Let $L$ be a first-order language, for instance a finite type,
and let $(A_i)_{i \in I}$ be a family of $L$-structures indexed by a type $I$, for instance
algebras of type $L$. The direct product $\prod_{i \in I} A_i$ has as universe the set of all
functions $a$ on $I$ with $a(i) \in A_i$ for every $i \in I$, and its operations are defined
coordinatewise: for each operation symbol $\omega$ of arity $n$ and all
$a_1, \dots, a_n \in \prod_{i \in I} A_i$,
$\omega^{\prod_i A_i}(a_1, \dots, a_n)(i) = \omega^{A_i}(a_1(i), \dots, a_n(i))$ for every
$i \in I$. A relation symbol, which an algebra does not have, holds of a tuple when it holds in
every coordinate. For $j \in I$, the projection $\pi_j$ is the map $a \mapsto a(j)$. When $I$ is
empty, the direct product has exactly one element, the empty function.

Source: as stated on the repository page [Direct products of
algebras](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/direct-products-of-algebras.md),
which credits [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium
Edition (2012 update) (Chapter II, §7, Definition 7.8, p. 53)][burris2012universal] (not read;
unverified). -/
@[expose] public def DirectProduct {I : Type w} (A : I → Type x) : Type (max w x) :=
  ∀ i, A i

namespace DirectProduct

variable {L : Language.{u, v}} {I : Type w} (A : I → Type x) [∀ i, L.Structure (A i)]

-- The operations and relations of the product are taken coordinatewise.
public instance instStructure : L.Structure (DirectProduct A) where
  funMap f a i := Structure.funMap f fun k => (a k : ∀ i, A i) i
  RelMap r a := ∀ i, Structure.RelMap r fun k => (a k : ∀ i, A i) i

variable {A}

public theorem funMap_apply {n : ℕ} (f : L.Functions n) (a : Fin n → DirectProduct A) (i : I) :
    ((Structure.funMap f a : DirectProduct A) : ∀ i, A i) i =
      Structure.funMap f fun k => (a k : ∀ i, A i) i :=
  rfl

public theorem relMap_iff {n : ℕ} (r : L.Relations n) (a : Fin n → DirectProduct A) :
    Structure.RelMap r a ↔ ∀ i, Structure.RelMap r fun k => (a k : ∀ i, A i) i :=
  Iff.rfl

-- The empty product has exactly one element, the empty function.
public instance instUnique [IsEmpty I] : Unique (DirectProduct A) :=
  inferInstanceAs (Unique (∀ i, A i))

variable (A) in
-- A product of algebras of a finite type `L` is an algebra of type `L`. The hypotheses on `L` are
-- needed for the empty family, which has no factor to supply them.
public theorem isFiniteTypeAlgebra (hL : L.IsAlgebraic) (hfin : Finite (Σ n, L.Functions n))
    [∀ i, Nonempty (A i)] : IsFiniteTypeAlgebra L (DirectProduct A) where
  isAlgebraic := hL
  finite_functions := hfin
  nonempty := inferInstanceAs (Nonempty (∀ i, A i))

-- For a nonempty family, the factors supply the hypotheses on `L`.
public instance instIsFiniteTypeAlgebra [Nonempty I] [∀ i, IsFiniteTypeAlgebra L (A i)] :
    IsFiniteTypeAlgebra L (DirectProduct A) :=
  have i := Classical.arbitrary I
  have : ∀ j, Nonempty (A j) := fun j => IsFiniteTypeAlgebra.nonempty (L := L) (A := A j)
  isFiniteTypeAlgebra A (IsFiniteTypeAlgebra.isAlgebraic (A := A i))
    (IsFiniteTypeAlgebra.finite_functions (A := A i))

end DirectProduct

end FirstOrder.Language

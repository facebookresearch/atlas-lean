/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Foundations.RelationAlgebra.AtomStructure

/-! # The point algebra -/

namespace Cslib.RelationAlgebra

/-- **The point algebra.** For the atom structure `A` specified here, `ComplexAlgebra A`
consists of all subsets of the three symbols $1', <, >$
(`Ordering.eq`, `Ordering.lt`, `Ordering.gt`), with each atom identified with its singleton.
Join, meet and complement are union, intersection and complement in the full set $1$;
$0$ is the empty set. The identity for composition is $1'$. Converse fixes $1'$ and
exchanges $<$ and $>$, acting on subsets by direct image.

On atoms, $1'$ is a two-sided identity, $< ; <$ is $<$, $> ; >$ is $>$, and both mixed
products of $<$ and $>$ are $1$. In particular the only cycle beginning with $>, >$
is $(>, >, >)$. The product of two subsets is the union of the products of their atoms.

Source: [R. Hirsch, M. Jackson and T. Kowalski, *Algebraic foundations for qualitative
calculi and networks* (arXiv:1606.09140v3, §1, Fig. 1, pp. 1–2; §1.3, p. 6;
§3, Def. 4 and the table convention, pp. 9–10)][hirsch2019qualitative]. -/
public def_wanted pointAlgebra :
    { A : AtomStructure Ordering //
      A.id = {.eq} ∧ A.conv = Ordering.swap ∧
      ∀ x y : ComplexAlgebra A, (x * y).carrier =
        ⋃ a ∈ x.carrier, ⋃ b ∈ y.carrier,
          match a, b with
          | .eq, b => {b}
          | a, .eq => {a}
          | .lt, .lt => {.lt}
          | .gt, .gt => {.gt}
          | .lt, .gt | .gt, .lt => Set.univ }

end Cslib.RelationAlgebra

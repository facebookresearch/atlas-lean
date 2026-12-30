/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RelationalAlgebra
public import Mathlib.Data.Set.Finite.Basic

/-!
# Named tuples in column order

A named tuple gives values to attributes, a positional tuple to the columns `0, …, n - 1`. A
numbering of a finite set of attributes turns each kind of tuple into the other.

* `Tuple.columnEquiv`: the bijection that a numbering of a finite set `U` gives between the tuples
  defined exactly on `U` and the functions on `Fin n`, where `n` is the number of elements of `U`.
  Its `simps` lemmas `Tuple.columnEquiv_apply` and `Tuple.columnEquiv_symm_apply_coe` give the
  value at a column and the value of the inverse at an attribute.

The set `U` comes with a proof `hU : U.Finite`, and `hU.toFinset` is the schema of its tuples. For
a schema `S : Finset A`, take `S.finite_toSet` as `hU`: then `hU.toFinset = S`, by
`Finset.finite_toSet_toFinset`.

## References

* [D. L. Poole and A. K. Mackworth, *Artificial Intelligence: Foundations of Computational Agents*
  (2nd ed., §A.3)][poole2017artificial]
-/

@[expose] public section

namespace Cslib.Databases.Tuple

variable {A D : Type*} {U : Set A}

open Classical in
/-- **Reading a named tuple in column order.** Let $U$ be a finite set of attributes, possibly
empty, and $D$ a set of values, and put $n = |U|$. A named tuple with exact domain $U$ is a tuple
over the schema $U$: it has a value $t(a) \in D$ at each attribute $a \in U$ and is undefined at
every other attribute. A positional tuple of arity $n$ is a function
$x : \{0, \dots, n - 1\} \to D$. Let $p : U \to \{0, \dots, n - 1\}$ be a numbering that uses each
position exactly once, that is, a bijective function. Then $C_p$ is the bijection from the named
tuples with exact domain $U$ to the positional tuples of arity $n$ which, with its inverse, is
given by

$$C_p(t)(i) = t(p^{-1}(i)), \qquad C_p^{-1}(x)(a) = x(p(a))$$

for $0 \le i < n$ and $a \in U$. If a named tuple is read as a total function $U \to D$, this is
Mathlib's `Equiv.arrowCongr` for $p$ on the attributes and the identity on $D$.

Source: [D. L. Poole and A. K. Mackworth, *Artificial Intelligence: Foundations of Computational
Agents* (2nd ed., §A.3, definition of a tuple before Example A.2)][poole2017artificial], for
indexing by variables rather than by integers. -/
@[simps apply symm_apply_coe]
noncomputable def columnEquiv (hU : U.Finite) (p : U → Fin hU.toFinset.card)
    (hp : Function.Bijective p) :
    {t : Tuple A D // t.IsOver hU.toFinset} ≃ (Fin hU.toFinset.card → D) where
  toFun t i := (t.1 ((Equiv.ofBijective p hp).symm i)).get
    ((t.2 _).2 (hU.mem_toFinset.2 (Subtype.property _)))
  invFun x := ⟨fun a => if h : a ∈ U then some (x (p ⟨a, h⟩)) else none, fun a => by simp⟩
  left_inv t := by
    refine Subtype.ext (funext fun a => ?_)
    by_cases h : a ∈ U
    · simp [h]
    · simp [h, t.2.eq_none (mt hU.mem_toFinset.1 h)]
  right_inv x := by simp [Equiv.ofBijective_apply_symm_apply]

end Cslib.Databases.Tuple

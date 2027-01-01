/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.WithOne.Defs

/-!
# Semidirect and wreath products of transformation semigroups

A transformation semigroup $(P, S)$ is a semigroup $S$ acting faithfully on the right of a set $P$:
a `SemigroupAction` of `Sᵐᵒᵖ` on `P` that is a `FaithfulSMul`, with `p <• s` for the action. For a
left action of a semigroup $T$ on a semigroup $S$ by endomorphisms (a `SemigroupAction T S` with
`SMulDistribClass T S S`, where `S` acts on itself by multiplication),
`SemigroupSemidirectProduct S T` is the semidirect product $S * T$. For semigroups $S$ and $T$
acting on the right of sets $P$ and $Q$, `WreathProduct Q S T` is the semigroup $W$ of the wreath
product $(P \times Q, W)$, which acts faithfully on $P \times Q$ when the two actions are faithful
and $P$ is nonempty (`WreathProduct.faithfulSMul`). `SemigroupWreathProduct S T` is the wreath
product $S \circ T$ of semigroups, and every semidirect product of $S$ and $T$ embeds in it
(`exists_injective_semigroupSemidirectProduct_mulHom`).
-/

public section

open MulOpposite
open scoped RightActions

namespace Cslib.TransformationSemigroup

/-! ### Semidirect products -/

/-- **Semidirect product of semigroups.** Let $S$ and $T$ be semigroups and let $T$ act on $S$ on
the left by endomorphisms: $(t t') \cdot s = t \cdot (t' \cdot s)$ and
$t \cdot (s s') = (t \cdot s)(t \cdot s')$ for all $t, t' \in T$ and $s, s' \in S$. The semidirect
product $S * T$ is the set $S \times T$ with the product
$(s, t)(s', t') = (s \, (t \cdot s'), t t')$, which is associative.

The operation of $S$, which the repository page writes additively, is written multiplicatively
here, so the repository page's first component $s + t \cdot s'$ reads $s \, (t \cdot s')$.

Source: as defined on the repository page `graph/roadmap/TheoryOfComputation/`
`automata-and-formal-languages/automaton-minimization-and-algebraic-theory/`
`varieties-and-algebraic-characterizations/wreath-products-of-transformation-semigroups.md`,
which credits J.-É. Pin, *Mathematical Foundations of Automata Theory*, lecture notes, version of
March 24, 2025 (Chapter XVIII, Section 1 (semidirect product) and Section 2 (wreath product, the
action (2.1), its faithfulness and the product on $W$, and Proposition XVIII.2.1))
(not read; unverified) -/
@[ext]
structure SemigroupSemidirectProduct (S T : Type*) [Semigroup S] [Semigroup T]
    [SemigroupAction T S] [SMulDistribClass T S S] where
  /-- The component in the semigroup acted on. -/
  left : S
  /-- The component in the acting semigroup. -/
  right : T

namespace SemigroupSemidirectProduct

variable {S T : Type*} [Semigroup S] [Semigroup T] [SemigroupAction T S] [SMulDistribClass T S S]

instance instSemigroup : Semigroup (SemigroupSemidirectProduct S T) where
  mul x y := ⟨x.left * x.right • y.left, x.right * y.right⟩
  mul_assoc x y z := by
    ext
    · change x.left * x.right • y.left * (x.right * y.right) • z.left =
        x.left * x.right • (y.left * y.right • z.left)
      rw [← smul_eq_mul y.left, smul_distrib_smul x.right y.left (y.right • z.left), smul_eq_mul,
        ← SemigroupAction.mul_smul, mul_assoc]
    · exact mul_assoc x.right y.right z.right

@[simp]
theorem left_mul (x y : SemigroupSemidirectProduct S T) :
    (x * y).left = x.left * x.right • y.left := rfl

@[simp]
theorem right_mul (x y : SemigroupSemidirectProduct S T) :
    (x * y).right = x.right * y.right := rfl

end SemigroupSemidirectProduct

/-! ### Wreath products -/

/-- **Wreath product of transformation semigroups.** Let $S$ and $T$ be semigroups acting on the
right of sets $P$ and $Q$, written $p \cdot s$ and $q \cdot t$, so that
$p \cdot (s s') = (p \cdot s) \cdot s'$ and $q \cdot (t t') = (q \cdot t) \cdot t'$; when both
actions are faithful, $(P, S)$ and $(Q, T)$ are transformation semigroups. Let $W$ be the set of
pairs $(f, t)$ of a function $f : Q \to S$ and an element $t \in T$, with the product
$(f, t)(f', t') = (g, t t')$, where $g(q) = f(q) \, f'(q \cdot t)$ for $q \in Q$. Then $W$ is a
semigroup acting on the right of $P \times Q$ by $(p, q) \cdot (f, t) = (p \cdot f(q), q \cdot t)$,
and the wreath product $(P, S) \circ (Q, T)$ is $(P \times Q, W)$.

The operation of $S$ and its action on $P$, which the repository page writes additively, are
written multiplicatively here, so the repository page's $p + q \cdot f$ and
$q \cdot f + (q \cdot t) \cdot f'$ read $p \cdot f(q)$ and $f(q) \, f'(q \cdot t)$.

Source: as defined on the repository page `graph/roadmap/TheoryOfComputation/`
`automata-and-formal-languages/automaton-minimization-and-algebraic-theory/`
`varieties-and-algebraic-characterizations/wreath-products-of-transformation-semigroups.md`,
which credits J.-É. Pin, *Mathematical Foundations of Automata Theory*, lecture notes, version of
March 24, 2025 (Chapter XVIII, Section 1 (semidirect product) and Section 2 (wreath product, the
action (2.1), its faithfulness and the product on $W$, and Proposition XVIII.2.1))
(not read; unverified) -/
@[ext]
structure WreathProduct (Q S T : Type*) [Semigroup S] [Semigroup T] [SemigroupAction Tᵐᵒᵖ Q] where
  /-- The function from the set acted on by the second semigroup to the first semigroup. -/
  toFun : Q → S
  /-- The component in the second semigroup. -/
  right : T

namespace WreathProduct

variable {P Q S T : Type*} [Semigroup S] [Semigroup T] [SemigroupAction Tᵐᵒᵖ Q]

instance instSemigroup : Semigroup (WreathProduct Q S T) where
  mul w w' := ⟨fun q ↦ w.toFun q * w'.toFun (q <• w.right), w.right * w'.right⟩
  mul_assoc w w' w'' := by
    ext q
    · change w.toFun q * w'.toFun (q <• w.right) * w''.toFun (q <• (w.right * w'.right)) =
        w.toFun q * (w'.toFun (q <• w.right) * w''.toFun ((q <• w.right) <• w'.right))
      rw [op_mul, SemigroupAction.mul_smul, mul_assoc]
    · exact mul_assoc w.right w'.right w''.right

@[simp]
theorem toFun_mul (w w' : WreathProduct Q S T) (q : Q) :
    (w * w').toFun q = w.toFun q * w'.toFun (q <• w.right) := rfl

@[simp]
theorem right_mul (w w' : WreathProduct Q S T) : (w * w').right = w.right * w'.right := rfl

variable [SemigroupAction Sᵐᵒᵖ P]

instance instSemigroupActionProd : SemigroupAction (WreathProduct Q S T)ᵐᵒᵖ (P × Q) where
  smul w x := (x.1 <• (unop w).toFun x.2, x.2 <• (unop w).right)
  mul_smul w w' x := by
    change (x.1 <• (unop w' * unop w).toFun x.2, x.2 <• (unop w' * unop w).right) =
      ((x.1 <• (unop w').toFun x.2) <• (unop w).toFun (x.2 <• (unop w').right),
        (x.2 <• (unop w').right) <• (unop w).right)
    rw [toFun_mul, right_mul, op_mul, op_mul, SemigroupAction.mul_smul, SemigroupAction.mul_smul]

@[simp]
theorem smul_def (w : WreathProduct Q S T) (x : P × Q) :
    x <• w = (x.1 <• w.toFun x.2, x.2 <• w.right) := rfl

/-- **The wreath product acts faithfully.** Let $(P, S)$ and $(Q, T)$ be transformation
semigroups: semigroups $S$ and $T$ acting on the right of sets $P$ and $Q$, each faithfully, so
that an element of $S$ is determined by the map $p \mapsto p \cdot s$ it induces on $P$, and
likewise for $T$ on $Q$. Suppose that $P$ is nonempty. Let $W$ be the semigroup of pairs
$(f, t)$ of a function $f : Q \to S$ and an element $t \in T$, with the product
$(f, t)(f', t') = (g, t t')$, where $g(q) = f(q) \, f'(q \cdot t)$. Then $W$ acts faithfully on
$P \times Q$ by $(p, q) \cdot (f, t) = (p \cdot f(q), q \cdot t)$.

The repository page states the faithfulness for nonempty $P$: if $P$ is empty, so is
$P \times Q$, and all elements of $W$ act alike.

Source: as stated on the repository page `graph/roadmap/TheoryOfComputation/`
`automata-and-formal-languages/automaton-minimization-and-algebraic-theory/`
`varieties-and-algebraic-characterizations/wreath-products-of-transformation-semigroups.md`,
which credits J.-É. Pin, *Mathematical Foundations of Automata Theory*, lecture notes, version of
March 24, 2025 (Chapter XVIII, Section 1 (semidirect product) and Section 2 (wreath product, the
action (2.1), its faithfulness and the product on $W$, and Proposition XVIII.2.1))
(not read; unverified) -/
theorem faithfulSMul [Nonempty P] [FaithfulSMul Sᵐᵒᵖ P] [FaithfulSMul Tᵐᵒᵖ Q] :
    FaithfulSMul (WreathProduct Q S T)ᵐᵒᵖ (P × Q) where
  eq_of_smul_eq_smul {w w'} h := by
    obtain ⟨p⟩ := ‹Nonempty P›
    induction w using MulOpposite.rec' with | h w => ?_
    induction w' using MulOpposite.rec' with | h w' => ?_
    have h' (p : P) (q : Q) := h (p, q)
    simp only [smul_def, Prod.mk.injEq] at h'
    refine congrArg op (WreathProduct.ext (funext fun q ↦ ?_) ?_)
    · exact op_injective (eq_of_smul_eq_smul fun p ↦ (h' p q).1)
    · exact op_injective (eq_of_smul_eq_smul fun q ↦ (h' p q).2)

end WreathProduct

/-! ### The wreath product of two semigroups -/

variable {T : Type*} [Semigroup T]

-- A semigroup acts on itself with an identity adjoined, on the right, by right multiplication.
instance instSemigroupActionWithOne : SemigroupAction Tᵐᵒᵖ (WithOne T) where
  smul t u := u * ((unop t : T) : WithOne T)
  mul_smul t t' u := by
    change u * ((unop t' * unop t : T) : WithOne T) =
      u * ((unop t' : T) : WithOne T) * ((unop t : T) : WithOne T)
    rw [WithOne.coe_mul, mul_assoc]

theorem withOne_op_smul (u : WithOne T) (t : T) : u <• t = u * (t : WithOne T) := rfl

instance instFaithfulSMulWithOne : FaithfulSMul Tᵐᵒᵖ (WithOne T) where
  eq_of_smul_eq_smul {t t'} h := by
    have h₁ := h 1
    rw [← op_unop t, ← op_unop t', withOne_op_smul, withOne_op_smul, one_mul, one_mul,
      WithOne.coe_inj] at h₁
    exact unop_injective h₁

/-- **Wreath product of semigroups.** For a semigroup $T$, write $T^1$ for $T$ with a new identity
element $1$ adjoined, even when $T$ already has one; $T$ acts faithfully on the right of $T^1$ by
right multiplication, and likewise a semigroup $S$ on $S^1$. For semigroups $S$ and $T$, the
wreath product $S \circ T$ is the semigroup of the wreath product $(S^1, S) \circ (T^1, T)$ of
transformation semigroups: the set of pairs $(f, t)$ of a function $f : T^1 \to S$ and an element
$t \in T$, with the product $(f, t)(f', t') = (g, t t')$, where $g(u) = f(u) \, f'(u t)$ for
$u \in T^1$.

Source: as defined on the repository page `graph/roadmap/TheoryOfComputation/`
`automata-and-formal-languages/automaton-minimization-and-algebraic-theory/`
`varieties-and-algebraic-characterizations/wreath-products-of-transformation-semigroups.md`,
which credits J.-É. Pin, *Mathematical Foundations of Automata Theory*, lecture notes, version of
March 24, 2025 (Chapter XVIII, Section 1 (semidirect product) and Section 2 (wreath product, the
action (2.1), its faithfulness and the product on $W$, and Proposition XVIII.2.1))
(not read; unverified) -/
abbrev SemigroupWreathProduct (S T : Type*) [Semigroup S] [Semigroup T] : Type _ :=
  WreathProduct (WithOne T) S T

/-- **Every semidirect product embeds in the wreath product.** Let $S$ and $T$ be semigroups and
let $T$ act on $S$ on the left by endomorphisms, so that $(t t') \cdot s = t \cdot (t' \cdot s)$
and $t \cdot (s s') = (t \cdot s)(t \cdot s')$. Let $S * T$ be the semidirect product, the set
$S \times T$ with the product $(s, t)(s', t') = (s \, (t \cdot s'), t t')$, and let $S \circ T$ be
the wreath product of semigroups, the set of pairs $(f, t)$ of a function $f : T^1 \to S$ and an
element $t \in T$ with the product $(f, t)(f', t') = (g, t t')$, where $g(u) = f(u) \, f'(u t)$
and $T^1$ is $T$ with a new identity element adjoined. Then there is an injective semigroup
morphism from $S * T$ to $S \circ T$, so $S * T$ is isomorphic to a subsemigroup of $S \circ T$.

Source: as stated on the repository page `graph/roadmap/TheoryOfComputation/`
`automata-and-formal-languages/automaton-minimization-and-algebraic-theory/`
`varieties-and-algebraic-characterizations/wreath-products-of-transformation-semigroups.md`,
which credits J.-É. Pin, *Mathematical Foundations of Automata Theory*, lecture notes, version of
March 24, 2025 (Chapter XVIII, Section 1 (semidirect product) and Section 2 (wreath product, the
action (2.1), its faithfulness and the product on $W$, and Proposition XVIII.2.1))
(not read; unverified) -/
theorem exists_injective_semigroupSemidirectProduct_mulHom {S : Type*} [Semigroup S]
    [SemigroupAction T S] [SMulDistribClass T S S] :
    ∃ φ : SemigroupSemidirectProduct S T →ₙ* SemigroupWreathProduct S T,
      Function.Injective φ := by
  let f (x : SemigroupSemidirectProduct S T) : WithOne T → S :=
    WithOne.recOneCoe x.left fun u ↦ u • x.left
  refine ⟨⟨fun x ↦ ⟨f x, x.right⟩, fun x y ↦ ?_⟩, fun x y h ↦ ?_⟩
  · refine WreathProduct.ext (funext fun u ↦ ?_) rfl
    induction u using WithOne.recOneCoe with
    | one =>
      change x.left * x.right • y.left = x.left * f y (1 * (x.right : WithOne T))
      rw [one_mul]
      rfl
    | coe u =>
      change u • (x.left * x.right • y.left) = u • x.left * (u * x.right) • y.left
      rw [SemigroupAction.mul_smul, ← smul_eq_mul x.left, smul_distrib_smul, smul_eq_mul]
  · have h₁ := congrArg (fun w : SemigroupWreathProduct S T ↦ w.toFun 1) h
    have h₂ := congrArg WreathProduct.right h
    exact SemigroupSemidirectProduct.ext h₁ h₂

end Cslib.TransformationSemigroup

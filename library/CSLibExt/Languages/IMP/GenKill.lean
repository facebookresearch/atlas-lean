/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.IMP.Coincidence
public import Mathlib.Data.Set.Basic

/-!
# Gen and kill sets of an IMP command

The kill set of an IMP command collects the variable identifiers that the command definitely
writes, and its gen set those that it may read before writing them. Both are defined by recursion
on the command, without evaluating guards; the variables of an expression are those occurring in
it syntactically. A gen/kill analysis is a function that sends a command `c` and a set `S` to
`gen c ∪ (S \ kill c)`, for two maps `gen` and `kill` from commands to sets. The gen and kill sets
of reaching definitions on control-flow graphs, a different analysis, are in
`CSLibExt.Languages.StaticAnalysis.ReachingDefinitions`.

## Main definitions

* `Cslib.IMP.Cmd.kill`: the kill set of an IMP command.
* `Cslib.IMP.Cmd.gen`: the gen set of an IMP command.
* `Cslib.IMP.Cmd.genKillAnalysis`: the gen/kill analysis of two maps from commands to sets.

## References

* Tobias Nipkow and Gerwin Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014;
  [revised January 21, 2026](https://concrete-semantics.org/concrete-semantics.pdf),
  §10.3.1, p. 167: gen/kill analyses and the recursive equations for `kill` and `gen`.
-/

@[expose] public section

namespace Cslib.IMP

namespace Cmd

/-- **Kill set of an IMP command.** For an IMP command $c$, the kill set $\mathit{kill}(c)$, the
set of natural-number variable identifiers definitely written by $c$, is defined by recursion on
$c$, without evaluating guards. For an identifier $x$, an arithmetic expression $a$, a Boolean
expression $b$ and commands $c_1$ and $c_2$:

* $\mathit{kill}(\mathtt{skip}) = \emptyset$;
* $\mathit{kill}(x := a) = \{x\}$;
* $\mathit{kill}(c_1 ; c_2) = \mathit{kill}(c_1) \cup \mathit{kill}(c_2)$;
* the conditional $\mathtt{if}\ b\ \mathtt{then}\ c_1\ \mathtt{else}\ c_2$ has kill set
  $\mathit{kill}(c_1) \cap \mathit{kill}(c_2)$;
* the loop $\mathtt{while}\ b\ \mathtt{do}\ c_1$ has kill set $\emptyset$.

Source: T. Nipkow and G. Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014;
[revised January 21, 2026](https://concrete-semantics.org/concrete-semantics.pdf)
(§10.3.1, p. 167: the function kill). -/
def kill : Cmd → Set Nat
  | .skip => ∅
  | .assign x _ => {x}
  | .seq c₁ c₂ => c₁.kill ∪ c₂.kill
  | .ite _ c₁ c₂ => c₁.kill ∩ c₂.kill
  | .while _ _ => ∅

/-- **Gen set of an IMP command.** For an IMP command $c$, the gen set $\mathit{gen}(c)$, the set
of natural-number variable identifiers that $c$ may read before writing them, is defined by
recursion on $c$, without evaluating guards. Here $\mathrm{vars}(e)$ is the set of identifiers
occurring syntactically in an arithmetic or Boolean expression $e$, and $\mathit{kill}(c_1)$ is
the kill set of a command $c_1$, the identifiers it definitely writes: it is empty for skip and
for loops, $\{x\}$ for an assignment $x := a$, the union of the kill sets of the two parts for a
sequence, and the intersection of the kill sets of the two branches for a conditional. For an
identifier $x$, an arithmetic expression $a$, a Boolean expression $b$ and commands $c_1$ and
$c_2$:

* $\mathit{gen}(\mathtt{skip}) = \emptyset$;
* $\mathit{gen}(x := a) = \mathrm{vars}(a)$;
* the sequence $c_1 ; c_2$ has gen set
  $\mathit{gen}(c_1) \cup (\mathit{gen}(c_2) \setminus \mathit{kill}(c_1))$;
* the conditional $\mathtt{if}\ b\ \mathtt{then}\ c_1\ \mathtt{else}\ c_2$ has gen set
  $\mathrm{vars}(b) \cup \mathit{gen}(c_1) \cup \mathit{gen}(c_2)$;
* the loop $\mathtt{while}\ b\ \mathtt{do}\ c_1$ has gen set
  $\mathrm{vars}(b) \cup \mathit{gen}(c_1)$.

Source: T. Nipkow and G. Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014;
[revised January 21, 2026](https://concrete-semantics.org/concrete-semantics.pdf)
(§10.3.1, p. 167: the function gen). -/
def gen : Cmd → Set Nat
  | .skip => ∅
  | .assign _ a => {v | AExp.Occurs v a}
  | .seq c₁ c₂ => c₁.gen ∪ (c₂.gen \ c₁.kill)
  | .ite b c₁ c₂ => {v | BExp.Occurs v b} ∪ c₁.gen ∪ c₂.gen
  | .while b c => {v | BExp.Occurs v b} ∪ c.gen

/-- **Gen/kill analysis.** Let $\alpha$ be a type, and let $\mathit{gen}$ and $\mathit{kill}$ map
each IMP command to a set of elements of $\alpha$. Their gen/kill analysis is the function $A$
that sends a command $c$ and a set $S$ of elements of $\alpha$ to
$A(c, S) = \mathit{gen}(c) \cup (S \setminus \mathit{kill}(c))$, the elements of
$\mathit{gen}(c)$ together with the elements of $S$ outside $\mathit{kill}(c)$. A gen/kill
analysis is a function of this form.

Source: T. Nipkow and G. Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014;
[revised January 21, 2026](https://concrete-semantics.org/concrete-semantics.pdf)
(§10.3.1, p. 167: gen/kill analyses). -/
def genKillAnalysis {α : Type*} (gen kill : Cmd → Set α) (c : Cmd) (S : Set α) : Set α :=
  gen c ∪ (S \ kill c)

@[simp] theorem kill_skip : Cmd.skip.kill = ∅ := rfl

@[simp] theorem kill_assign (x : Nat) (a : AExp) : (Cmd.assign x a).kill = {x} := rfl

@[simp] theorem kill_seq (c₁ c₂ : Cmd) : (Cmd.seq c₁ c₂).kill = c₁.kill ∪ c₂.kill := rfl

@[simp] theorem kill_ite (b : BExp) (c₁ c₂ : Cmd) :
    (Cmd.ite b c₁ c₂).kill = c₁.kill ∩ c₂.kill := rfl

@[simp] theorem kill_while (b : BExp) (c : Cmd) : (Cmd.while b c).kill = ∅ := rfl

@[simp] theorem gen_skip : Cmd.skip.gen = ∅ := rfl

@[simp] theorem gen_assign (x : Nat) (a : AExp) :
    (Cmd.assign x a).gen = {v | AExp.Occurs v a} := rfl

@[simp] theorem gen_seq (c₁ c₂ : Cmd) : (Cmd.seq c₁ c₂).gen = c₁.gen ∪ (c₂.gen \ c₁.kill) := rfl

@[simp] theorem gen_ite (b : BExp) (c₁ c₂ : Cmd) :
    (Cmd.ite b c₁ c₂).gen = {v | BExp.Occurs v b} ∪ c₁.gen ∪ c₂.gen := rfl

@[simp] theorem gen_while (b : BExp) (c : Cmd) :
    (Cmd.while b c).gen = {v | BExp.Occurs v b} ∪ c.gen := rfl

@[simp] theorem mem_genKillAnalysis {α : Type*} {gen kill : Cmd → Set α} {c : Cmd} {S : Set α}
    {v : α} : v ∈ genKillAnalysis gen kill c S ↔ v ∈ gen c ∨ v ∈ S ∧ v ∉ kill c := Iff.rfl

end Cmd

end Cslib.IMP

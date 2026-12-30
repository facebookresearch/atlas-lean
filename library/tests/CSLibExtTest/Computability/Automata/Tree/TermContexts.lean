/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Tree.TermContexts
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for heights and contexts of ground terms

Over an alphabet with a constant `a` and a binary symbol `fork`, the constant has height `1`,
`fork(a, a)` has height `2`, the variable alone and `fork((), a)` are contexts, and `fork((), ())`
is not.
-/

namespace Cslib.Automata

open FirstOrder

namespace TermContextsTest

private inductive Sym : ℕ → Type where
  | a : Sym 0
  | fork : Sym 2

private abbrev L : Language where
  Functions := Sym
  Relations := fun _ ↦ Empty

private def a : L.Term Empty := .func Sym.a Fin.elim0

private def fork (l r : L.Term Empty) : L.Term Empty :=
  .func Sym.fork (Fin.cases l (fun _ ↦ r))

private def aU : L.Term Unit := .func Sym.a Fin.elim0

private def forkU (l r : L.Term Unit) : L.Term Unit :=
  .func Sym.fork (Fin.cases l (fun _ ↦ r))

-- A constant has height `1`.
example : groundHeight a = 1 := by
  rw [a, groundHeight_func]
  rfl

-- `fork(a, a)` has height `2`.
example : groundHeight (fork a a) = 2 := by
  have ha : groundHeight a = 1 := by
    rw [a, groundHeight_func]
    rfl
  have hconst : (fun i : Fin 2 => groundHeight (Fin.cases a (fun _ ↦ a) i : L.Term Empty)) =
      fun _ => 1 := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [ha]
  rw [fork, groundHeight_func, hconst, Finset.sup_const Finset.univ_nonempty]

-- The variable alone is a context.
example : holeCount (.var () : L.Term Unit) = 1 := holeCount_var

-- `fork((), a)` is a context: the variable occurs once.
example : holeCount (forkU (.var ()) aU) = 1 := by
  have haU : holeCount aU = 0 := by
    rw [aU, holeCount_func]
    rfl
  rw [forkU, holeCount_func, Fin.sum_univ_two]
  change holeCount (.var () : L.Term Unit) + holeCount aU = 1
  rw [holeCount_var, haU]

-- `fork((), ())` is not a context: the variable occurs twice.
example : holeCount (forkU (.var ()) (.var ())) ≠ 1 := by
  rw [forkU, holeCount_func, Fin.sum_univ_two]
  change holeCount (.var () : L.Term Unit) + holeCount (.var () : L.Term Unit) ≠ 1
  rw [holeCount_var]
  decide

end TermContextsTest

end Cslib.Automata

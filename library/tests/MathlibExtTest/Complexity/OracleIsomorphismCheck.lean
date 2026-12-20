/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.OracleIsomorphismCheck

open ComplexityTheory.IsomorphismCheck Equiv Finset

private def edge (s t : Fin 3) : Adjacency 3 := fun i j ↦
  (i == s && j == t) || (i == t && j == s)
private def a := edge 0 1
private def b := edge 1 2
private def emptyGraph : Adjacency 3 := fun _ _ ↦ false

-- On this fixture the cyclic permutation is an isomorphism. This decision program can test
-- equality and that relabeling, also on the marked graph, but returns only a bit to the checker.
private def encoding := ((Equiv.refl (Fin 3)).sumCongr
  (finProdFinEquiv (m := 3) (n := 5))).trans finSumFinEquiv
private def liftShift : Perm (Fin 18) :=
  encoding.symm.trans (((finRotate 3).sumCongr ((finRotate 3).prodCongr (Equiv.refl _))).trans
    encoding)
private def acceptPerm {n : ℕ} (p : Perm (Fin n)) (g h : Adjacency n) :=
  decide (∀ i j, g i j = h (p i) (p j))
private def testProgram : Oracle := fun n g h ↦
  if h3 : n = 3 then acceptPerm (finRotate 3) (h3 ▸ g) (h3 ▸ h) || decide (g = h)
  else if h18 : n = 18 then acceptPerm liftShift (h18 ▸ g) (h18 ▸ h) || decide (g = h)
  else false

#guard testProgram 3 a b && !(testProgram 3 a emptyGraph)
#guard (search testProgram a b).2.map (fun e : Perm (Fin 3) ↦ List.ofFn (fun i ↦ e i)) =
  some [1, 2, 0]
#guard (search testProgram a b).1 = 5
#guard positiveCheck testProgram a b
#guard !(positiveCheck (fun _ _ _ ↦ true) a emptyGraph)
#guard (search (fun _ _ _ ↦ false) a b).1 = 3
#guard (search (fun _ _ _ ↦ false) a b).2.isNone

-- The deliberately faulty program compares whether vertex zero is incident to any edge.
-- It says no on this isomorphic pair. Its two replies on a relabeling always disagree, so
-- exactly half the one-trial tapes and a quarter of two-trial tapes fool the checker.
private def feature {n : ℕ} (g : Adjacency n) := decide (∃ i j, i.val = 0 ∧ g i j = true)
private def bad : Oracle := fun _ g h ↦ feature g == feature h
#guard !(bad 3 a b)
#guard ((univ : Finset (Fin 1 → Bool × Perm (Fin 3))).filter (fun z ↦ check bad a b 1 z)).card = 6
#guard ((univ : Finset (Fin 2 → Bool × Perm (Fin 3))).filter (fun z ↦ check bad a b 2 z)).card = 36
#guard check bad a b 0 (fun i ↦ Fin.elim0 i)
#guard !(check (fun _ _ _ ↦ true) a emptyGraph 0 (fun i ↦ Fin.elim0 i))

-- An edge-count oracle suffices on this particular edge/empty no-instance. It accepts every
-- trial as consistent without any witness or invariance assumption about other instances.
private def countEdges {n : ℕ} (g : Adjacency n) :=
  (univ.filter (fun ij : Fin n × Fin n ↦ g ij.1 ij.2)).card
private def counts : Oracle := fun _ g h ↦ countEdges g == countEdges h
#guard ∀ z : Fin 2 → Bool × Perm (Fin 3), check counts a emptyGraph 2 z

example (P : Oracle) : (search P a b).1 ≤ 9 := (search_spec P a b).1

example (P : Oracle) (ok : ∀ m g h, Simple g → Simple h → (P m g h = true ↔ Iso g h))
    (k : ℕ) (z : Fin k → Bool × Perm (Fin 3)) : check P a b k z = true :=
  (guarantees P a b k).1 (by decide) (by decide) ok z

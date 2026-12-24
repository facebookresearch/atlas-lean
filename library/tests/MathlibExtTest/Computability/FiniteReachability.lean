/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Computability.Primrec.List
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Computability.FiniteReachability

/-! # Tests for reachability in a computable graph with finite reachable sets -/

open Relation

/-- Halving steps never increase a number, so finitely many numbers can be reached from each one. -/
example : ComputablePred fun p : ℕ × ℕ => ReflTransGen (fun x y => y ∈ [x / 2]) p.1 p.2 := by
  refine MetaMathlibExt.ComputablePred.reflTransGen
    (Primrec.list_cons.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const []))
    fun a => (Set.finite_Iic a).subset fun b h => ?_
  induction h with
  | refl => exact Set.self_mem_Iic
  | tail _ h ih => exact (List.mem_singleton.1 h).trans_le ((Nat.div_le_self _ _).trans ih)

/-- Boundary case: without successors, every element reaches only itself. -/
example {α : Type*} [Primcodable α] : ComputablePred fun p : α × α => p.1 = p.2 := by
  have h (a b : α) : ReflTransGen (fun x y => y ∈ (fun _ => [] : α → List α) x) a b ↔ a = b := by
    refine ⟨fun h => ?_, fun h => h ▸ .refl⟩
    induction h with
    | refl => rfl
    | tail _ h _ => exact absurd h List.not_mem_nil
  exact (MetaMathlibExt.ComputablePred.reflTransGen (Primrec.const []) fun a =>
    (Set.finite_singleton a).subset fun b hb => ((h a b).1 hb).symm).of_eq fun p => h p.1 p.2

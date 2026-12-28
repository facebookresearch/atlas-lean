/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.CallByNeed.Launchbury

/-! # Tests for Launchbury's original natural semantics -/

namespace Cslib.Languages.LambdaCalculus.CallByNeed.Launchbury

-- The original occurrence of `0` stays free, the inner occurrence follows the lambda binder,
-- and neither the lambda nor the generated let reuses `0` or the explicitly forbidden name `1`.
example :
    ∃ x y : ℕ,
      ((naturalSemantics ℕ).normalize {1} (.app (.var 0) (.lam 0 (.var 0))) ⟨trivial, trivial⟩).val =
        .letrec (.cons y (.lam x (.var x)) .nil) (.app (.var 0) y) ∧
        x ≠ y ∧ Disjoint ({x, y} : Finset ℕ) {0, 1} := by
  let n := (naturalSemantics ℕ).normalize {1} (.app (.var 0) (.lam 0 (.var 0))) ⟨trivial, trivial⟩
  change ∃ x y : ℕ, n.val = _ ∧ _
  obtain ⟨hr, hn, hf⟩ := n.property
  generalize n.val = e at hr hn hf ⊢
  cases hr with
  | appLet _ hfun harg =>
    cases hfun
    cases harg with
    | lam hbody =>
      cases hbody
      simp only [extend, List.lookup_cons_self, Option.getD_some, id_eq] at *
      refine ⟨_, _, rfl, ?_, ?_⟩
      · simpa [Normalized, binders, bindingBinders, Pure, PureBinds, Expr.fv, Binds.fv, Binds.vars,
          ne_comm] using hn.2.1
      · simpa [binders, bindingBinders, Raw.names, Finset.union_comm, Finset.insert_comm,
          and_comm] using hf

-- The cached abstraction keeps binder `1`; the copy returned by the variable rule uses `2`.
example : (naturalSemantics ℕ).evaluate [(0, .lam 1 (.var 1))] (.var 0)
    [(0, .lam 1 (.var 1))] (.lam 2 (.var 2)) := by
  let v : Expr ℕ := .lam 1 (.var 1)
  let π : Equiv.Perm ℕ := Equiv.swap 1 2
  have hv : v.map π = .lam 2 (.var 2) := by simp [v, π, Expr.map]
  change (naturalSemantics ℕ).evaluate [(0, v)] (.var 0) [(0, v)] (.lam 2 (.var 2))
  rw [← hv, (naturalSemantics ℕ).evaluate_iff]
  let d : Derivation [(0, v)] (.var 0) [(0, v)] (v.map π) :=
    .var π (by simp [v, Expr.fv]) rfl (by simp [Heap.dom]) .lam
  have hd : d.valid := by
    simp [d, v, π, Derivation.valid, Good, ValidHeap, Pure, heapBinders, Heap.erase, Heap.fv,
      Expr.fv, Expr.map, binders]
  refine ⟨hd.1, hd.2.1, _, _, fun _ => rfl, fun _ => rfl, d, hd, ?_⟩
  simp [d, v, π, Derivation.fresh, Derivation.newNames, Heap.names, Expr.names, binders]

example (Δ : Heap ℕ) (z : Expr ℕ) : ¬ (naturalSemantics ℕ).evaluate [] (.var 0) Δ z :=
  (naturalSemantics ℕ).black_hole [] 0 Δ z rfl

end Cslib.Languages.LambdaCalculus.CallByNeed.Launchbury

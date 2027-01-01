/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.InductiveInvariant
public import Mathlib.ModelTheory.Complexity

/-! # Linear constrained Horn clauses for transition-system safety -/

public section

namespace Cslib.LTS

open FirstOrder

/-- **Safety as linear constrained Horn satisfiability.** Fix a first-order structure $M$ on a
nonempty domain $D$ and $n \ge 0$. Let $I(x)$, $R(x,x')$ and $B(x)$ be quantifier-free formulas
of its language with no other free variables, where $x,x'$ are disjoint lists of $n$ distinct
variables each. They specify initial states, transitions and bad states on $D^n$, respectively.

No finite execution from an initial state, even one of length zero, ends in a bad state if and
only if some subset of $D^n$, not necessarily definable in $M$, interprets a fresh predicate
$P$ so that for all $x,x'$ the following linear clauses hold:
$I(x) \Rightarrow P(x)$, $P(x) \land R(x,x') \Rightarrow P(x')$ and
$P(x) \land B(x) \Rightarrow \bot$. The reachable states form the least interpretation under
inclusion satisfying the first two clauses. At $n = 0$ the only state is the empty tuple and
$P$ is nullary.

This follows from `Cslib.LTS.safety_by_inductive_invariants`, the general result for an arbitrary
labelled transition system with arbitrary sets of initial and bad states.

Source: K. Hoder and N. Bjørner, *Generalized property directed reachability*, SAT 2012,
§2, rule G-INV and equation (1), with safety predicate $\neg B$ (not read; unverified). -/
theorem safety_as_linearHornClauses {L : Language} (M : (∅ : L.Theory).ModelType) {n : ℕ}
    (I : {φ : L.Formula (Fin n) // φ.IsQF})
    (R : {φ : L.Formula (Fin n ⊕ Fin n) // φ.IsQF})
    (B : {φ : L.Formula (Fin n) // φ.IsQF}) :
    let initial : Set (Fin n → M) := {x | I.val.Realize x}
    let lts : LTS (Fin n → M) Unit := ⟨fun x _ y => R.val.Realize (Sum.elim x y)⟩
    let closed := fun P : Set (Fin n → M) =>
      (∀ x, I.val.Realize x → x ∈ P) ∧ (∀ x y, x ∈ P ∧ R.val.Realize (Sum.elim x y) → y ∈ P)
    (Disjoint (lts.reachableFrom initial) {x | B.val.Realize x} ↔
      ∃ P, closed P ∧ ∀ x, x ∈ P ∧ B.val.Realize x → False) ∧
    IsLeast {P | closed P} (lts.reachableFrom initial) := by
  intro initial lts closed
  have inductive_iff (P : Set (Fin n → M)) : lts.InductiveFrom initial P ↔ closed P :=
    ⟨fun h => ⟨fun _ hx => h.1 hx, fun x y hxy => h.2 x () y hxy.2 hxy.1⟩,
      fun h => ⟨fun x hx => h.1 x hx, fun x _ y hxy hx => h.2 x y ⟨hx, hxy⟩⟩⟩
  have general := lts.safety_by_inductive_invariants initial {x | B.val.Realize x}
  refine ⟨general.2.2.trans (exists_congr fun P => and_congr (inductive_iff P) ?_), ?_⟩
  · simp only [Set.disjoint_left, Set.mem_ofPred_eq, and_imp]
  · simpa only [inductive_iff] using general.2.1

end Cslib.LTS

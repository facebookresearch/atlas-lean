/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.AvailableExpressions
import CSLibExt.Languages.StaticAnalysis.WorkList
import CSLibExt.Languages.StaticAnalysis.MeetOverAllPathsModel
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Card

namespace AvailableExpressionsTest

open FirstOrder FirstOrder.Language Function Relation Cslib Cslib.Semantics.Rewriting
open Cslib.StaticAnalysis Cslib.StaticAnalysis.AvailableExpressions

variable {N : Type*} {L : Language} {V : Type*} [DecidableEq V] (G : CFG N L V)

/-- The least element of the lattice $(\mathcal{P}(\mathrm{Exps}), \supseteq)$ is all of
$\mathrm{Exps}$, and its top element is the empty set. -/
example : OrderDual.ofDual (⊥ : G.Lattice) = Set.univ ∧ OrderDual.ofDual (⊤ : G.Lattice) = ∅ :=
  ⟨rfl, rfl⟩

/-- The constraint of the entry is the empty set. -/
theorem constraint_entry (x : N → Set G.Expression) : constraint G x G.entry = ∅ := by
  classical
  unfold constraint
  simp

/-- At every node other than the entry, an expression satisfies the constraint when it is in
$\mathrm{JOIN}(v)$ or computed by the statement of $v$, and contains no variable that the
statement assigns. -/
theorem mem_constraint_iff (x : N → Set G.Expression) {v : N} (hv : v ≠ G.entry)
    (e : G.Expression) :
    e ∈ constraint G x v ↔
      (e ∈ join G x v ∨ (e : L.Term V) ∈ (G.stmt v).exps) ∧
        ∀ X, (G.stmt v).assigned = some X → X ∉ (e : L.Term V).varFinset := by
  classical
  unfold constraint
  simp only [hv, ↓reduceIte]
  cases h : G.stmt v with
  | assign X E =>
    simp only [removeContaining, Stmt.exps, Stmt.assigned, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_preimage, Option.some.injEq, forall_eq']
  | cond E => simp [Stmt.exps, Stmt.assigned]
  | output E => simp [Stmt.exps, Stmt.assigned]
  | other => simp [Stmt.exps, Stmt.assigned]

/-- The result of the analysis satisfies the constraints. -/
theorem availableExpressions_eq (v : N) :
    availableExpressions G v = constraint G (availableExpressions G) v :=
  congrArg OrderDual.ofDual (congrFun (OrderHom.map_lfp (constraintMap G)) v).symm

/-- The result is the least solution in $(\mathcal{P}(\mathrm{Exps}), \supseteq)$, that is, it
contains the value at every node of every other solution. -/
theorem subset_availableExpressions {y : N → Set G.Expression}
    (hy : ∀ v, y v = constraint G y v) (v : N) : y v ⊆ availableExpressions G v :=
  OrderHom.lfp_le_fixed (constraintMap G) (a := fun w => OrderDual.toDual (y w))
    (funext fun w => congrArg OrderDual.toDual (hy w).symm) v

/-- The generated expressions of a node, for the gen/kill form. -/
def gen (v : N) : Set G.Expression :=
  match G.stmt v with
  | .assign X E => removeContaining G (Subtype.val ⁻¹' exps E) X
  | .cond E => Subtype.val ⁻¹' exps E
  | .output E => Subtype.val ⁻¹' exps E
  | .other => ∅

/-- The killed expressions of a node, those containing the variable it assigns. -/
def kill (v : N) : Set G.Expression :=
  {e | ∃ X, (G.stmt v).assigned = some X ∧ X ∈ (e : L.Term V).varFinset}

/-- The constraint of each node other than the entry has the gen/kill form
$\ell \mapsto \mathit{gen}[v] \cup (\ell \setminus \mathit{kill}[v])$ applied to
$\mathrm{JOIN}(v)$; for an assignment $X = E$, the generated set is $\mathrm{exps}(E) \downarrow X$
and the killed set is that of the expressions containing $X$. -/
theorem constraint_eq_gen_union_diff_kill (x : N → Set G.Expression) {v : N}
    (hv : v ≠ G.entry) : constraint G x v = gen G v ∪ (join G x v \ kill G v) := by
  ext e
  rw [mem_constraint_iff G x hv]
  unfold gen kill
  cases h : G.stmt v with
  | assign X E =>
    simp only [Stmt.exps, Stmt.assigned, removeContaining, Option.some.injEq, Set.mem_union,
      Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_sdiff, exists_eq_left', forall_eq']
    tauto
  | cond E => simp [Stmt.exps, Stmt.assigned, or_comm]
  | output E => simp [Stmt.exps, Stmt.assigned, or_comm]
  | other => simp [Stmt.exps, Stmt.assigned]

/-- Along a path from the entry, an expression in a solution at the last node is computed at some
node of the path and none of its variables is assigned from that node on. -/
theorem exists_of_mem_solution {x : N → Set G.Expression} (hx : ∀ v, x v = constraint G x v)
    (e : G.Expression) (ss : ℕ → N) (h0 : ss 0 = G.entry) :
    ∀ k, G.graph.FiniteRun ss k → e ∈ x (ss k) →
      ∃ i ≤ k, (e : L.Term V) ∈ (G.stmt (ss i)).exps ∧
        ∀ j, i ≤ j → j ≤ k → ∀ X, (G.stmt (ss j)).assigned = some X →
          X ∉ (e : L.Term V).varFinset := by
  intro k
  induction k with
  | zero =>
    intro _ he
    rw [hx, h0, constraint_entry] at he
    exact absurd he (Set.notMem_empty e)
  | succ k ih =>
    intro hrun he
    obtain ⟨⟨⟩, hedge⟩ := hrun k (Nat.lt_succ_self k)
    have hne : ss (k + 1) ≠ G.entry := fun h => G.entry_no_pred (ss k) (h ▸ hedge)
    rw [hx, mem_constraint_iff G x hne] at he
    obtain ⟨hjoin | hcomp, hno⟩ := he
    · have hk : e ∈ x (ss k) := Set.mem_iInter₂.mp hjoin (ss k) hedge
      obtain ⟨i, hi, hc, hn⟩ := ih (fun i hi => hrun i (by omega)) hk
      refine ⟨i, by omega, hc, fun j hij hjk X hX => ?_⟩
      rcases Nat.lt_or_ge j (k + 1) with hj | hj
      · exact hn j hij (by omega) X hX
      · obtain rfl : j = k + 1 := by omega
        exact hno X hX
    · refine ⟨k + 1, le_rfl, hcomp, fun j hij hjk X hX => ?_⟩
      obtain rfl : j = k + 1 := by omega
      exact hno X hX

/-- Available expressions analysis is a must analysis: every expression in the result at a node
is available at the point after that node. -/
theorem available_of_mem_availableExpressions {e : G.Expression} {v : N}
    (he : e ∈ availableExpressions G v) : Available G (e : L.Term V) v := by
  intro ss k h0 hk hrun
  subst hk
  exact exists_of_mem_solution G (availableExpressions_eq G) e ss h0 k hrun he

/-- No expression is available at the point after the entry, which computes nothing. -/
theorem not_available_entry (e : L.Term V) : ¬ Available G e G.entry := by
  intro h
  obtain ⟨i, hi, hc, -⟩ :=
    h (fun _ => G.entry) 0 rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero i))
  obtain rfl : i = 0 := by omega
  rw [G.entry_stmt] at hc
  exact hc

omit [DecidableEq V] in
/-- The nontrivial subexpressions of an operator application: the application itself when the
operator has positive arity, and the nontrivial subexpressions of its arguments. -/
theorem exps_func {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term V) :
    exps (Term.func f ts) = {e | e = Term.func f ts ∧ 0 < l} ∪ ⋃ i, exps (ts i) := by
  ext e
  simp only [exps, MathlibExt.Logic.StrictEncompassmentWanted.IsSubterm, Set.mem_ofPred_eq,
    Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨rfl | ⟨i, hi⟩, hn⟩
    · exact Or.inl ⟨rfl, hn⟩
    · exact Or.inr ⟨i, hi, hn⟩
  · rintro (⟨rfl, hl⟩ | ⟨i, hi, hn⟩)
    · exact ⟨Or.inl rfl, hl⟩
    · exact ⟨Or.inr ⟨i, hi⟩, hn⟩

omit [DecidableEq V] in
/-- A variable has no nontrivial subexpression. -/
theorem exps_var (x : V) : exps (Term.var x : L.Term V) = ∅ := by
  ext e
  simp only [exps, MathlibExt.Logic.StrictEncompassmentWanted.IsSubterm, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl h
  exact h

omit [DecidableEq V] in
/-- Every set $\mathrm{exps}(E)$ is finite. -/
theorem exps_finite (E : L.Term V) : (exps E).Finite := by
  induction E with
  | var x => rw [exps_var]; exact Set.finite_empty
  | func f ts ih =>
    rw [exps_func]
    refine Set.Finite.union ?_ (Set.finite_iUnion ih)
    exact (Set.finite_singleton _).subset fun e he => he.1

omit [DecidableEq V] in
/-- On a finite graph, $\mathrm{Exps}$ is finite. -/
theorem exps_finite_of_finite [Finite N] : G.Exps.Finite := by
  refine Set.finite_iUnion fun v => ?_
  cases G.stmt v with
  | assign X E => exact exps_finite E
  | cond E => exact exps_finite E
  | output E => exact exps_finite E
  | other => exact Set.finite_empty

/-- The successors of a node, the nodes whose constraints read its value. -/
noncomputable def successors [Fintype N] (v : N) : Finset N := by
  classical
  exact Finset.univ.filter (fun w => G.graph.Tr v () w)

theorem constraint_congr {x y : N → Set G.Expression} {v : N} (h : join G x v = join G y v) :
    constraint G x v = constraint G y v := by
  classical
  unfold constraint
  simp only [h]

/-- On a finite graph, the simple work-list algorithm of
`Cslib.StaticAnalysis.WorkList.sn_and_isLeast_fixedPoints`, run on the constraint map from the
least element with every node in the work-list, always terminates, and every run that cannot
continue ends with an empty work-list and the result of the analysis. -/
theorem workList_availableExpressions [Fintype N] [DecidableEq N] :
    SN (WorkList.Step (constraintMap G) (successors G)) (⊥, Finset.univ) ∧
      ∀ s, NormalForm (WorkList.Step (constraintMap G) (successors G)) (⊥, Finset.univ) s →
        s.2 = ∅ ∧ (fun v => OrderDual.ofDual (s.1 v)) = availableExpressions G := by
  have : Finite G.Expression := (exps_finite_of_finite G).to_subtype
  have hdep : ∀ i j, j ∉ successors G i → ∀ (x : N → G.Lattice) a,
      constraintMap G (Function.update x i a) j = constraintMap G x j := by
    intro i j hj x a
    change OrderDual.toDual _ = OrderDual.toDual _
    congr 1
    refine constraint_congr G (Set.iInter₂_congr fun w hw => ?_)
    have hwi : w ≠ i := by
      rintro rfl
      classical
      exact hj (by simp [successors, hw])
    simp [Function.update_of_ne hwi]
  obtain ⟨hsn, hnf⟩ := WorkList.sn_and_isLeast_fixedPoints (constraintMap G) (successors G) hdep
  refine ⟨hsn, fun s hs => ⟨(hnf s hs).1, ?_⟩⟩
  have := (hnf s hs).2.unique (OrderHom.isLeast_lfp (constraintMap G))
  funext v
  rw [this]
  rfl

/-- The gen/kill transfer function of a node, as a monotone map on the lattice
$(\mathcal{P}(\mathrm{Exps}), \supseteq)$. -/
def transfer (v : N) : G.Lattice →o G.Lattice where
  toFun ℓ := OrderDual.toDual (gen G v ∪ (OrderDual.ofDual ℓ \ kill G v))
  monotone' _ _ h := Set.union_subset_union_right _ (Set.sdiff_subset_sdiff_left h)

/-- On a finite graph whose nodes are all reachable from the entry, the constraint map is main's
forward dataflow map `Cslib.StaticAnalysis.forwardMap` with the gen/kill transfer functions and
the empty set at the entry. -/
theorem constraintMap_eq_forwardMap [Fintype N] (hreach : ∀ n, G.graph.CanReach G.entry n) :
    constraintMap G = forwardMap G.graph G.entry (transfer G) (OrderDual.toDual ∅) hreach := by
  refine OrderHom.ext _ _ (funext fun x => funext fun v => ?_)
  by_cases hv : v = G.entry
  · subst hv
    rw [forwardMap_entry]
    change OrderDual.toDual (constraint G _ G.entry) =
      OrderDual.toDual (gen G G.entry ∪ ((∅ : Set G.Expression) \ kill G G.entry))
    rw [constraint_entry]
    simp [gen, G.entry_stmt]
  · rw [forwardMap_of_ne _ _ hreach x hv]
    change OrderDual.toDual (constraint G _ v) = OrderDual.toDual (gen G v ∪ (OrderDual.ofDual
      ((predecessors G.graph v).sup' (predecessors_nonempty (hreach v) hv) x) \ kill G v))
    rw [constraint_eq_gen_union_diff_kill G _ hv]
    congr 3
    rw [Finset.ofDual_sup', Finset.inf'_eq_inf, Finset.inf_set_eq_iInter]
    ext e
    simp [join, mem_predecessors]

end AvailableExpressionsTest

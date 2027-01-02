/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.Strips.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The delete relaxation of STRIPS tasks and relaxed reachability

A STRIPS task in positive normal form has atoms, an initial state, a goal and operators $o$ with a
precondition $\mathrm{pre}(o)$, an add list $\mathrm{add}(o)$ and a delete list $\mathrm{del}(o)$,
with no negative preconditions or goals. Its delete relaxation replaces every delete list by the
empty set, and the relaxed reachable set from a state $s$ is the least set $R \supseteq s$ such that
$\mathrm{pre}(o) \subseteq R$ implies $\mathrm{add}(o) \subseteq R$ for every operator $o$. With
finitely many atoms $F$ and operators $O$: the relaxed task is solvable from $s$ exactly when the
goal lies in the relaxed reachable set; the rounds
$R \mapsto R \cup \bigcup \{\mathrm{add}(o) : \mathrm{pre}(o) \subseteq R\}$ from $s$ reach that set
and stop changing within $|F| + 1$ rounds, each of which scans the $|O|$ operators; and every plan
of the task is a relaxed plan.

**Setting.** STRIPS tasks, operators, states, applicability, strict execution
(`Task.Executes`) and goal states are those of `Planning/Strips/Basic`, whose progression adds and
then deletes. A task in positive normal form has no negative goal and no negative precondition.
An operator with delete list $D$ and add list $A$ can be represented with the delete list
$D \setminus A$, which gives the delete-first successor $(s \setminus D) \cup A$
(`Operator.apply_eq_deleteFirst_sdiff`). Operator costs are nonnegative
reals, and plan costs and the optimal cost $h^*$ take values in $[0, \infty]$.

* `Task.PositiveNormalForm`, `Task.IsPlan`, `planCost`, `Task.optimalCost`, `Task.IsAdmissible`:
  positive normal form, plans, their costs, the optimal cost $h^*(s)$ and admissible heuristics.
* `Operator.relax`, `Task.relax`, `Task.IsRelaxClosed`, `Task.relaxStep`,
  `Task.relaxedReachable`: the delete relaxation, closed sets, one round of relaxed reachability
  and the relaxed reachable set.
* `Task.relaxedReachable_least`, `Task.subset_relaxedReachable`,
  `Task.isRelaxClosed_relaxedReachable`, `Task.mem_relaxStep`: the relaxed reachable set is the
  least closed set containing the state.
* `Task.exists_iterate_relaxStep_eq`: the rounds reach the relaxed reachable set within $|F|$
  rounds, and the next round changes nothing.
* `Task.exists_isPlan_relax_iff`: the relaxed task is solvable exactly when the goal is relaxed
  reachable.
* `Task.isPlan_relax_of_isPlan`, `Task.Executes.append`: plans of the task are relaxed plans, and
  executions compose.

**Reading.** Relaxed reachability is a polynomial test that every solvable state passes: a state
from which the goal is not relaxed reachable has no plan.

## References

* M. Helmert and C. Domshlak, *Landmarks, critical paths and abstractions: what's the difference
  anyway?*, International Conference on Automated Planning and Scheduling (ICAPS 2009), Definition
  1, in substance.
* M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides on
  delete relaxation heuristics, in substance.
* T. Bylander, *The computational complexity of propositional STRIPS planning*, Artificial
  Intelligence 69 (1994), in substance.
-/

@[expose] public section

namespace Cslib.Planning.Strips

open Finset

variable {α : Type*} [DecidableEq α]

/-! ### Positive normal form, plans and admissibility -/

/-- **Positive normal form.** A STRIPS task is in positive normal form when it has no negative goal
and no operator has a negative precondition.

Source: M. Helmert and C. Domshlak, *Landmarks, critical paths and abstractions: what's the
difference anyway?*, International Conference on Automated Planning and Scheduling (ICAPS 2009),
Definition 1, in substance. Introduced here, as notation: this definition. -/
def Task.PositiveNormalForm (task : Task α) : Prop :=
  task.goalNeg = ∅ ∧ ∀ o ∈ task.ops, o.preNeg = ∅

/-- **A plan from a state.** A finite sequence of operators of the task, each applicable in turn
(strict execution), that ends in a goal state. The empty sequence is a plan exactly when the state
is a goal state.

Source: M. Helmert and C. Domshlak, *Landmarks, critical paths and abstractions: what's the
difference anyway?*, International Conference on Automated Planning and Scheduling (ICAPS 2009),
Definition 1, in substance. Introduced here, as notation: this definition. -/
def Task.IsPlan (task : Task α) (s : State α) (plan : List (Operator α)) : Prop :=
  ∃ s', task.Executes s plan s' ∧ task.IsGoalState s'

/-- **The cost of a plan.** For nonnegative real operator costs $w$, the sum of the costs of the
operators of the plan, counting repetitions, in $[0, \infty]$; the empty plan costs $0$.

Source: M. Helmert and C. Domshlak, *Landmarks, critical paths and abstractions: what's the
difference anyway?*, International Conference on Automated Planning and Scheduling (ICAPS 2009),
Definition 1, in substance. Introduced here, as notation: this definition. -/
noncomputable def planCost (w : Operator α → NNReal) (plan : List (Operator α)) : ENNReal :=
  (plan.map fun o => (w o : ENNReal)).sum

/-- **The optimal cost.** For a STRIPS task, nonnegative real operator costs $w$ and a state $s$,
$h^*(s)$ is the least cost of a plan from $s$, and $\infty$ if there is no plan.

Source: M. Helmert and C. Domshlak, *Landmarks, critical paths and abstractions: what's the
difference anyway?*, International Conference on Automated Planning and Scheduling (ICAPS 2009),
Definition 1, in substance. Introduced here, as notation: this definition. -/
noncomputable def Task.optimalCost (task : Task α) (w : Operator α → NNReal) (s : State α) :
    ENNReal :=
  ⨅ (plan : List (Operator α)) (_ : task.IsPlan s plan), planCost w plan

/-- **Admissible heuristics.** A heuristic $h$ with values in $[0, \infty]$ is admissible for a
STRIPS task and costs $w$ when $h(s) \le h^*(s)$ for every state $s$, not only for the states
reachable from the initial state.

Source: M. Helmert and C. Domshlak, *Landmarks, critical paths and abstractions: what's the
difference anyway?*, International Conference on Automated Planning and Scheduling (ICAPS 2009),
Definition 1, in substance. Introduced here, as notation: this definition. -/
def Task.IsAdmissible (task : Task α) (w : Operator α → NNReal) (h : State α → ENNReal) :
    Prop :=
  ∀ s, h s ≤ task.optimalCost w s

/-- **For an operator with add list $A$ and delete list $D$, progression with the delete list
$D \setminus A$ is delete-first progression:**
$(s \cup A) \setminus (D \setminus A) = (s \setminus D) \cup A$.

Source: derived here. -/
theorem Operator.apply_eq_deleteFirst_sdiff (o : Operator α) (s : State α) :
    (s ∪ o.add) \ (o.del \ o.add) = (s \ o.del) ∪ o.add := by
  ext a
  by_cases ha : a ∈ o.add <;> simp [ha]

/-! ### The delete relaxation -/

/-- **The relaxation of an operator.** The same operator with an empty delete list.

Source: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides
on delete relaxation heuristics, in substance. Introduced here, as notation: this definition. -/
def Operator.relax (o : Operator α) : Operator α := { o with del := ∅ }

/-- **The delete relaxation of a task.** The task with every delete list replaced by the empty set.
A relaxed plan is a plan of the relaxed task.

Source: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides
on delete relaxation heuristics, in substance. Introduced here, as notation: this definition. -/
def Task.relax (task : Task α) : Task α := { task with ops := task.ops.map Operator.relax }

/-- **Sets closed under the operators.** A set $R$ of atoms is closed when
$\mathrm{pre}(o) \subseteq R$ implies $\mathrm{add}(o) \subseteq R$ for every operator $o$ of the
task, where $\mathrm{pre}(o)$ are its positive preconditions; negative ones are not read.

Source: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides
on delete relaxation heuristics, in substance. Introduced here, as notation: this definition. -/
def Task.IsRelaxClosed (task : Task α) (R : Finset α) : Prop :=
  ∀ o ∈ task.ops, o.prePos ⊆ R → o.add ⊆ R

/-- **Closedness of a finite set of atoms under the operators of a task is decidable,** by checking
the positive preconditions and the add list of each operator.

Source: introduced here, as notation. -/
instance Task.instDecidableIsRelaxClosed (task : Task α) (R : Finset α) :
    Decidable (task.IsRelaxClosed R) := by
  unfold Task.IsRelaxClosed; infer_instance

/-- **One round of relaxed reachability.**
$R \mapsto R \cup \bigcup \{\mathrm{add}(o) : \mathrm{pre}(o) \subseteq R\}$, over the operators of
the task, with $\mathrm{pre}(o)$ their positive preconditions; a round scans all of them. For a task
with negative preconditions a round may add atoms that no relaxed execution reaches.

Source: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides
on delete relaxation heuristics, in substance. Introduced here, as notation: this definition. -/
def Task.relaxStep (task : Task α) (R : Finset α) : Finset α :=
  R ∪ (task.ops.toFinset.filter fun o => o.prePos ⊆ R).biUnion Operator.add

/-- **The relaxed reachable set.** For finitely many atoms and a state $s$, the least closed set
containing $s$, the intersection of all of them.

Source: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides
on delete relaxation heuristics, in substance. Introduced here, as notation: this definition. -/
def Task.relaxedReachable [Fintype α] (task : Task α) (s : State α) : Finset α :=
  ((univ : Finset (Finset α)).filter fun R => s ⊆ R ∧ task.IsRelaxClosed R).inf id

variable {task : Task α}

/-- **An atom lies in one round from $R$ exactly when it lies in $R$ or is added by an operator
whose preconditions lie in $R$.**

Source: derived here. -/
theorem Task.mem_relaxStep {R : Finset α} {a : α} :
    a ∈ task.relaxStep R ↔ a ∈ R ∨ ∃ o ∈ task.ops, o.prePos ⊆ R ∧ a ∈ o.add := by
  simp [Task.relaxStep, and_assoc]

-- The relaxed reachable set contains the state and is closed.
private theorem relaxedReachable_spec [Fintype α] (s : State α) :
    s ⊆ task.relaxedReachable s ∧ task.IsRelaxClosed (task.relaxedReachable s) := by
  constructor
  · exact Finset.le_inf fun R hR => (mem_filter.1 hR).2.1
  · intro o ho hpre
    refine Finset.le_inf fun R hR => ?_
    have hRc := (mem_filter.1 hR).2
    exact hRc.2 o ho (hpre.trans (inf_le hR))

/-- **For finitely many atoms, the relaxed reachable set from $s$ lies in every closed set that
contains $s$.**

Source: derived here. -/
theorem Task.relaxedReachable_least [Fintype α] {s R : Finset α} (hs : s ⊆ R)
    (hR : task.IsRelaxClosed R) : task.relaxedReachable s ⊆ R :=
  inf_le (mem_filter.2 ⟨mem_univ _, hs, hR⟩)

/-- **For finitely many atoms, the relaxed reachable set from $s$ contains $s$.**

Source: derived here. -/
theorem Task.subset_relaxedReachable [Fintype α] (s : State α) :
    s ⊆ task.relaxedReachable s :=
  (relaxedReachable_spec s).1

/-- **For finitely many atoms, the relaxed reachable set is closed.**

Source: derived here. -/
theorem Task.isRelaxClosed_relaxedReachable [Fintype α] (s : State α) :
    task.IsRelaxClosed (task.relaxedReachable s) :=
  (relaxedReachable_spec s).2

/-! ### Relaxed reachability by rounds -/

-- One round only adds atoms.
private theorem subset_relaxStep (R : Finset α) : R ⊆ task.relaxStep R :=
  fun _ ha => Task.mem_relaxStep.2 (Or.inl ha)

-- One round from a subset of a closed set stays in it.
private theorem relaxStep_subset {T R : Finset α} (hT : T ⊆ R) (hR : task.IsRelaxClosed R) :
    task.relaxStep T ⊆ R := by
  intro a ha
  rcases Task.mem_relaxStep.1 ha with ha | ⟨o, ho, hpre, hadd⟩
  · exact hT ha
  · exact hR o ho (hpre.trans hT) hadd

-- A set unchanged by a round is closed.
private theorem isRelaxClosed_of_relaxStep_eq {T : Finset α} (h : task.relaxStep T = T) :
    task.IsRelaxClosed T := fun o ho hpre _ ha =>
  h ▸ Task.mem_relaxStep.2 (Or.inr ⟨o, ho, hpre, ha⟩)

/-- **For a STRIPS task with finitely many atoms $F$ and a state $s$, the rounds of relaxed
reachability from $s$ reach the relaxed reachable set after some $n \le |F|$ rounds, and round
$n + 1$ changes nothing.** The set is thus computed and recognized within $|F| + 1$ rounds, each
scanning all operators.

Source: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides
on delete relaxation heuristics, in substance. Derived here: this statement. -/
theorem Task.exists_iterate_relaxStep_eq [Fintype α] (s : State α) :
    ∃ n ≤ Fintype.card α, task.relaxStep^[n] s = task.relaxedReachable s ∧
      task.relaxStep (task.relaxStep^[n] s) = task.relaxStep^[n] s := by
  classical
  set f := task.relaxStep
  -- the rounds stay in the relaxed reachable set
  have hin : ∀ k, f^[k] s ⊆ task.relaxedReachable s := by
    intro k
    induction k with
    | zero => exact Task.subset_relaxedReachable s
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact relaxStep_subset ih (Task.isRelaxClosed_relaxedReachable s)
  -- some round among the first `card α + 1` changes nothing
  have hex : ∃ n ≤ Fintype.card α, f (f^[n] s) = f^[n] s := by
    by_contra hne
    push Not at hne
    have hcard : ∀ k ≤ Fintype.card α + 1, k ≤ (f^[k] s).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : f^[k] s ⊂ f^[k + 1] s := by
          rw [Function.iterate_succ_apply']
          exact (subset_relaxStep _).ssubset_of_ne (hne k (by omega)).symm
        exact (ih (by omega)).trans_lt (card_lt_card hlt)
    have := (hcard _ le_rfl).trans (card_le_univ _)
    omega
  obtain ⟨n, hn, hfix⟩ := hex
  refine ⟨n, hn, le_antisymm (hin n) ?_, hfix⟩
  have hs : s ⊆ f^[n] s := by
    clear hfix hn
    induction n with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (subset_relaxStep _)
  exact Task.relaxedReachable_least hs (isRelaxClosed_of_relaxStep_eq hfix)

/-! ### Relaxed plans -/

/-- **An execution from $s$ to $t$ followed by an execution from $t$ to $u$ is an execution from $s$
to $u$ of the concatenated plan.**

Source: derived here. -/
theorem Task.Executes.append {s t u : State α} {p q : List (Operator α)}
    (h₁ : task.Executes s p t) (h₂ : task.Executes t q u) : task.Executes s (p ++ q) u := by
  induction h₁ with
  | nil => exact h₂
  | cons hmem happ _ ih => exact Task.Executes.cons hmem happ (ih h₂)

-- A relaxed execution stays in every closed superset of its start.
private theorem subset_of_executes_relax {s t R : Finset α} {p : List (Operator α)}
    (h : task.relax.Executes s p t) (hs : s ⊆ R) (hR : task.IsRelaxClosed R) : t ⊆ R := by
  induction h with
  | nil => exact hs
  | cons hmem happ _ ih =>
    apply ih
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hmem
    intro a ha
    simp only [Operator.mem_apply, Operator.relax, notMem_empty, not_false_eq_true,
      and_true] at ha
    rcases ha with ha | ha
    · exact hs ha
    · exact hR o' ho' (happ.1.trans hs) ha

-- A relaxed execution of operators applicable at the start reaches the union of their adds.
private theorem executes_relax_filter (hpnf : task.PositiveNormalForm) (T : Finset α)
    (L : List (Operator α)) (hL : ∀ o ∈ L, o ∈ task.ops ∧ o.prePos ⊆ T) :
    ∃ U, task.relax.Executes T (L.map Operator.relax) U ∧ T ⊆ U ∧ ∀ o ∈ L, o.add ⊆ U := by
  induction L generalizing T with
  | nil => exact ⟨T, Task.Executes.nil, le_rfl, by simp⟩
  | cons o L ih =>
    have ho := hL o (List.mem_cons_self ..)
    have hstep : (Operator.relax o).apply T = T ∪ o.add := by
      simp [Operator.apply, Operator.relax]
    obtain ⟨U, hU, hTU, hadd⟩ := ih (T ∪ o.add) fun o' ho' =>
      ⟨(hL o' (List.mem_cons_of_mem _ ho')).1,
        (hL o' (List.mem_cons_of_mem _ ho')).2.trans subset_union_left⟩
    refine ⟨U, ?_, subset_union_left.trans hTU, ?_⟩
    · refine Task.Executes.cons (List.mem_map.2 ⟨o, ho.1, rfl⟩) ⟨ho.2, ?_⟩ (hstep ▸ hU)
      simp [Operator.relax, hpnf.2 o ho.1]
    · intro o' ho'
      rcases List.mem_cons.1 ho' with rfl | ho'
      · exact subset_union_right.trans hTU
      · exact hadd o' ho'

/-- **For a STRIPS task in positive normal form with finitely many atoms and a state $s$, the
relaxed task has a plan from $s$ exactly when the goal lies in the relaxed reachable set from $s$.**

Source: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides
on delete relaxation heuristics, in substance; T. Bylander, *The computational complexity of
propositional STRIPS planning*, Artificial Intelligence 69 (1994), in substance. Derived here:
this statement. -/
theorem Task.exists_isPlan_relax_iff [Fintype α] (hpnf : task.PositiveNormalForm)
    (s : State α) :
    (∃ plan, task.relax.IsPlan s plan) ↔ task.goalPos ⊆ task.relaxedReachable s := by
  constructor
  · rintro ⟨plan, t, ht, hgoal⟩
    exact hgoal.1.trans (subset_of_executes_relax ht (Task.subset_relaxedReachable s)
      (Task.isRelaxClosed_relaxedReachable s))
  · intro hgoal
    obtain ⟨n, -, hn, -⟩ := task.exists_iterate_relaxStep_eq s
    -- after the rounds `0, …, k - 1`, a relaxed execution contains the `k`-th round
    have key : ∀ k, ∃ plan T, task.relax.Executes s plan T ∧ task.relaxStep^[k] s ⊆ T := by
      intro k
      induction k with
      | zero => exact ⟨[], s, Task.Executes.nil, le_rfl⟩
      | succ k ih =>
        obtain ⟨plan, T, hT, hsub⟩ := ih
        obtain ⟨U, hU, hTU, hadd⟩ := executes_relax_filter hpnf T
          (task.ops.filter fun o => o.prePos ⊆ task.relaxStep^[k] s) fun o ho => by
            simp only [List.mem_filter, decide_eq_true_eq] at ho
            exact ⟨ho.1, ho.2.trans hsub⟩
        refine ⟨_, U, hT.append hU, ?_⟩
        rw [Function.iterate_succ_apply']
        intro a ha
        rcases Task.mem_relaxStep.1 ha with ha | ⟨o, ho, hpre, hao⟩
        · exact hTU (hsub ha)
        · exact hadd o (by simp [ho, hpre]) hao
    obtain ⟨plan, T, hT, hsub⟩ := key n
    exact ⟨plan, T, hT, (hgoal.trans (hn ▸ hsub)), by simp [Task.relax, hpnf.1]⟩

-- A plan of the task, run from a larger state, is a relaxed execution to a larger state.
private theorem exists_executes_relax (hpnf : task.PositiveNormalForm) {s s' t : State α}
    {plan : List (Operator α)} (h : task.Executes s plan s') (hst : s ⊆ t) :
    ∃ t', task.relax.Executes t (plan.map Operator.relax) t' ∧ s' ⊆ t' := by
  induction h generalizing t with
  | nil => exact ⟨t, Task.Executes.nil, hst⟩
  | @cons s₀ s₁ o p hmem happ _ ih =>
    obtain ⟨t', ht', hsub⟩ := ih (t := t ∪ o.add) (by
      intro a ha
      simp only [Operator.mem_apply] at ha
      rcases ha.1 with ha | ha
      · exact mem_union_left _ (hst ha)
      · exact mem_union_right _ ha)
    have hstep : (Operator.relax o).apply t = t ∪ o.add := by
      simp [Operator.apply, Operator.relax]
    refine ⟨t', Task.Executes.cons (List.mem_map.2 ⟨o, hmem, rfl⟩)
      ⟨happ.1.trans hst, by simp [Operator.relax, hpnf.2 o hmem]⟩ (hstep ▸ ht'), hsub⟩

/-- **For a STRIPS task in positive normal form, every plan from $s$, with each operator relaxed, is
a plan of the relaxed task from $s$.** Relaxed unsolvability therefore certifies unsolvability.

Source: M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides
on delete relaxation heuristics, in substance. Derived here: this statement. -/
theorem Task.isPlan_relax_of_isPlan (hpnf : task.PositiveNormalForm) {s : State α}
    {plan : List (Operator α)} (h : task.IsPlan s plan) :
    task.relax.IsPlan s (plan.map Operator.relax) := by
  obtain ⟨s', hs', hgoal⟩ := h
  obtain ⟨t', ht', hsub⟩ := exists_executes_relax hpnf hs' le_rfl
  exact ⟨t', ht', hgoal.1.trans hsub, by simp [Task.relax, hpnf.1]⟩

end Cslib.Planning.Strips

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningDefs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# Sussman's anomaly: a shortest plan for either goal alone blocks the other if the first is kept

Can two goals be reached one after the other, keeping the first while working on the second? In the
blocks world, a move puts a clear block, one with no block on it, on the table or on another clear
block. Along a plan that keeps a block $x$ on a block $y$ in every state, $y$ and every block below
$y$ keep their supports. In Sussman's anomaly, three blocks $A$, $B$, $C$ start with $C$ on $A$ and
$A$, $B$ on the table, and the goals are $A$ on $B$ and $B$ on $C$. The least plan that reaches both
goals has $3$ moves. Every least plan for $A$ on $B$ alone has $2$ moves and ends with $B$ on the
table, and from there no plan that keeps $A$ on $B$ puts $B$ on $C$. The least plan for $B$ on $C$
alone has $1$ move and ends with $C$ on $A$, and from there no plan that keeps $B$ on $C$ puts $A$
on $B$.

**Setting.** States, clear blocks, moves and plans are those of the blocks-world planning problem
`OptimalBlocksWorldPlanningFeasible`: a state gives each block its support, the table or a block,
and every such assignment is a state, also one that no stacks of blocks realize; a plan is a list of
states, each obtained from the previous one by a move; its number of moves is the length of the list
after the initial state. The blocks $A$, $B$, $C$ are the blocks $0$, $1$, $2$.

* `protected_column`: along a plan that keeps $x$ on $y$ in every state, $y$ and every block below
  $y$ in the first state keep their supports.
* `sussmanStart`: $C$ on $A$, and $A$, $B$ on the table.
* `sussman_both_goals`: the least plan from the start that reaches $A$ on $B$ and $B$ on $C$ has
  $3$ moves.
* `sussman_a_on_b`: every least plan for $A$ on $B$ alone has $2$ moves and ends with $A$ on $B$
  and $B$, $C$ on the table; from there no plan that keeps $A$ on $B$ puts $B$ on $C$.
* `sussman_b_on_c`: the least plan for $B$ on $C$ alone has $1$ move and ends with $B$ on $C$ and
  $C$ on $A$; from there no plan that keeps $B$ on $C$ puts $A$ on $B$.

## References

* G. J. Sussman, *A Computer Model of Skill Acquisition*, American Elsevier (1975).
* E. D. Sacerdoti, *The nonlinear nature of plans*, IJCAI 1975.
-/

@[expose] public section

namespace Cslib.Planning.SussmanAnomaly

open MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning

variable {n : ℕ}

/-! ### Protected blocks -/

-- A block that is clear in no state of a plan keeps its support.
private theorem support_eq_of_not_clear (p : List (State n)) :
    ∀ s : State n, List.IsChain Move (s :: p) → ∀ w, (∀ u ∈ s :: p, ¬ Clear u w) →
      ∀ u ∈ s :: p, u w = s w := by
  induction p with
  | nil =>
    intro s _ w _ u hu
    rw [List.mem_singleton] at hu
    rw [hu]
  | cons t p ih =>
    intro s hp w hw u hu
    rw [List.isChain_cons_cons] at hp
    obtain ⟨hmove, hrest⟩ := hp
    have hts : t w = s w := by
      obtain ⟨b, hb, h⟩ := hmove
      have hbw : w ≠ b := fun e => hw s List.mem_cons_self (e ▸ hb)
      rcases h with ⟨-, rfl⟩ | ⟨d, -, -, rfl⟩ <;> exact Function.update_of_ne hbw _ _
    rcases List.mem_cons.1 hu with rfl | hu
    · rfl
    · rw [ih t hrest w (fun v hv => hw v (List.mem_cons_of_mem _ hv)) u hu, hts]

/-- **Along a plan that keeps a block $x$ on a block $y$ in every state, where a move puts a clear
block, one with no block on it, on the table or on another clear block, $y$ and every block below
$y$ keep their supports.** For $n$ blocks, every list of states $s = s_0, s_1, \dots, s_k$, each
obtained from the previous one by a move, with $x$ on $y$ in every $s_i$, and every block $z$
reached from $y$ by following supports in $s$ ($z = y$ included), the support of $z$ is the same in
every $s_i$ as in $s$.

Source: derived here. -/
theorem protected_column (s : State n) (p : List (State n)) (hp : List.IsChain Move (s :: p))
    (x y : Fin n) (hxy : ∀ u ∈ s :: p, u x = some y) (z : Fin n)
    (hz : Relation.ReflTransGen (fun a b => s a = some b) y z) :
    ∀ u ∈ s :: p, u z = s z := by
  induction hz with
  | refl => exact support_eq_of_not_clear p s hp y fun u hu hc => hc x (hxy u hu)
  | @tail w z' _ hwz ih =>
    exact support_eq_of_not_clear p s hp z' fun u hu hc => hc w (by rw [ih u hu]; exact hwz)

/-! ### Sussman's anomaly -/

/-- **The start of Sussman's anomaly: block $C$ on block $A$, and $A$ and $B$ on the table.** The
state of the blocks $A = 0$, $B = 1$, $C = 2$ in which $C$ sits on $A$ and $A$, $B$ sit on the
table.

Source: introduced here, as notation for the start of the example of G. J. Sussman, *A Computer
Model of Skill Acquisition*, American Elsevier (1975). -/
def sussmanStart : State 3 := ![none, none, some 0]

-- No plan of one move reaches both goals.
private theorem not_both_one : ∀ u : State 3, Move sussmanStart u →
    ¬ (u 0 = some 1 ∧ u 1 = some 2) := by
  unfold Move Clear
  decide +kernel

-- No plan of two moves reaches both goals.
private theorem not_both_two : ∀ u v : State 3, Move sussmanStart u → Move u v →
    ¬ (v 0 = some 1 ∧ v 1 = some 2) := by
  unfold Move Clear
  decide +kernel

-- No plan of one move reaches A on B.
private theorem not_ab_one : ∀ u : State 3, Move sussmanStart u → u 0 ≠ some 1 := by
  unfold Move Clear
  decide +kernel

-- A plan of two moves that reaches A on B ends with B and C on the table.
private theorem ab_two : ∀ u v : State 3, Move sussmanStart u → Move u v → v 0 = some 1 →
    v = ![some 1, none, none] := by
  unfold Move Clear
  decide +kernel

-- A plan of one move that reaches B on C ends with C on A.
private theorem bc_one : ∀ u : State 3, Move sussmanStart u → u 1 = some 2 →
    u = ![none, some 2, some 0] := by
  unfold Move Clear
  decide +kernel

/-- **From $C$ on $A$, with $A$ and $B$ on the table, where a move puts a clear block, one with no
block on it, on the table or on another clear block, the least plan that reaches both $A$ on $B$ and
$B$ on $C$ has $3$ moves.** Some list of $3$ states, each obtained from the previous one by a move,
leads from the start to a state with $A$ on $B$ and $B$ on $C$, and no shorter list does.

Source: in substance, G. J. Sussman, *A Computer Model of Skill Acquisition*, American Elsevier
(1975); derived here: this statement. -/
theorem sussman_both_goals :
    IsLeast {k | ∃ p : List (State 3), p.length = k ∧ List.IsChain Move (sussmanStart :: p) ∧
      (sussmanStart :: p).getLast (List.cons_ne_nil _ _) 0 = some 1 ∧
      (sussmanStart :: p).getLast (List.cons_ne_nil _ _) 1 = some 2} 3 := by
  refine ⟨⟨[![none, none, none], ![none, some 2, none], ![some 1, some 2, none]], rfl, ?_, rfl,
    rfl⟩, ?_⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    unfold Move Clear
    decide +kernel
  · rintro k ⟨p, rfl, hc, h0, h1⟩
    rcases p with _ | ⟨u, _ | ⟨v, _ | ⟨w, q⟩⟩⟩
    · simp [sussmanStart] at h0
    · rw [List.isChain_cons_cons] at hc
      exact absurd ⟨h0, h1⟩ (not_both_one u hc.1)
    · rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc
      exact absurd ⟨h0, h1⟩ (not_both_two u v hc.1 hc.2.1)
    · simp

/-- **From $C$ on $A$, with $A$ and $B$ on the table, where a move puts a clear block, one with no
block on it, on the table or on another clear block, every least plan for $A$ on $B$ alone has $2$
moves and ends with $B$ and $C$ on the table, and from there no plan that keeps $A$ on $B$ in every
state puts $B$ on $C$.** With $A = 0$, $B = 1$, $C = 2$:

1. the least plans from the start to a state with $A$ on $B$ have $2$ moves;
2. every plan of $2$ moves that reaches $A$ on $B$ ends in the state with $A$ on $B$ and $B$, $C$ on
   the table;
3. from there, no plan that keeps $A$ on $B$ in every state reaches $B$ on $C$.

Source: in substance, G. J. Sussman, *A Computer Model of Skill Acquisition*, American Elsevier
(1975); derived here: this statement. -/
theorem sussman_a_on_b :
    IsLeast {k | ∃ p : List (State 3), p.length = k ∧ List.IsChain Move (sussmanStart :: p) ∧
      (sussmanStart :: p).getLast (List.cons_ne_nil _ _) 0 = some 1} 2 ∧
    (∀ p : List (State 3), List.IsChain Move (sussmanStart :: p) →
      (sussmanStart :: p).getLast (List.cons_ne_nil _ _) 0 = some 1 → p.length = 2 →
      (sussmanStart :: p).getLast (List.cons_ne_nil _ _) = ![some 1, none, none]) ∧
    ∀ q : List (State 3), List.IsChain Move (![some 1, none, none] :: q) →
      (∀ u ∈ ![some 1, none, none] :: q, u 0 = some 1) →
      ∀ u ∈ ![some 1, none, none] :: q, u 1 ≠ some 2 := by
  refine ⟨⟨⟨[![none, none, none], ![some 1, none, none]], rfl, ?_, rfl⟩, ?_⟩, ?_, ?_⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    unfold Move Clear
    decide +kernel
  · rintro k ⟨p, rfl, hc, h0⟩
    rcases p with _ | ⟨u, _ | ⟨v, q⟩⟩
    · simp [sussmanStart] at h0
    · rw [List.isChain_cons_cons] at hc
      exact absurd h0 (not_ab_one u hc.1)
    · simp
  · intro p hc h0 hl
    rcases p with _ | ⟨u, _ | ⟨v, _ | ⟨w, q⟩⟩⟩
    · simp at hl
    · simp at hl
    · rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc
      exact ab_two u v hc.1 hc.2.1 h0
    · simp at hl
  · intro q hc hq u hu
    rw [protected_column _ q hc 0 1 hq 1 Relation.ReflTransGen.refl u hu]
    simp

/-- **From $C$ on $A$, with $A$ and $B$ on the table, where a move puts a clear block, one with no
block on it, on the table or on another clear block, the least plan for $B$ on $C$ alone has $1$
move and ends with $B$ on $C$ and $C$ on $A$, and from there no plan that keeps $B$ on $C$ in every
state puts $A$ on $B$.** With $A = 0$, $B = 1$, $C = 2$:

1. the least plans from the start to a state with $B$ on $C$ have $1$ move;
2. every plan of $1$ move that reaches $B$ on $C$ ends in the state with $B$ on $C$, $C$ on $A$ and
   $A$ on the table;
3. from there, no plan that keeps $B$ on $C$ in every state reaches $A$ on $B$.

Source: in substance, G. J. Sussman, *A Computer Model of Skill Acquisition*, American Elsevier
(1975); derived here: this statement. -/
theorem sussman_b_on_c :
    IsLeast {k | ∃ p : List (State 3), p.length = k ∧ List.IsChain Move (sussmanStart :: p) ∧
      (sussmanStart :: p).getLast (List.cons_ne_nil _ _) 1 = some 2} 1 ∧
    (∀ p : List (State 3), List.IsChain Move (sussmanStart :: p) →
      (sussmanStart :: p).getLast (List.cons_ne_nil _ _) 1 = some 2 → p.length = 1 →
      (sussmanStart :: p).getLast (List.cons_ne_nil _ _) = ![none, some 2, some 0]) ∧
    ∀ q : List (State 3), List.IsChain Move (![none, some 2, some 0] :: q) →
      (∀ u ∈ ![none, some 2, some 0] :: q, u 1 = some 2) →
      ∀ u ∈ ![none, some 2, some 0] :: q, u 0 ≠ some 1 := by
  refine ⟨⟨⟨[![none, some 2, some 0]], rfl, ?_, rfl⟩, ?_⟩, ?_, ?_⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    unfold Move Clear
    decide +kernel
  · rintro k ⟨p, rfl, hc, h0⟩
    rcases p with _ | ⟨u, q⟩
    · simp [sussmanStart] at h0
    · simp
  · intro p hc h0 hl
    rcases p with _ | ⟨u, _ | ⟨v, q⟩⟩
    · simp at hl
    · rw [List.isChain_cons_cons] at hc
      exact bc_one u hc.1 h0
    · simp at hl
  · intro q hc hq u hu
    rw [protected_column _ q hc 1 2 hq 0 (Relation.ReflTransGen.single rfl) u hu]
    simp

end Cslib.Planning.SussmanAnomaly

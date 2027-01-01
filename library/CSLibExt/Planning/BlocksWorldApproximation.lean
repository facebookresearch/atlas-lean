/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningDefs
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Data.Set.Card

/-!
# Blocks world: bounds on plan length and reversal of a tower

How far from the shortest plan is the plan that takes the misplaced blocks down and builds the goal?
In the blocks world of $n$ blocks, a state gives each block its support, the table or a block,
possibly itself in an unrestricted state. A move takes a clear block, one with no block on it, from
a block to the table, or from any support onto a different clear block. A block is misplaced, for a
goal state, when it or some block below it is not on its goal support. For any states, every plan
has at least as many moves as there are misplaced blocks. When the initial state has no cycle and
the goal state has no cycle and no two blocks on one block (in particular between configurations),
some plan has at most twice as many moves: it first puts on the table every misplaced block that
sits on a block, then puts misplaced blocks on their goal supports. Together, the least plan has
between $m$ and $2m$ moves, where $m$ is the number of misplaced blocks, and the unstack-then-build
plan is within a factor $2$ of it. The factor is approached: from a tower of $n \ge 2$ blocks to
the reversed tower the least plan has $n$ moves, while some plan first makes $n - 1$ moves to the
table and then $n - 1$ moves to goal supports, for $2n - 2$ moves in total.

**Setting.** States, clear blocks, moves and plans are those of the blocks-world planning problem: a
plan is a list of states, each obtained from the previous one by a move, and its number of moves is
the length of the list after the initial state.

* `Misplaced`: a block is misplaced when it or some block below it is not on its goal support.
* `misplaced_le_length`: for any states, every plan has at least as many moves as there are
  misplaced blocks.
* `exists_plan_le_two_mul`: when the initial state has no cycle and the goal has no cycle and no
  two blocks on one block, some plan has at most twice as many moves as there are misplaced blocks.
* `exists_unstack_build`: when the initial state has no cycle and the goal has no cycle and no two
  blocks on one block, some plan first puts blocks on the table, as many moves as misplaced blocks
  that sit on a block, then puts blocks on their goal supports, as many moves as misplaced blocks
  whose goal support is a block.
* `tower`, `reversedTower`: the towers of $n$ blocks in increasing and in decreasing order from
  bottom to top, empty for $n = 0$.
* `towers_acyclic`: for every $n$, neither tower has a cycle, and no two blocks sit on one block in
  the reversed tower, the tower in decreasing order.
* `reversed_tower`: for $n \ge 2$ blocks, the least plan from the tower to the reversed tower has
  $n$ moves, and some plan first makes $n - 1$ moves to the table and then $n - 1$ moves to goal
  supports, for $2n - 2$ moves in total.

## References

* N. Gupta and D. S. Nau, *On the complexity of blocks-world planning*, Artificial Intelligence
  56 (1992).
* J. Slaney and S. Thiébaux, *Blocks World revisited*, Artificial Intelligence 125 (2001).
-/

@[expose] public section

namespace Cslib.Planning.BlocksWorldApproximation

open MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning

/-- **A block is misplaced when it, or some block below it, is not on its goal support.** For states
$s$ and $g$ of $n$ blocks, where $s(b)$ is the support of block $b$, the table or a block, the block
$b$ is misplaced when some block $x$ among $b$ and the blocks below it in $s$ (reached from $b$ by
following supports) has $s(x) \ne g(x)$. A block that is not misplaced is in its final position.

Source: the negation of a block in its final position, in N. Gupta and D. S. Nau, *On the complexity
of blocks-world planning*, Artificial Intelligence 56 (1992). -/
def Misplaced {n : ℕ} (s g : State n) (b : Fin n) : Prop :=
  ∃ x, Relation.ReflTransGen (fun y z => s y = some z) b x ∧ s x ≠ g x

variable {n : ℕ}

/-! ### The lower bound -/

-- Along a plan, the blocks that never change their support, and the blocks that are clear in some
-- state of the plan.
private theorem exists_changed (p : List (State n)) :
    ∀ s : State n, List.IsChain Move (s :: p) →
      ∃ C : Finset (Fin n), C.card ≤ p.length ∧ (∀ b ∉ C, ∀ t ∈ s :: p, t b = s b) ∧
        ∀ z ∈ C, ∃ u ∈ s :: p, Clear u z := by
  induction p with
  | nil =>
    intro s _
    refine ⟨∅, by simp, fun b _ t ht => ?_, fun z hz => by simp at hz⟩
    rw [List.mem_singleton] at ht
    rw [ht]
  | cons t p ih =>
    intro s hp
    rw [List.isChain_cons_cons] at hp
    obtain ⟨hmove, hrest⟩ := hp
    obtain ⟨C, hC, hsame, hclear⟩ := ih t hrest
    obtain ⟨b, hb, ht⟩ : ∃ b, Clear s b ∧ ∀ y, y ≠ b → t y = s y := by
      obtain ⟨b, hb, h⟩ := hmove
      refine ⟨b, hb, fun y hy => ?_⟩
      rcases h with ⟨-, rfl⟩ | ⟨d, -, -, rfl⟩ <;> exact Function.update_of_ne hy _ _
    refine ⟨insert b C, ?_, fun y hy u hu => ?_, fun z hz => ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by simp [hC])
    · rw [Finset.mem_insert, not_or] at hy
      rcases List.mem_cons.1 hu with rfl | hu
      · rfl
      · rw [hsame y hy.2 u hu, ht y hy.1]
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨s, List.mem_cons_self, hb⟩
      · obtain ⟨u, hu, hcu⟩ := hclear z hz
        exact ⟨u, List.mem_cons_of_mem _ hu, hcu⟩

/-- **Every plan from a state $s$ to a state $g$ has at least as many moves as there are misplaced
blocks, a block being misplaced when it, or some block below it, is not on its goal support.** For
all states $s$ and $g$ of $n$ blocks, and every list of states $s = s_0, s_1, \dots, s_k = g$ in
which each state is obtained from the previous one by a move, the number of misplaced blocks is at
most $k$.

Source: in substance, N. Gupta and D. S. Nau, *On the complexity of blocks-world planning*,
Artificial Intelligence 56 (1992), where every block not in its final position is moved; derived
here: this statement for every pair of states. -/
theorem misplaced_le_length {n : ℕ} (s g : State n) (p : List (State n))
    (hp : List.IsChain Move (s :: p)) (hg : (s :: p).getLast (List.cons_ne_nil _ _) = g) :
    {b | Misplaced s g b}.ncard ≤ p.length := by
  obtain ⟨C, hC, hsame, hclear⟩ := exists_changed p s hp
  have hsub : {b | Misplaced s g b} ⊆ (C : Set (Fin n)) := by
    rintro b ⟨x, hbx, hx⟩
    have hxC : x ∈ C := by
      by_contra hxC
      apply hx
      rw [← hg, hsame x hxC _ (List.getLast_mem _)]
    rw [Finset.mem_coe]
    induction hbx using Relation.ReflTransGen.head_induction_on with
    | refl => exact hxC
    | @head y z hyz _ ih =>
      by_contra hy
      obtain ⟨u, hu, hcu⟩ := hclear z ih
      exact hcu y (by rw [hsame y hy u hu]; exact hyz)
  calc {b | Misplaced s g b}.ncard ≤ (C : Set (Fin n)).ncard := Set.ncard_le_ncard hsub
    _ = C.card := Set.ncard_coe_finset C
    _ ≤ p.length := hC

/-! ### Unstacking and building -/

-- A relation in `k` steps is the initial state followed by a list of `k` states.
private theorem toList {R : State n → State n → Prop} {s t : State n} {k : ℕ}
    (h : Relation.RelatesInSteps R s t k) : ∃ p : List (State n), p.length = k ∧
      List.IsChain R (s :: p) ∧ (s :: p).getLast (List.cons_ne_nil _ _) = t := by
  obtain ⟨c, ⟨hch, hne, hhead, hlast⟩, hl⟩ := h.exists_isChainFromTo
  match c, hne, hhead, hlast, hl, hch with
  | s' :: p, _, hhead, hlast, hl, hch =>
    rw [List.head_cons] at hhead
    subst hhead
    exact ⟨p, by simpa using hl, hch, hlast⟩

-- A block that sits on a misplaced block is misplaced.
private theorem misplaced_of_sits {u g : State n} {a b : Fin n} (hab : u a = some b)
    (hb : Misplaced u g b) : Misplaced u g a := by
  obtain ⟨x, hbx, hx⟩ := hb
  exact ⟨x, Relation.ReflTransGen.head hab hbx, hx⟩

-- A block is misplaced when it is not on its goal support or sits on a misplaced block.
private theorem misplaced_iff {u g : State n} {b : Fin n} :
    Misplaced u g b ↔ u b ≠ g b ∨ ∃ d, u b = some d ∧ Misplaced u g d := by
  constructor
  · rintro ⟨x, hbx, hx⟩
    rcases Relation.ReflTransGen.cases_head hbx with rfl | ⟨d, hbd, hdx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨d, hbd, x, hdx, hx⟩
  · rintro (h | ⟨d, hbd, hd⟩)
    · exact ⟨b, Relation.ReflTransGen.refl, h⟩
    · exact misplaced_of_sits hbd hd

-- The blocks below a block other than a clear block `b` do not include `b`, and do not change
-- when only the support of `b` changes.
private theorem below_transfer {u u' : State n} {b : Fin n} (hu : ∀ y, y ≠ b → u' y = u y)
    (hc : Clear u b) {a x : Fin n} (ha : a ≠ b)
    (h : Relation.ReflTransGen (fun y z => u y = some z) a x) :
    x ≠ b ∧ Relation.ReflTransGen (fun y z => u' y = some z) a x := by
  induction h with
  | refl => exact ⟨ha, Relation.ReflTransGen.refl⟩
  | @tail y z _ hyz ih =>
    refine ⟨fun hz => hc y (hz ▸ hyz), Relation.ReflTransGen.tail ih.2 ?_⟩
    rw [hu y ih.1]
    exact hyz

-- Changing only the support of a block that is clear before and after keeps the status of every
-- other block.
private theorem misplaced_congr {u u' g : State n} {b : Fin n} (hu : ∀ y, y ≠ b → u' y = u y)
    (hc : Clear u b) (hc' : Clear u' b) {a : Fin n} (ha : a ≠ b) :
    Misplaced u' g a ↔ Misplaced u g a := by
  constructor
  · rintro ⟨x, hax, hx⟩
    obtain ⟨hxb, hax'⟩ := below_transfer (fun y hy => (hu y hy).symm) hc' ha hax
    exact ⟨x, hax', by rw [← hu x hxb]; exact hx⟩
  · rintro ⟨x, hax, hx⟩
    obtain ⟨hxb, hax'⟩ := below_transfer hu hc ha hax
    exact ⟨x, hax', by rw [hu x hxb]; exact hx⟩

-- First part: move every misplaced block that sits on a block to the table.
private theorem phase_one (g : State n) :
    ∀ (k : ℕ) (u : State n), (∀ b, ¬ Relation.TransGen (fun x y => u x = some y) b b) →
      {b | Misplaced u g b ∧ u b ≠ none}.ncard = k →
      ∃ v, Relation.RelatesInSteps (fun u w => Move u w ∧ ∃ b, w = Function.update u b none) u v
          k ∧
        (∀ b, Misplaced v g b → v b = none) ∧
        {b | Misplaced v g b ∧ g b ≠ none} = {b | Misplaced u g b ∧ g b ≠ none} := by
  intro k
  induction k with
  | zero =>
    intro u _ hk
    rw [Set.ncard_eq_zero] at hk
    refine ⟨u, Relation.RelatesInSteps.refl u, fun b hb => ?_, rfl⟩
    by_contra h
    exact (Set.eq_empty_iff_forall_notMem.1 hk) b ⟨hb, h⟩
  | succ k ih =>
    intro u hu hk
    have hne : {b | Misplaced u g b ∧ u b ≠ none}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    let r : Fin n → Fin n → Prop := fun a b => Relation.TransGen (fun x y => u x = some y) a b
    have : IsTrans (Fin n) r := ⟨fun _ _ _ => Relation.TransGen.trans⟩
    have : Std.Irrefl r := ⟨hu⟩
    obtain ⟨b, hbS, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min _ hne
    have hcb : Clear u b := fun a hab =>
      hmin a ⟨misplaced_of_sits hab hbS.1, by rw [hab]; simp⟩ (Relation.TransGen.single hab)
    set u' := Function.update u b none with hu'
    have hsame : ∀ y, y ≠ b → u' y = u y := fun y hy => Function.update_of_ne hy _ _
    have hcb' : Clear u' b := fun y hy => by
      by_cases hyb : y = b
      · subst hyb
        simp [u'] at hy
      · rw [hsame y hyb] at hy
        exact hcb y hy
    have hu'b : u' b = none := Function.update_self _ _ _
    have hstat : ∀ a, Misplaced u' g a ↔ if a = b then g b ≠ none else Misplaced u g a := by
      intro a
      split_ifs with hab
      · subst hab
        rw [misplaced_iff, hu'b]
        simp [eq_comm]
      · exact misplaced_congr hsame hcb hcb' hab
    have key : ∀ y z, u' y = some z → u y = some z := fun y z hyz => by
      by_cases hyb : y = b
      · subst hyb
        rw [hu'b] at hyz
        simp at hyz
      · rwa [hsame y hyb] at hyz
    have hacyc : ∀ c, ¬ Relation.TransGen (fun x y => u' x = some y) c c := fun c hc =>
      hu c (Relation.TransGen.mono key c c hc)
    have hS : {a | Misplaced u' g a ∧ u' a ≠ none} = {a | Misplaced u g a ∧ u a ≠ none} \ {b} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hab : a = b
      · subst hab
        simp [hu'b]
      · rw [hstat a, ite_eq_right hab, hsame a hab]
        tauto
    obtain ⟨v, hreach, hv, hinv⟩ := ih u' hacyc (by
      rw [hS, Set.ncard_sdiff_singleton_of_mem hbS, hk]
      rfl)
    refine ⟨v, hreach.head u u' v k ⟨⟨b, hcb, Or.inl ⟨hbS.2, rfl⟩⟩, b, rfl⟩, hv, ?_⟩
    rw [hinv]
    ext a
    simp only [Set.mem_ofPred_eq]
    rw [hstat a]
    split_ifs with hab
    · subst hab
      simp [hbS.1]
    · rfl

-- Second part: with every misplaced block on the table, put the misplaced blocks on their goal
-- supports.
private theorem phase_two (g : State n)
    (hg : ∀ b, ¬ Relation.TransGen (fun x y => g x = some y) b b)
    (hgi : ∀ a b d, g a = some d → g b = some d → a = b) :
    ∀ (k : ℕ) (u : State n), (∀ b, Misplaced u g b → u b = none) →
      {b | Misplaced u g b}.ncard = k →
      Relation.RelatesInSteps (fun u w => Move u w ∧ ∃ b, w = Function.update u b (g b)) u g
        k := by
  intro k
  induction k with
  | zero =>
    intro u _ hk
    rw [Set.ncard_eq_zero] at hk
    have : u = g := by
      funext x
      by_contra h
      exact (Set.eq_empty_iff_forall_notMem.1 hk) x ⟨x, Relation.ReflTransGen.refl, h⟩
    subst this
    exact Relation.RelatesInSteps.refl _
  | succ k ih =>
    intro u hinv hk
    have hne : {b | Misplaced u g b}.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    let r : Fin n → Fin n → Prop := fun a b => Relation.TransGen (fun x y => g x = some y) b a
    have : IsTrans (Fin n) r := ⟨fun _ _ _ hab hbc => Relation.TransGen.trans hbc hab⟩
    have : Std.Irrefl r := ⟨hg⟩
    obtain ⟨b, hbM, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min _ hne
    have hub : u b = none := hinv b hbM
    obtain ⟨d, hgb⟩ : ∃ d, g b = some d := by
      rcases hgb : g b with _ | d
      · exfalso
        rcases misplaced_iff.1 hbM with h | ⟨d, hd, -⟩
        · exact h (by rw [hub, hgb])
        · rw [hub] at hd
          simp at hd
      · exact ⟨d, rfl⟩
    have hdM : ¬ Misplaced u g d := fun h => hmin d h (Relation.TransGen.single hgb)
    have hdb : d ≠ b := fun e => hg b (Relation.TransGen.single (e ▸ hgb))
    have hcd : Clear u d := by
      intro a had
      by_cases haM : Misplaced u g a
      · rw [hinv a haM] at had
        simp at had
      · have hag : u a = g a := by
          by_contra h
          exact haM ⟨a, Relation.ReflTransGen.refl, h⟩
        rw [hag] at had
        have := hgi a b d had hgb
        subst this
        rw [hub] at hag
        rw [← hag] at had
        simp at had
    have hcb : Clear u b := fun a hab => by
      have := hinv a (misplaced_of_sits hab hbM)
      rw [this] at hab
      simp at hab
    set u' := Function.update u b (g b) with hu'
    have hsame : ∀ y, y ≠ b → u' y = u y := fun y hy => Function.update_of_ne hy _ _
    have hu'b : u' b = some d := by rw [hu', Function.update_self, hgb]
    have hcb' : Clear u' b := fun y hy => by
      by_cases hyb : y = b
      · subst hyb
        rw [hu'b] at hy
        exact hdb (Option.some_injective _ hy)
      · rw [hsame y hyb] at hy
        exact hcb y hy
    have hbM' : ¬ Misplaced u' g b := by
      rw [misplaced_iff, hu'b, hgb]
      rintro (h | ⟨d', hd', hd'M⟩)
      · exact h rfl
      · obtain rfl := Option.some_injective _ hd'
        exact hdM ((misplaced_congr hsame hcb hcb' hdb).1 hd'M)
    have hM : {a | Misplaced u' g a} = {a | Misplaced u g a} \ {b} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hab : a = b
      · subst hab
        simp [hbM']
      · rw [misplaced_congr hsame hcb hcb' hab]
        tauto
    have hinv' : ∀ a, Misplaced u' g a → u' a = none := fun a ha => by
      have hab : a ≠ b := fun e => hbM' (e ▸ ha)
      rw [hsame a hab]
      exact hinv a ((misplaced_congr hsame hcb hcb' hab).1 ha)
    have hreach := ih u' hinv' (by rw [hM, Set.ncard_sdiff_singleton_of_mem hbM, hk]; rfl)
    exact hreach.head u u' g k ⟨⟨b, hcb, Or.inr ⟨d, hdb, hcd, by rw [hu', hgb]⟩⟩, b, rfl⟩

-- Both parts together.
private theorem unstack_build (s g : State n)
    (hs : ∀ b, ¬ Relation.TransGen (fun x y => s x = some y) b b)
    (hg : ∀ b, ¬ Relation.TransGen (fun x y => g x = some y) b b)
    (hgi : ∀ a b d, g a = some d → g b = some d → a = b) :
    ∃ v, Relation.RelatesInSteps (fun u w => Move u w ∧ ∃ b, w = Function.update u b none) s v
        {b | Misplaced s g b ∧ s b ≠ none}.ncard ∧
      Relation.RelatesInSteps (fun u w => Move u w ∧ ∃ b, w = Function.update u b (g b)) v g
        {b | Misplaced s g b ∧ g b ≠ none}.ncard := by
  obtain ⟨v, hreach, hv, hinv⟩ := phase_one g _ s hs rfl
  refine ⟨v, hreach, phase_two g hg hgi _ v hv ?_⟩
  rw [← hinv]
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq, iff_self_and]
  intro hb hgb
  rcases misplaced_iff.1 hb with h | ⟨d, hd, -⟩
  · exact h (by rw [hv b hb, hgb])
  · rw [hv b hb] at hd
    simp at hd

/-- **From an initial state with no cycle to a goal state with no cycle and no two blocks on one
block, some plan has at most twice as many moves as there are misplaced blocks, a block being
misplaced when it, or some block below it, is not on its goal support.** Let $s$ and $g$ be states
of $n$ blocks such that no block is above itself in $s$ or in $g$ (no cycle of supports) and no two
blocks sit on the same block in $g$. Then some list of states $s = s_0, s_1, \dots, s_k = g$, each
obtained from the previous one by a move, has $k \le 2m$, where $m$ is the number of misplaced
blocks.

Source: in substance, N. Gupta and D. S. Nau, *On the complexity of blocks-world planning*,
Artificial Intelligence 56 (1992), and J. Slaney and S. Thiébaux, *Blocks World revisited*,
Artificial Intelligence 125 (2001); derived here: this statement. -/
theorem exists_plan_le_two_mul {n : ℕ} (s g : State n)
    (hs : ∀ b, ¬ Relation.TransGen (fun x y => s x = some y) b b)
    (hg : ∀ b, ¬ Relation.TransGen (fun x y => g x = some y) b b)
    (hgi : ∀ a b d, g a = some d → g b = some d → a = b) :
    ∃ p : List (State n), List.IsChain Move (s :: p) ∧
      (s :: p).getLast (List.cons_ne_nil _ _) = g ∧
      p.length ≤ 2 * {b | Misplaced s g b}.ncard := by
  obtain ⟨v, h₁, h₂⟩ := unstack_build s g hs hg hgi
  obtain ⟨p, hl, hc, hlast⟩ :=
    toList ((h₁.map id fun _ _ h => h.1).trans (h₂.map id fun _ _ h => h.1))
  refine ⟨p, hc, hlast, ?_⟩
  rw [hl]
  have e₁ : {b | Misplaced s g b ∧ s b ≠ none}.ncard ≤ {b | Misplaced s g b}.ncard :=
    Set.ncard_le_ncard fun b hb => hb.1
  have e₂ : {b | Misplaced s g b ∧ g b ≠ none}.ncard ≤ {b | Misplaced s g b}.ncard :=
    Set.ncard_le_ncard fun b hb => hb.1
  omega

/-- **From an initial state with no cycle to a goal state with no cycle and no two blocks on one
block, some plan first puts blocks on the table, as many moves as misplaced blocks that sit on a
block, then puts blocks on their goal supports, as many moves as misplaced blocks whose goal support
is a block, a block being misplaced when it, or some block below it, is not on its goal support.**
Let $s$ and $g$ be states of $n$ blocks such that no block is above itself in $s$ or in $g$ (no
cycle of supports) and no two blocks sit on the same block in $g$. Then there are a state $v$ and
lists of states $s = s_0, s_1, \dots, s_k = v$ and $v = v_0, v_1, \dots, v_l = g$ such that:

1. each $s_{i+1}$ is obtained from $s_i$ by a move that puts some block on the table;
2. each $v_{i+1}$ is obtained from $v_i$ by a move that puts some block $b$ on its goal support
   $g(b)$;
3. $k$ is the number of misplaced blocks that sit on a block in $s$, and $l$ the number of misplaced
   blocks whose goal support $g(b)$ is a block.

Source: the plan of the unstack-then-build algorithm, in substance in J. Slaney and S. Thiébaux,
*Blocks World revisited*, Artificial Intelligence 125 (2001); derived here: this statement. -/
theorem exists_unstack_build {n : ℕ} (s g : State n)
    (hs : ∀ b, ¬ Relation.TransGen (fun x y => s x = some y) b b)
    (hg : ∀ b, ¬ Relation.TransGen (fun x y => g x = some y) b b)
    (hgi : ∀ a b d, g a = some d → g b = some d → a = b) :
    ∃ v p₁ p₂,
      List.IsChain (fun u w => Move u w ∧ ∃ b, w = Function.update u b none) (s :: p₁) ∧
      (s :: p₁).getLast (List.cons_ne_nil _ _) = v ∧
      List.IsChain (fun u w => Move u w ∧ ∃ b, w = Function.update u b (g b)) (v :: p₂) ∧
      (v :: p₂).getLast (List.cons_ne_nil _ _) = g ∧
      p₁.length = {b | Misplaced s g b ∧ s b ≠ none}.ncard ∧
      p₂.length = {b | Misplaced s g b ∧ g b ≠ none}.ncard := by
  obtain ⟨v, h₁, h₂⟩ := unstack_build s g hs hg hgi
  obtain ⟨p₁, hl₁, hc₁, hlast₁⟩ := toList h₁
  obtain ⟨p₂, hl₂, hc₂, hlast₂⟩ := toList h₂
  exact ⟨v, p₁, p₂, hc₁, hlast₁, hc₂, hlast₂, hl₁, hl₂⟩

/-- **The tower of $n$ blocks in increasing order from bottom to top, empty for $n = 0$.** For a
natural number $n$, the state of $n$ blocks in which block $0$ sits on the table and block $k + 1$
sits on block $k$ for $k + 1 < n$; for $n = 0$ it is the state of no block.

Source: introduced here, as notation. -/
def tower (n : ℕ) : State n := fun b => if h : b.1 = 0 then none else some ⟨b.1 - 1, by omega⟩

/-- **The tower of $n$ blocks in decreasing order from bottom to top, empty for $n = 0$.** For a
natural number $n$, the state of $n$ blocks in which block $k$ sits on block $k + 1$ for $k + 1 < n$
and block $n - 1$ sits on the table; for $n = 0$ it is the state of no block.

Source: introduced here, as notation. -/
def reversedTower (n : ℕ) : State n := fun b =>
  if h : b.1 + 1 < n then some ⟨b.1 + 1, h⟩ else none

-- No cycle when every block supported by a block has a support of smaller index.
private theorem no_cycle_of_lt {f : State n} (hf : ∀ x y, f x = some y → y.1 < x.1)
    {a b : Fin n} (h : Relation.TransGen (fun x y => f x = some y) a b) : b.1 < a.1 := by
  induction h with
  | single h => exact hf _ _ h
  | tail _ h ih => exact (hf _ _ h).trans ih

-- No cycle when every block supported by a block has a support of larger index.
private theorem no_cycle_of_gt {f : State n} (hf : ∀ x y, f x = some y → x.1 < y.1)
    {a b : Fin n} (h : Relation.TransGen (fun x y => f x = some y) a b) : a.1 < b.1 := by
  induction h with
  | single h => exact hf _ _ h
  | tail _ h ih => exact ih.trans (hf _ _ h)

/-- **For every $n$, no block is above itself in the tower of $n$ blocks or in the reversed tower,
and no two blocks sit on the same block in the reversed tower.** For every natural number $n$: in
the state where block $0$ is on the table and block $k + 1$ on block $k$, and in the state where
block $k$ is on block $k + 1$ and block $n - 1$ on the table, no block is reached from itself by
following supports; and in the second state, two blocks that sit on the same block are equal.

Source: derived here. -/
theorem towers_acyclic (n : ℕ) :
    (∀ b, ¬ Relation.TransGen (fun x y => tower n x = some y) b b) ∧
      (∀ b, ¬ Relation.TransGen (fun x y => reversedTower n x = some y) b b) ∧
      ∀ a b d, reversedTower n a = some d → reversedTower n b = some d → a = b := by
  refine ⟨fun b h => Nat.lt_irrefl _ (no_cycle_of_lt (fun x y hxy => ?_) h),
    fun b h => Nat.lt_irrefl _ (no_cycle_of_gt (fun x y hxy => ?_) h), fun a b d ha hb => ?_⟩
  · revert hxy
    simp only [tower]
    split_ifs <;> simp [Fin.ext_iff]
    omega
  · revert hxy
    simp only [reversedTower]
    split_ifs <;> simp [Fin.ext_iff]
    omega
  · revert ha hb
    simp only [reversedTower]
    split_ifs <;> simp [Fin.ext_iff]
    omega

-- After `j` moves of the shortest plan: the blocks from `n - j` on are reversed, the others are in
-- the tower.
private def midway (n j : ℕ) : State n := fun b =>
  if n ≤ b.1 + j then reversedTower n b else tower n b

-- Before the first move, the tower.
private theorem midway_zero (n : ℕ) : midway n 0 = tower n := by
  funext b
  simp only [midway, add_zero]
  rw [ite_eq_right (by have := b.2; omega)]

-- After the last move, the reversed tower.
private theorem midway_self (n : ℕ) : midway n n = reversedTower n := by
  funext b
  simp only [midway]
  rw [ite_eq_left (by omega)]

-- Each move of the shortest plan takes block `n - 1 - j` to its place in the reversed tower.
private theorem move_midway {n j : ℕ} (hn : 2 ≤ n) (hj : j < n) :
    Move (midway n j) (midway n (j + 1)) := by
  let c : Fin n := ⟨n - 1 - j, by omega⟩
  have hupd : midway n (j + 1) = Function.update (midway n j) c (reversedTower n c) := by
    funext b
    by_cases hb : b = c
    · subst hb
      rw [Function.update_self]
      simp only [midway, c]
      rw [ite_eq_left (by omega)]
    · rw [Function.update_of_ne hb]
      have hb' : b.1 ≠ n - 1 - j := fun e => hb (Fin.ext e)
      simp only [midway]
      by_cases h : n ≤ b.1 + j
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
  have hclear : Clear (midway n j) c := by
    intro a ha
    simp only [midway, tower, reversedTower, c] at ha
    split_ifs at ha <;> simp [Fin.ext_iff] at ha <;> omega
  refine ⟨c, hclear, ?_⟩
  by_cases hc : c.1 + 1 < n
  · right
    refine ⟨⟨c.1 + 1, hc⟩, fun e => by simp [Fin.ext_iff] at e, ?_, ?_⟩
    · intro a ha
      simp only [midway, tower, reversedTower, c] at ha hc
      split_ifs at ha <;> simp [Fin.ext_iff] at ha <;> omega
    · rw [hupd]
      congr 1
      simp only [reversedTower]
      rw [dite_eq_left hc]
  · left
    refine ⟨?_, ?_⟩
    · simp only [midway, tower, reversedTower, c] at hc ⊢
      split_ifs <;> simp <;> omega
    · rw [hupd]
      congr 1
      simp only [reversedTower]
      rw [dite_eq_right hc]

-- The last `m` moves of the shortest plan.
private theorem reach_midway {n : ℕ} (hn : 2 ≤ n) :
    ∀ m, m ≤ n → Relation.RelatesInSteps Move (midway n (n - m)) (midway n n) m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h := move_midway hn (show n - (m + 1) < n by omega)
    rw [show n - (m + 1) + 1 = n - m by omega] at h
    exact (ih (by omega)).head _ _ _ m h

/-- **For $n \ge 2$ blocks, from the tower to the reversed tower, the least plan has $n$ moves, and
some plan first makes $n - 1$ moves to the table and then $n - 1$ moves to goal supports, for
$2n - 2$ moves in total.** For every $n \ge 2$, with the tower where block $0$ is on the table and
block $k + 1$ on block $k$, the reversed tower where block $k$ is on block $k + 1$ and block $n - 1$
on the table, and a block misplaced when it, or some block below it, is not on its support in the
reversed tower:

1. some list of states from the tower to the reversed tower, each obtained from the previous one by
   a move, has $n$ moves, and every such list has at least $n$ moves;
2. $n - 1$ misplaced blocks sit on a block in the tower, and $n - 1$ misplaced blocks have a block
   as their support in the reversed tower;
3. there are a state $v$ and lists of states $s_0, \dots, s_{n-1} = v$, from the tower, and
   $v = v_0, \dots, v_{n-1}$, to the reversed tower, in which each $s_{i+1}$ is obtained from $s_i$
   by a move that puts some block on the table, and each $v_{i+1}$ from $v_i$ by a move that puts
   some block on its support in the reversed tower.

Source: derived here. -/
theorem reversed_tower (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {k | ∃ p : List (State n), p.length = k ∧ List.IsChain Move (tower n :: p) ∧
        (tower n :: p).getLast (List.cons_ne_nil _ _) = reversedTower n} n ∧
      {b | Misplaced (tower n) (reversedTower n) b ∧ tower n b ≠ none}.ncard = n - 1 ∧
      {b | Misplaced (tower n) (reversedTower n) b ∧ reversedTower n b ≠ none}.ncard = n - 1 ∧
      ∃ v p₁ p₂,
        List.IsChain (fun u w => Move u w ∧ ∃ b, w = Function.update u b none) (tower n :: p₁) ∧
        (tower n :: p₁).getLast (List.cons_ne_nil _ _) = v ∧
        List.IsChain (fun u w => Move u w ∧ ∃ b, w = Function.update u b (reversedTower n b))
          (v :: p₂) ∧
        (v :: p₂).getLast (List.cons_ne_nil _ _) = reversedTower n ∧
        p₁.length = n - 1 ∧ p₂.length = n - 1 := by
  have hall : ∀ b, Misplaced (tower n) (reversedTower n) b := fun b =>
    ⟨b, Relation.ReflTransGen.refl, by
      simp only [tower, reversedTower]
      split_ifs <;> simp [Fin.ext_iff]
      omega⟩
  have hone : {b | Misplaced (tower n) (reversedTower n) b ∧ tower n b ≠ none}.ncard = n - 1 := by
    have : {b | Misplaced (tower n) (reversedTower n) b ∧ tower n b ≠ none} =
        ((Finset.univ.erase (⟨0, by omega⟩ : Fin n) : Finset (Fin n)) : Set (Fin n)) := by
      ext b
      simp only [Set.mem_ofPred_eq, Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff,
        Set.mem_univ, Set.mem_singleton_iff, true_and, hall, tower, Fin.ext_iff]
      split_ifs <;> simp_all
    rw [this, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have htwo :
      {b | Misplaced (tower n) (reversedTower n) b ∧ reversedTower n b ≠ none}.ncard = n - 1 := by
    have : {b | Misplaced (tower n) (reversedTower n) b ∧ reversedTower n b ≠ none} =
        ((Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n) : Finset (Fin n)) : Set (Fin n)) := by
      ext b
      simp only [Set.mem_ofPred_eq, Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff,
        Set.mem_univ, Set.mem_singleton_iff, true_and, hall, reversedTower, Fin.ext_iff]
      have := b.2
      split_ifs <;> simp_all <;> omega
    rw [this, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨hs, hg, hgi⟩ := towers_acyclic n
  obtain ⟨v, p₁, p₂, hc₁, hl₁, hc₂, hl₂, hk₁, hk₂⟩ :=
    exists_unstack_build (tower n) (reversedTower n) hs hg hgi
  refine ⟨⟨?_, ?_⟩, hone, htwo, v, p₁, p₂, hc₁, hl₁, hc₂, hl₂, hk₁.trans hone, hk₂.trans htwo⟩
  · have h := reach_midway hn n le_rfl
    rw [Nat.sub_self, midway_zero, midway_self] at h
    obtain ⟨p, hl, hc, hlast⟩ := toList h
    exact ⟨p, hl, hc, hlast⟩
  · rintro k ⟨p, rfl, hc, hlast⟩
    have h := misplaced_le_length _ _ p hc hlast
    rwa [show {b | Misplaced (tower n) (reversedTower n) b} = Set.univ from
      Set.eq_univ_of_forall hall, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at h

end Cslib.Planning.BlocksWorldApproximation

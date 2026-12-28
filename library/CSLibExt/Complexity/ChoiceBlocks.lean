/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Alternating configurations and strings of branch choices

A string supplies choices only while the current configuration has its designated polarity.
A switch suspends execution without taking the next transition. Consequently the switch can
depend on earlier choices; it need not occur at the same time along every branch.
-/

@[expose] public section

namespace Cslib.Complexity.ChoiceBlocks

/-- **One observable instruction of a binary alternating machine.**
For a configuration type $C$, a lookup either halts with a Boolean verdict or names a branch
polarity and two successor configurations. True means existential. Timeouts of the clocked
semantics reject rather than treating a nonterminal as a successful leaf.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.3, Claim 5.11, pp. 95–96, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The claim states the class equalities and leaves the proof to the reader. The binary instruction
model is defined here. -/
inductive View (C : Type) where
  | stop (verdict : Bool)
  | fork (ex : Bool) (left right : C)
private inductive Tree where | leaf (v : Bool) | fork (ex : Bool) (l r : Tree)
private def expand {C} (M : C → View C) : ℕ → C → Tree
  | 0,c => match M c with | .stop b => .leaf b | .fork .. => .leaf false
  | t+1,c => match M c with
    | .stop b => .leaf b
    | .fork ex l r => .fork ex (expand M t l) (expand M t r)
private def evalT : Tree → Bool
  | .leaf v => v
  | .fork ex l r => if ex then evalT l || evalT r else evalT l && evalT r
private def height : Tree → ℕ | .leaf _ => 0 | .fork _ l r => max (height l) (height r)+1
private def cost (e : Bool) : Tree → ℕ
  | .leaf _ => 0
  | .fork p l r => (if e = p then 0 else 1) + max 1 (max (cost p l) (cost p r))
private theorem ht {C} (M : C → View C) (t c) : height (expand M t c) ≤ t := by
  induction t generalizing c with
  | zero => cases h : M c <;> simp [expand,h,height]
  | succ t ih => cases h : M c <;> simp [expand,h,height,ih]

/-- **Clocked alternating acceptance and block requirement.**
Fix a transition lookup, starting configuration, time limit and initial block polarity. The
first component is alternating acceptance (true for an accepting leaf, or/and for a choice).
The second is the maximum number of alternating choice blocks needed on any path. A nonempty
path uses one block for each maximal constant-polarity run; starting with the wrong polarity
costs one extra empty block. A branch-free computation needs none.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.3, Claim 5.11, pp. 95–96, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The claim states the class equalities and leaves the proof to the reader. The clock and
branchwise block limits are defined here. -/
@[no_expose] def outcome {C} (M : C → View C) (ex : Bool) (t : ℕ) (c : C) : Bool × ℕ :=
  let tree := expand M t c; (evalT tree,cost ex tree)

/-- **Acceptance and block count at a halting configuration.**
If the lookup at $c$ halts with verdict $b$, then for every polarity and clock the verdict of
`outcome` is $b$ and its block count is zero. -/
theorem outcome_stop {C} (M : C → View C) (ex : Bool) (t : ℕ) {c : C} {b : Bool}
    (h : M c = .stop b) : outcome M ex t c = (b, 0) := by
  cases t <;> simp [outcome, expand, h, evalT, cost]

/-- **A choice at clock zero rejects.**
If the lookup at $c$ is a choice, then at clock $0$ the verdict of `outcome` is false and its
block count is zero. -/
theorem outcome_fork_zero {C} (M : C → View C) (ex : Bool) {c : C} {p : Bool} {l r : C}
    (h : M c = .fork p l r) : outcome M ex 0 c = (false, 0) := by
  simp [outcome, expand, h, evalT, cost]

/-- **One choice step of `outcome`.**
If the lookup at $c$ is a choice of polarity $p$ with successors $l,r$, then at clock $t+1$
the verdict of `outcome` is the disjunction (if $p$ is true) or the conjunction (if $p$ is
false) of the verdicts at $l$ and $r$ with clock $t$. The block count is $0$ if $p$ equals the
current polarity and $1$ otherwise, plus the maximum of $1$ and the block counts at $l$ and $r$
with clock $t$ and current polarity $p$. -/
theorem outcome_fork_succ {C} (M : C → View C) (ex : Bool) (t : ℕ) {c : C} {p : Bool} {l r : C}
    (h : M c = .fork p l r) :
    outcome M ex (t + 1) c =
      ((if p then (outcome M p t l).1 || (outcome M p t r).1
        else (outcome M p t l).1 && (outcome M p t r).1),
       (if ex = p then 0 else 1) + max 1 (max (outcome M p t l).2 (outcome M p t r).2)) := by
  simp only [outcome, expand, h, evalT, cost]

private def quantify {A : Type} (ex : Bool) (P : A → Prop) := if ex then ∃ a, P a else ∀ a, P a
private theorem q_congr {A} (e : Bool) {P R : A → Prop} (h : ∀ a, P a ↔ R a) :
    quantify e P ↔ quantify e R := by cases e <;> simp [quantify] <;> grind
private theorem q_const {A} [Nonempty A] (e : Bool) (P : Prop) :
    quantify e (fun _ : A => P) ↔ P := by cases e <;> simp [quantify]
private theorem q_cons {m} (e : Bool) (P : Bool → (Fin m → Bool) → Prop) :
    quantify e (fun w : Fin (m+1) → Bool => P (w 0) (w ∘ Fin.succ)) ↔
      quantify e (fun b => quantify e (P b)) := by
  have tail (b : Bool) (w : Fin m → Bool) : Fin.cons b w ∘ Fin.succ = w := by funext i; simp
  cases e <;> simp only [quantify,Bool.false_eq_true,↓reduceIte]
  · exact ⟨fun h b w => by simpa [tail] using h (Fin.cons b w),fun h w => h _ _⟩
  · exact ⟨fun ⟨w,h⟩ => ⟨_,_,h⟩,fun ⟨b,w,h⟩ => ⟨Fin.cons b w,by simpa [tail]⟩⟩
private def hop (e : Bool) : (m : ℕ) → (Fin m → Bool) → Tree → Tree
  | 0,_,s => s
  | m+1,w,.fork p l r =>
    if e = p then hop e m (w ∘ Fin.succ) (if w 0 then r else l) else .fork p l r
  | _+1,_,.leaf v => .leaf v

private theorem hop_spec (e : Bool) (d T : ℕ) (P : Tree → Prop)
    (stop : ∀ s, height s ≤ T → cost (!e) s ≤ d → (P s ↔ evalT s = true))
    (m : ℕ) (s : Tree) (hm : height s ≤ m) (hs : height s ≤ T) (hd : cost e s ≤ d + 1) :
    quantify e (fun w => P (hop e m w s)) ↔ evalT s = true := by
  induction m generalizing s with
  | zero => cases s with
    | leaf v => exact (q_const ..).trans (stop _ hs (Nat.zero_le _))
    | fork p l r => simp [height] at hm
  | succ m ih => cases s with
    | leaf v => exact (q_const ..).trans (stop _ hs (Nat.zero_le _))
    | fork p l r =>
      by_cases eq : e = p
      · subst p; simp only [cost,ite_true,Nat.zero_add] at hd
        simp only [height] at hs hm
        have hl := ih l (by omega) (by omega) (by omega)
        have hr := ih r (by omega) (by omega) (by omega)
        simp only [hop,ite_true]
        rw [q_cons e (fun b tail => P (hop e m tail (if b then r else l)))]
        have hh (b : Bool) : quantify e (fun tail => P (hop e m tail (if b then r else l))) ↔
            (if b then evalT r else evalT l) = true := by cases b <;> assumption
        rw [q_congr e hh]; cases e <;> simp [quantify,evalT,Bool.forall_bool,Bool.exists_bool]
      · have opp : (!e) = p := by cases e <;> cases p <;> simp_all
        have small : cost (!e) (.fork p l r) ≤ d := by simp_all [cost]; omega
        simp only [hop,eq,ite_false]; exact (q_const ..).trans (stop _ hs small)

-- Execute one phase directly on configurations, returning unspent clock. Neither the expanded
-- tree nor a strategy table is part of this computation.
private def follow {C} (M : C → View C) (e : Bool) : (m : ℕ) → (Fin m → Bool) → ℕ → C → ℕ × C
  | 0,_,t,c => (t,c)
  | _+1,_,0,c => (0,c)
  | m+1,w,t+1,c => match M c with
    | .fork p l r => if e = p then follow M e m (w ∘ Fin.succ) t (if w 0 then r else l)
                     else (t+1,c)
    | .stop _ => (t+1,c)
private theorem follows {C} (M : C → View C) (e : Bool) (m) (row : Fin m → Bool) (t c) :
    let s := follow M e m row t c
    expand M s.1 s.2 = hop e m row (expand M t c) ∧ s.1 ≤ t := by
  induction m generalizing t c with
  | zero => simp [follow,hop]
  | succ m ih =>
    cases t with
    | zero => cases h : M c <;> simp [follow,expand,h,hop]
    | succ t => cases h : M c with
      | stop b => simp [follow,expand,h,hop]
      | fork p l r =>
        by_cases eq : e = p
        · subst p; simp only [follow,h,ite_true,expand,hop]
          cases row 0 <;> simp only [Bool.false_eq_true,↓reduceIte]
          · exact (ih (row ∘ Fin.succ) t l).imp_right Nat.le.step
          · exact (ih (row ∘ Fin.succ) t r).imp_right Nat.le.step
        · simp [follow,h,eq,expand,hop]
private def finish {C} (M : C → View C) (c : C) := match M c with | .stop b => b | .fork .. => false
private def drive {C T} (M : C → View C) :
    (d : ℕ) → Bool → (Fin d → Fin T → Bool) → ℕ → C → Bool × ℕ
  | 0,_,_,t,c => (finish M c,t)
  | d+1,e,w,t,c =>
    let s := follow M e T (w 0) t c
    drive M d (!e) (w ∘ Fin.succ) s.1 s.2
private def game {T} : (d : ℕ) → Bool → ((Fin d → Fin T → Bool) → Prop) → Prop
  | 0,_,P => P Fin.elim0
  | d+1,e,P => quantify e (fun w => game d (!e) (fun ws => P (Fin.cons w ws)))
private def gameT (T : ℕ) : ℕ → Bool → Tree → Prop
  | 0,_,.leaf b => b = true
  | 0,_,.fork .. => False
  | d+1,e,s => quantify e (fun w => gameT T d (!e) (hop e T w s))
private theorem game_ok (T d : ℕ) (e : Bool) (s : Tree) (ht : height s ≤ T) (hc : cost e s ≤ d) :
    gameT T d e s ↔ evalT s = true := by
  induction d generalizing e s with
  | zero => cases s with
    | leaf _ => rfl
    | fork p l r => simp [cost] at hc
  | succ d ih => exact hop_spec e d T _ (fun s h c => ih _ _ h c) T s ht ht hc
private theorem game_congr {T} (d : ℕ) (e : Bool) (P R : (Fin d → Fin T → Bool) → Prop)
    (h : ∀ w, P w ↔ R w) : game d e P ↔ game d e R := by
  induction d generalizing e with
  | zero => exact h _
  | succ d ih => exact q_congr _ (fun w => ih _ _ _ (fun ws => h _))
private theorem sim {C} (M : C → View C) (T d : ℕ) (e : Bool) (t c) :
    game d e (fun w : Fin d → Fin T → Bool => (drive M d e w t c).1 = true) ↔
      gameT T d e (expand M t c) := by
  induction d generalizing e t c with
  | zero => cases t <;> cases h : M c <;> simp [game,drive,gameT,expand,h,finish]
  | succ d ih =>
    apply q_congr; intro row
    let s := follow M e T row t c
    have h := ih (!e) s.1 s.2
    rw [(follows M e T row t c).1] at h
    refine (game_congr d (!e) _ _ (fun w => ?_)).trans h
    simp [drive,s,Function.comp_def,Fin.cons]

/-- **Read the alternately quantified choice rows on one deterministic path.**
For $d$ rows of $T$ bits, start the machine with a $T$-transition clock. Consume bits in the
current row only while the instruction has its polarity; carry the reached configuration and
unspent clock into the next row of opposite polarity. Report acceptance only at an accepting
halt, together with the number of actual transitions taken. Unused suffix bits have no effect.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.3, Claim 5.11, pp. 95–96, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The claim states the class equalities and leaves the proof to the reader. The deterministic row
interpreter is defined here. -/
@[no_expose] def replay {C} (M : C → View C) (d T : ℕ) (e : Bool) (c : C)
    (rows : Fin d → Fin T → Bool) : Bool × ℕ :=
  let p := drive M d e rows T c; (p.1,T-p.2)

/-- **Alternating quantification over fixed-size Boolean choice rows.**
Given $d$ rows of $T$ bits and a predicate of the whole table, choose the first row existentially
if the initial flag is true and universally otherwise. Reverse polarity at every row boundary;
with no rows left, test the predicate. A later row can depend on all preceding choices.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.3, Claim 5.11, pp. 95–96, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The claim states the class equalities and leaves the proof to the reader. The fixed-width row
semantics is defined here. -/
@[no_expose] def quantified (d T : ℕ) (e : Bool) (P : (Fin d → Fin T → Bool) → Prop) := game d e P

/-- **No rows left.** With zero rows, `quantified` holds exactly when the predicate holds at
the empty table. -/
theorem quantified_zero (T : ℕ) (e : Bool) (P : (Fin 0 → Fin T → Bool) → Prop) :
    quantified 0 T e P ↔ P Fin.elim0 := Iff.rfl

/-- **An existential first row.** With $d+1$ rows and the flag true, `quantified` holds exactly
when some first row $r$ makes `quantified` hold, with $d$ rows and the flag false, for the
predicate of the remaining rows obtained by putting $r$ in front. -/
theorem quantified_succ_true (d T : ℕ) (P : (Fin (d + 1) → Fin T → Bool) → Prop) :
    quantified (d + 1) T true P ↔
      ∃ r, quantified d T false (fun ws => P (Fin.cons r ws)) := Iff.rfl

/-- **A universal first row.** With $d+1$ rows and the flag false, `quantified` holds exactly
when every first row $r$ makes `quantified` hold, with $d$ rows and the flag true, for the
predicate of the remaining rows obtained by putting $r$ in front. -/
theorem quantified_succ_false (d T : ℕ) (P : (Fin (d + 1) → Fin T → Bool) → Prop) :
    quantified (d + 1) T false P ↔
      ∀ r, quantified d T true (fun ws => P (Fin.cons r ws)) := Iff.rfl

/-- **Bounded alternation is equivalent to quantifying entire choice strings.**
Suppose the clocked machine from the given configuration needs at most $d$ polarity blocks.
For either initial polarity, its alternating verdict is true exactly when the alternating
quantifiers on $d$ rows of $T$ bits make deterministic replay accept. Halts need no padding
transitions, and a live configuration at timeout rejects.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.3, Claim 5.11, pp. 95–96, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The claim states the class equalities and leaves the proof to the reader. The fixed-budget,
two-polarity equivalence is proved here. -/
theorem blocks_correct {C} (M : C → View C) (d T : ℕ) (e : Bool) (c : C)
    (bound : (outcome M e T c).2 ≤ d) :
    quantified d T e (fun w => (replay M d T e c w).1 = true) ↔ (outcome M e T c).1 = true :=
  (sim M T d e T c).trans (game_ok T d e _ (ht M T c) bound)

-- Reverse direction: feed the chosen bits one at a time to a deterministic accumulator. The
-- read phase and verifier state are configurations; their transition directory builds no tree.
private inductive Load (S : Type) where
  | read (later remaining : ℕ) (pol : Bool) (state : S)
  | verify (pol : Bool) (state : S)
private def beginRow {S} (w : ℕ) (d : ℕ) (e : Bool) (s : S) : Load S := match d with
  | 0 => .verify (!e) s
  | d+1 => .read d w e s
private def loader {S} (w : ℕ) (feed : S → Bool → S) (delta : S → Bool ⊕ S) : Load S → View (Load S)
  | .read d 0 e s => .fork e (beginRow w d (!e) (feed s false)) (beginRow w d (!e) (feed s true))
  | .read d (m+1) e s => .fork e (.read d m e (feed s false)) (.read d m e (feed s true))
  | .verify e s => match delta s with
    | .inl v => .stop v
    | .inr z => .fork e (.verify e z) (.verify e z)
private def compute {S} (delta : S → Bool ⊕ S) : ℕ → S → Bool
  | 0,s => match delta s with | .inl v => v | .inr _ => false
  | h+1,s => match delta s with | .inl v => v | .inr z => compute delta h z
private def word {S} (feed : S → Bool → S) : (m : ℕ) → (Fin m → Bool) → S → S
  | 0,_,s => s
  | m+1,w,s => word feed m (w ∘ Fin.succ) (feed s (w 0))
private def table {S W} (feed : S → Bool → S) : (d : ℕ) → (Fin d → Fin W → Bool) → S → S
  | 0,_,s => s
  | d+1,ws,s => table feed d (ws ∘ Fin.succ) (word feed W (ws 0) s)
private def grow {S} (feed : S → Bool → S) (e : Bool) (K : S → Tree) : ℕ → S → Tree
  | 0,s => K s
  | m+1,s => .fork e (grow feed e K m (feed s false)) (grow feed e K m (feed s true))
private theorem grow_game {S} (feed : S → Bool → S) (e K m) (s : S) :
    evalT (grow feed e K m s) = true ↔
      quantify e (fun w => evalT (K (word feed m w s)) = true) := by
  induction m generalizing s with
  | zero => exact (q_const ..).symm
  | succ m ih =>
    simp only [word]; rw [q_cons e (fun b tail => evalT (K (word feed m tail (feed s b))) = true)]
    have eq (b : Bool) := ih (feed s b)
    rw [q_congr e (fun b => (eq b).symm)]; cases e <;>
      simp [grow,evalT,quantify,Bool.exists_bool,Bool.forall_bool]
private theorem grow_cost {S} (feed : S → Bool → S) (e K m) (s : S) {d} (hd : 0 < d)
    (endCost : ∀ z, cost e (K z) ≤ d) : cost e (grow feed e K m s) ≤ d := by
  induction m generalizing s with
  | zero => exact endCost _
  | succ m ih => simp [grow,cost,ih,show 1 ≤ d by omega]
private theorem change_cost (e : Bool) (s : Tree) : cost (!e) s ≤ cost e s + 1 := by
  cases s with
  | leaf => simp [cost]
  | fork p l r => cases e <;> cases p <;> simp [cost] <;> omega

variable {S : Type} (w : ℕ) (feed : S → Bool → S) (delta : S → Bool ⊕ S)
private theorem load_word (d : ℕ) (e : Bool) (m h : ℕ) (s : S) :
    expand (loader w feed delta) (m+1+h) (.read d m e s) = grow feed e
      (fun z => expand (loader w feed delta) h (beginRow w d (!e) z)) (m+1) s := by
  induction m generalizing s with
  | zero => rw [show 0+1+h = h+1 by omega]; rfl
  | succ m ih =>
    rw [show m+1+1+h = (m+1+h)+1 by omega]; simp only [expand,loader,grow,ih]
private theorem verify_case (e : Bool) (h : ℕ) (s : S) :
    let a := expand (loader w feed delta) h (.verify e s)
    evalT a = compute delta h s ∧ cost e a ≤ 1 := by
  induction h generalizing s with
  | zero => cases eq : delta s <;> simp [expand,loader,eq,evalT,compute,cost]
  | succ h ih => cases eq : delta s with
    | inl => simp [expand,loader,eq,evalT,compute,cost]
    | inr z => obtain ⟨a,b⟩ := ih z; simp [expand,loader,eq,evalT,compute,cost,a,b]
private theorem load_spec (d h : ℕ) (e : Bool) (s : S) :
    let a := expand (loader w feed delta) (d*(w+1)+h) (beginRow w d e s)
    (evalT a = true ↔ game d e (fun ws : Fin d → Fin (w+1) → Bool =>
      compute delta h (table feed d ws s) = true)) ∧
      cost (!e) a ≤ d+1 ∧ (0 < d → cost e a ≤ d) := by
  induction d generalizing e s with
  | zero =>
    have h₀ := verify_case w feed delta (!e) h s
    simpa [beginRow,game,table] using h₀
  | succ d ih =>
    dsimp only [beginRow]; rw [show (d+1)*(w+1)+h = w+1+(d*(w+1)+h) by ring,load_word]
    constructor
    · rw [grow_game]; apply q_congr; intro row
      refine (ih (!e) (word feed (w+1) row s)).1.trans ?_
      apply game_congr; intro ws; simp [table,Function.comp_def,Fin.cons]
    · have bd := grow_cost feed e (fun z => expand (loader w feed delta) (d*(w+1)+h)
          (beginRow w d (!e) z)) (w+1) s (d := d+1) (by omega)
          (fun z => by simpa using (ih (!e) z).2.1)
      exact ⟨(change_cost _ _).trans (Nat.succ_le_succ bd),fun _ => bd⟩

/-- **The binary-choice machine for a quantified deterministic verifier.**
Fix a bit-feed transition on accumulator states and a deterministic verifier transition that
returns either a Boolean verdict or a successor. For $d$ alternating rows each of width $w+1$,
load one bit per fork, then run the verifier with equal successors at each deterministic step.
Return the acceptance and block count at clock $d(w+1)+h$, where $h$ is its verification budget.
An unfinished verifier at the deadline rejects. State lookups, not implementation-level tape
operations of an arbitrary supplied transition, are the time units.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.3, Claim 5.11, pp. 95–96, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The claim states the class equalities and leaves the proof to the reader. The bit-loading
machine is defined here. -/
@[no_expose] def fromVerifier (d h : ℕ) (e : Bool) (s : S) : Bool × ℕ :=
  outcome (loader w feed delta) e (d*(w+1)+h) (beginRow w d e s)

/-- **Deterministically test one fully chosen row table.**
Starting at an accumulator state, feed the $d$ rows of $W$ bits in row-major order, taking the
zero-indexed bit first. From the resulting state perform up to $h$ deterministic transitions;
accept precisely when the verifier returns true before or at that deadline.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.3, Claim 5.11, pp. 95–96, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The claim states the class equalities and leaves the proof to the reader. The verifier’s
deterministic suffix is defined here. -/
@[no_expose] def testTable {d W : ℕ} (h : ℕ) (ws : Fin d → Fin W → Bool) (s : S) : Bool :=
  compute delta h (table feed d ws s)

private theorem word_eq_foldl (m : ℕ) (r : Fin m → Bool) (s : S) :
    word feed m r s = (List.ofFn r).foldl feed s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp only [word, List.ofFn_succ, List.foldl_cons, ih]; rfl

/-- **Feeding the first row.** For $d+1$ rows of $W$ bits, `testTable` at state $s$ equals
`testTable` on the remaining $d$ rows at the state obtained from $s$ by feeding the bits of the
first row in index order. -/
theorem testTable_succ {d W : ℕ} (h : ℕ) (ws : Fin (d + 1) → Fin W → Bool) (s : S) :
    testTable feed delta h ws s =
      testTable feed delta h (fun i => ws i.succ) ((List.ofFn (ws 0)).foldl feed s) := by
  simp only [testTable, table, word_eq_foldl]; rfl

/-- **The verifier halts.** With no rows left, if the verifier returns the verdict $v$ at
state $s$, then `testTable` at $s$ is $v$ for every budget. -/
theorem testTable_stop {W : ℕ} (h : ℕ) (ws : Fin 0 → Fin W → Bool) {s : S} {v : Bool}
    (hs : delta s = .inl v) : testTable feed delta h ws s = v := by
  cases h <;> simp [testTable, table, compute, hs]

/-- **The verifier times out.** With no rows left, if the verifier returns a successor at state
$s$, then `testTable` at $s$ with budget $0$ is false. -/
theorem testTable_timeout {W : ℕ} (ws : Fin 0 → Fin W → Bool) {s z : S}
    (hs : delta s = .inr z) : testTable feed delta 0 ws s = false := by
  simp [testTable, table, compute, hs]

/-- **One verifier step.** With no rows left, if the verifier returns the successor $z$ at state
$s$, then `testTable` at $s$ with budget $h+1$ equals `testTable` at $z$ with budget $h$. -/
theorem testTable_step {W : ℕ} (h : ℕ) (ws : Fin 0 → Fin W → Bool) {s z : S}
    (hs : delta s = .inr z) : testTable feed delta (h + 1) ws s = testTable feed delta h ws z := by
  simp [testTable, table, compute, hs]

/-- **Alternating bit loading realizes quantified string verification.**
For $d>0$, a deterministic verifier, and either initial polarity, the compiled binary-choice
machine agrees with alternating quantification on all $d$ rows of $w+1$ bits. At the clock
$d(w+1)+h$ the machine needs at most $d$ blocks, including its deterministic suffix. Thus
loading rows does not create an extra alternation to start verifying the chosen table.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.3, Claim 5.11, pp. 95–96, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The claim states the class equalities and leaves the proof to the reader. The
configuration-level translation and clock are proved here. -/
theorem verifier_correct (d h : ℕ) (hd : 0 < d) (e : Bool) (s : S) :
    ((fromVerifier w feed delta d h e s).1 = true ↔
      quantified d (w+1) e (fun ws => testTable feed delta h ws s = true)) ∧
      (fromVerifier w feed delta d h e s).2 ≤ d :=
  ⟨(load_spec w feed delta d h e s).1,(load_spec w feed delta d h e s).2.2 hd⟩

private def metered {C} (M : C → View C) (e : Bool) :
    (m : ℕ) → (Fin m → Bool) → ℕ → C → (ℕ × C) × ℕ
  | 0,_,t,c => ((t,c),0)
  | _+1,_,0,c => ((0,c),0)
  | m+1,w,t+1,c => match M c with
    | .fork p l r => if e = p then
                       let z := metered M e m (w ∘ Fin.succ) t (if w 0 then r else l)
                       (z.1,z.2+1)
                     else ((t+1,c),1)
    | .stop _ => ((t+1,c),1)
private theorem meter_ok {C} (M : C → View C) (e : Bool) (m) (w : Fin m → Bool) (t c) :
    let z := metered M e m w t c
    z.1 = follow M e m w t c ∧ z.1.1 ≤ t ∧ z.2 + z.1.1 ≤ t + 1 := by
  induction m generalizing t c with
  | zero => simp [metered,follow]
  | succ m ih => cases t with
    | zero => simp [metered,follow]
    | succ t => cases h : M c with
      | stop => simp [metered,follow,h]; omega
      | fork p l r =>
        by_cases eq : e = p
        · obtain ⟨ha,hb,hc⟩ := ih (w ∘ Fin.succ) t (if w 0 then r else l)
          simp only [metered,follow,h,ite_eq_left eq]; exact ⟨ha,by omega,by omega⟩
        · simp [metered,follow,h,eq]; omega
private def counted {C T} (M : C → View C) :
    (d : ℕ) → Bool → (Fin d → Fin T → Bool) → ℕ → C → (Bool × ℕ) × ℕ
  | 0,_,_,t,c => ((finish M c,t),1)
  | d+1,e,w,t,c =>
    let z := metered M e T (w 0) t c
    let g := counted M d (!e) (w ∘ Fin.succ) z.1.1 z.1.2
    (g.1,z.2+g.2)
private theorem counted_ok {C T} (M : C → View C) (d : ℕ) (e) (w : Fin d → Fin T → Bool) (t c) :
    let z := counted M d e w t c
    z.1 = drive M d e w t c ∧ z.1.2 ≤ t ∧ z.2+z.1.2 ≤ t+d+1 := by
  induction d generalizing t e c with
  | zero => simp [counted,drive]; omega
  | succ d ih =>
    obtain ⟨ha,hb,hc⟩ := meter_ok M e T (w 0) t c
    let s := (metered M e T (w 0) t c).1
    obtain ⟨a,b,costBound⟩ := ih (!e) (w ∘ Fin.succ) s.1 s.2
    simp only [counted,drive]; refine ⟨?_,?_,?_⟩
    · rw [←ha]; exact a
    · exact b.trans hb
    · dsimp only [s] at *; omega

/-- **Instrumented deterministic replay with charged configuration lookups.**
For a starting configuration and fixed table of branch bits, return the verdict and number of
transition-directory inspections, including the final halt test. A successful branch step costs
one inspection; finding a halt or a polarity mismatch can also cost one. Neither unused row
suffixes nor an expanded computation tree are scanned.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.3, Claim 5.11, pp. 95–96, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The claim states the class equalities and leaves the proof to the reader. The lookup counter is
specified here. -/
@[no_expose] def audit {C} (M : C → View C) (d T : ℕ) (e : Bool) (c : C)
    (w : Fin d → Fin T → Bool) : Bool × ℕ :=
  let z := counted M d e w T c; (z.1.1,z.2)

/-- **Each row incurs at most one non-transition lookup.**
For every table of $d$ rows and time limit $T$, counted replay returns the ordinary verdict.
If it takes $s$ actual branch transitions, it inspects the directory at most $s+d+1$ times,
including the final halt check. This is a pathwise bound even on rejecting and timed-out runs;
it does not assume a bound on the size of the unfolded branching tree.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§5.3, Claim 5.11, pp. 95–96, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The claim states the class equalities and leaves the proof to the reader. The bound on directory
inspections, including boundary lookups, is proved here. -/
theorem replay_cost {C} (M : C → View C) (d T : ℕ) (e : Bool) (c : C) (w : Fin d → Fin T → Bool) :
    (audit M d T e c w).1 = (replay M d T e c w).1 ∧
      (audit M d T e c w).2 ≤ (replay M d T e c w).2 + d + 1 := by
  obtain ⟨eq,le,bd⟩ := counted_ok M d e w T c
  dsimp only [audit,replay]; rw [←eq]; exact ⟨rfl,by omega⟩

end Cslib.Complexity.ChoiceBlocks

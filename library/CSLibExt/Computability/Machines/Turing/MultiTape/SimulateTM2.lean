/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
public import MathlibExt.Computability.TuringMachine.Composition
public import Mathlib.Data.Set.Finite.List

/-!
# A multi-tape machine simulating a multi-stack machine in small space

A multi-tape machine of CSLib's model (`Turing.MultiTapeTM`) simulates a multi-stack machine of
Mathlib's model (`Turing.FinTM2`). Each stack is kept on a group of tapes, one tape for each
possible symbol code, and the code of a stack symbol (`MetaMathlibExt.TM2Recursive.code`) is
written one-hot across the group; the heads of a group stand just above the top of its stack. A
push takes one step, a peek or a pop two, so every head stays between cell `-1` and the largest
stack height reached, and the space used is bounded by the number of tapes times that height plus
a constant. The machine first copies its input, reversed, onto the input stack of the simulated
machine, and when the simulated machine halts it outputs one bit read from the internal state.

## Main definitions

- `MetaMathlibExt.TM2MultiTape.start`: the start configuration of the multi-stack machine, with
  the input reversed on its input stack.
- `MetaMathlibExt.TM2MultiTape.sim`: the simulating multi-tape machine.

## Main results

- `MetaMathlibExt.TM2MultiTape.sim_decides_of_stackBounded`: a multi-stack machine that halts on
  every input with output bit `f x` and whose stacks stay below `H |x|` along the whole run is
  simulated by a multi-tape decider for `{x | f x = true}` in space
  `O(|x| + H |x|)`, which halts on every input.

## References

- S. Arora and B. Barak, Computational Complexity: A Modern Approach, Cambridge University Press,
  2009: the simulation is the one behind Theorem 4.14 (NP ⊆ PSPACE).
- C. H. Papadimitriou, Computational Complexity, Addison-Wesley, 1994, Theorem 7.2.
-/

public section

namespace MetaMathlibExt.TM2MultiTape

/-! ### A multi-tape machine simulating a multi-stack machine -/

section Simulation

open Turing MetaMathlibExt.TM2Recursive

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin FinTM2.kDecidableEq

variable (tm : FinTM2)

/-! ### Tapes -/

-- **Largest symbol code.** `Bm tm` is the maximum over the stacks $k$ of the length of the symbol
-- list of stack $k$, which bounds every symbol code of the machine.
def Bm : ℕ := Finset.univ.sup fun k => (symList tm k).length

-- **Tapes of the simulation.** One tape for each pair of a stack $k$ and a code $j \le$ `Bm tm`.
abbrev Tp := tm.K × Fin (Bm tm + 1)

/-- **Number of tapes.** `nT tm` is the number of tapes of the simulation of `tm`: one for each
stack $k$ of `tm` and each code $j \le$ `Bm tm`, the largest code of a stack symbol of `tm`. -/
abbrev nT : ℕ := Fintype.card (Tp tm)

private def idx : Tp tm ≃ Fin (nT tm) := Fintype.equivFin _

private theorem code_le (k : tm.K) (a : tm.Γ k) :
    MetaMathlibExt.TM2Recursive.code tm k a ≤ Bm tm := by
  classical
  unfold MetaMathlibExt.TM2Recursive.code
  refine (List.idxOf_le_length).trans ?_
  exact Finset.le_sup (f := fun k => (symList tm k).length) (Finset.mem_univ k)

open scoped Classical in
-- The statements of the program of the machine, together with all their sub-statements.
def allStmts : Finset (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  Finset.univ.biUnion fun l => TM2.stmts₁ (tm.m l)

-- **Program points.** The statements in `allStmts tm`.
abbrev Q := {q // q ∈ allStmts tm}

/-- **Programs are statements.** For every label $l$, the statement `tm.m l` lies in
`allStmts tm`. -/
private theorem m_mem (l : tm.Λ) : tm.m l ∈ allStmts tm := by
  classical
  exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, TM2.stmts₁_self⟩

private instance instInhabitedQ : Inhabited (Q tm) := ⟨⟨tm.m tm.main, m_mem tm _⟩⟩

private theorem sub_mem {q q' : TM2.Stmt tm.Γ tm.Λ tm.σ} (h : q ∈ allStmts tm)
    (h' : q' ∈ TM2.stmts₁ q) : q' ∈ allStmts tm := by
  classical
  unfold allStmts at *
  obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 h
  exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, TM2.stmts₁_trans hl h'⟩

open scoped Classical in
private def toQ (q : TM2.Stmt tm.Γ tm.Λ tm.σ) : Q tm :=
  if h : q ∈ allStmts tm then ⟨q, h⟩ else default

private theorem toQ_val {q : TM2.Stmt tm.Γ tm.Λ tm.σ} (h : q ∈ allStmts tm) :
    toQ tm q = ⟨q, h⟩ := by
  simp [toQ, h]

/-- **Control states of the simulation.** `load` copies the input onto the input stack, `run q v`
executes the statement $q$ in internal state $v$, and `back q v` completes a peek or a pop of
$q$ in internal state $v$ after the heads of its stack moved down onto the top symbol. -/
inductive Ctl (tm : FinTM2)
  /-- Copying the input. -/
  | load
  /-- Executing a statement in an internal state. -/
  | run (q : Q tm) (v : tm.σ)
  /-- Completing a peek or a pop. -/
  | back (q : Q tm) (v : tm.σ)

instance instFiniteCtl : Finite (Ctl tm) :=
  Finite.of_injective
    (fun c : Ctl tm => match c with
      | .load => (none : Option (Bool × Q tm × tm.σ))
      | .run q v => some (true, q, v)
      | .back q v => some (false, q, v))
    (by rintro (_ | ⟨q, v⟩ | ⟨q, v⟩) (_ | ⟨q', v'⟩ | ⟨q', v'⟩) h <;> simp_all)

/-- Reads a column of one-hot cells back as a code; a blank column reads as no code. -/
private def readCol (r : Fin (Bm tm + 1) → Option Bool) : Option ℕ :=
  if r 0 = none then none else some (∑ j, if r j = some true then j.val else 0)

private theorem readCol_col {c : ℕ} (hc : c ≤ Bm tm) :
    readCol tm (fun j => some (decide (j.val = c))) = some c := by
  simp only [readCol, reduceCtorEq, ite_false, Option.some.injEq, decide_eq_true_eq]
  rw [Finset.sum_eq_single ⟨c, by omega⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ c := fun h => hb (Fin.ext h)
    simp [this]
  · simp

private theorem readCol_none : readCol tm (fun _ => none) = none := by simp [readCol]

/-- A stack of codes on a tape column: cells `0, …, |l| - 1` hold the reversed list. -/
private def stTape (l : List ℕ) (j : Fin (Bm tm + 1)) (z : ℤ) : Option Bool :=
  if 0 ≤ z then (l.reverse[z.toNat]?).map fun c => decide (j.val = c) else none

private theorem stTape_nil (j : Fin (Bm tm + 1)) : stTape tm [] j = fun _ => none := by
  funext z; simp [stTape]

private theorem stTape_push (l : List ℕ) (c : ℕ) (j : Fin (Bm tm + 1)) :
    Function.update (stTape tm l j) (l.length : ℤ) (some (decide (j.val = c))) =
      stTape tm (c :: l) j := by
  funext z
  by_cases hz : z = l.length
  · subst hz; simp [stTape]
  · rw [Function.update_of_ne hz]
    unfold stTape
    split_ifs with h0
    · congr 1
      rw [List.reverse_cons, List.getElem?_append]
      split_ifs with hl
      · rfl
      · have : z.toNat ≠ l.length := by omega
        simp only [List.length_reverse] at hl
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_singleton]
        simp [show z.toNat - l.length ≠ 0 by omega]
    · rfl

private theorem stTape_pop (a : ℕ) (t : List ℕ) (j : Fin (Bm tm + 1)) :
    Function.update (stTape tm (a :: t) j) (t.length : ℤ) none = stTape tm t j := by
  funext z
  by_cases hz : z = t.length
  · subst hz; simp [stTape]
  · rw [Function.update_of_ne hz]
    unfold stTape
    split_ifs with h0
    · congr 1
      rw [List.reverse_cons, List.getElem?_append]
      split_ifs with hl
      · rfl
      · simp only [List.length_reverse] at hl
        have h1 : z.toNat - t.length ≠ 0 := by omega
        rw [List.getElem?_eq_none (l := t.reverse) (by simp; omega)]
        simp [h1]
    · rfl

private theorem stTape_top (a : ℕ) (t : List ℕ) (j : Fin (Bm tm + 1)) :
    stTape tm (a :: t) j (t.length : ℤ) = some (decide (j.val = a)) := by
  simp [stTape]

private theorem stTape_neg (l : List ℕ) (j : Fin (Bm tm + 1)) : stTape tm l j (-1) = none := by
  simp [stTape]

/-! ### The simulating machine -/

variable (ι : Bool → tm.Γ tm.k₀) (out : tm.σ → Bool)

private abbrev WOp := Option (Option ℕ) × SignType

private def nop : tm.K → WOp := fun _ => (none, 0)

private def act (st : Option (Ctl tm)) (im : SignType) (w : tm.K → WOp) (o : Option Bool) :
    Action (nT tm) Bool (Ctl tm) :=
  ⟨im, fun i => ((w ((idx tm).symm i).1).1.map
      (Option.map fun c => decide (((idx tm).symm i).2.val = c)), (w ((idx tm).symm i).1).2),
    o, st⟩

private def rd (r : Fin (nT tm) → Option Bool) (k : tm.K) : Option ℕ :=
  readCol tm fun j => r (idx tm (k, j))

private def tr (c : Ctl tm) (a : Option Bool) (r : Fin (nT tm) → Option Bool) :
    Action (nT tm) Bool (Ctl tm) :=
  match c with
  | .load =>
    match a with
    | some b => act tm (some .load) 1
        (Function.update (nop tm) tm.k₀ (some (some (code tm tm.k₀ (ι b))), 1)) none
    | none => act tm (some (.run (toQ tm (tm.m tm.main)) tm.initialState)) 0 (nop tm) none
  | .run q v =>
    match q.val with
    | .push k f q' => act tm (some (.run (toQ tm q') v)) 0
        (Function.update (nop tm) k (some (some (code tm k (f v))), 1)) none
    | .peek k _ _ => act tm (some (.back q v)) 0 (Function.update (nop tm) k (none, -1)) none
    | .pop k _ _ => act tm (some (.back q v)) 0 (Function.update (nop tm) k (none, -1)) none
    | .load g q' => act tm (some (.run (toQ tm q') (g v))) 0 (nop tm) none
    | .branch f q₁ q₂ => act tm (some (.run (toQ tm (cond (f v) q₁ q₂)) v)) 0 (nop tm) none
    | .goto f => act tm (some (.run (toQ tm (tm.m (f v))) v)) 0 (nop tm) none
    | .halt => act tm none 0 (nop tm) (some (out v))
  | .back q v =>
    match q.val with
    | .peek k f q' => act tm (some (.run (toQ tm q') (f v ((rd tm r k).bind (decode tm k))))) 0
        (Function.update (nop tm) k (none, 1)) none
    | .pop k f q' => act tm (some (.run (toQ tm q') (f v ((rd tm r k).bind (decode tm k))))) 0
        (Function.update (nop tm) k (if (rd tm r k).isSome then (some none, 0) else (none, 1)))
        none
    | _ => act tm none 0 (nop tm) none

/-- **The simulating multi-tape machine.** Started in control state `load`, it copies its input
with the symbol encoding $\iota$ onto the input stack of `tm`, simulates `tm` one statement at a
time, and when `tm` halts in internal state $v$ it outputs the bit $\mathrm{out}(v)$. -/
def sim : MultiTapeTM (nT tm) Bool (Ctl tm) := MultiTapeTM.ofTr .load (tr tm ι out)

private theorem sim_step {x : List Bool} (c : Ctl tm) (cfg : Cfg (nT tm) Bool (Ctl tm) x)
    (h : cfg.state = some c) :
    (sim tm ι out).step cfg = (tr tm ι out c cfg.inputSymbol cfg.workTapeSymbols).apply cfg := by
  rw [sim, Cslib.Turing.MultiTapeTM.step_ofTr]
  simp [Cslib.Turing.MultiTapeTM.stepWith, h]

/-! ### Configurations holding coded stacks -/

variable {x : List Bool}

private def view (st : Option (Ctl tm)) (ip : Fin (x.length + 2)) (S : tm.K → List ℕ) (d : tm.K → ℤ)
    (o : List Bool) : Cfg (nT tm) Bool (Ctl tm) x :=
  ⟨st, ip, fun i => stTape tm (S ((idx tm).symm i).1) ((idx tm).symm i).2,
    fun i => ((S ((idx tm).symm i).1).length : ℤ) + d ((idx tm).symm i).1, o⟩

private def wr (op : Option (Option ℕ)) (tape : ℤ → Option Bool) (z : ℤ) (j : Fin (Bm tm + 1)) :
    ℤ → Option Bool :=
  match op with
  | none => tape
  | some oc => Function.update tape z (oc.map fun c => decide (j.val = c))

private theorem act_apply (st : Option (Ctl tm)) (im : SignType) (w : tm.K → WOp) (o : Option Bool)
    (st₀ : Option (Ctl tm)) (ip : Fin (x.length + 2)) (S S' : tm.K → List ℕ) (d d' : tm.K → ℤ)
    (o₀ : List Bool)
    (ht : ∀ k j, wr tm (w k).1 (stTape tm (S k) j) ((S k).length + d k) j = stTape tm (S' k) j)
    (hp : ∀ k, ((S k).length : ℤ) + d k + ((w k).2 : ℤ) = (S' k).length + d' k) :
    (act tm st im w o).apply (view tm st₀ ip S d o₀) =
      view tm st (moveInputPos ip im) S' d' (o₀ ++ o.toList) := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    obtain ⟨⟨k, j⟩, rfl⟩ := (idx tm).surjective i
    have := ht k j
    simp only [Action.apply, act, view, Equiv.symm_apply_apply] at this ⊢
    cases h : (w k).1 <;> simp_all [wr]
  · funext i
    obtain ⟨⟨k, j⟩, rfl⟩ := (idx tm).surjective i
    simp only [Action.apply, act, view, Equiv.symm_apply_apply]
    exact hp k

private theorem view_symbols (st : Option (Ctl tm)) (ip : Fin (x.length + 2)) (S : tm.K → List ℕ)
    (d : tm.K → ℤ) (o : List Bool) (k : tm.K) :
    rd tm (view tm st ip S d o).workTapeSymbols k =
      readCol tm fun j => stTape tm (S k) j ((S k).length + d k) := by
  simp [rd, view, Cfg.workTapeSymbols]

private theorem rd_top (st : Option (Ctl tm)) (ip : Fin (x.length + 2)) (S : tm.K → List ℕ)
    (k : tm.K) (o : List Bool) (hS : ∀ c ∈ S k, c ≤ Bm tm) :
    rd tm (view tm st ip S (Function.update 0 k (-1)) o).workTapeSymbols k = (S k).head? := by
  rw [view_symbols]
  simp only [Function.update_self]
  cases h : S k with
  | nil => simp [stTape_neg, readCol_none]
  | cons a t =>
    have : ((a :: t).length : ℤ) + -1 = t.length := by simp
    rw [this]
    simp only [stTape_top]
    exact readCol_col tm (hS a (by simp [h]))

/-! ### Runs inside a window -/

private def Win (H : ℕ) (c : Cfg (nT tm) Bool (Ctl tm) x) : Prop :=
  ∀ i, -1 ≤ c.workTapePos i ∧ c.workTapePos i ≤ H

private def RW (H : ℕ) (c d : Cfg (nT tm) Bool (Ctl tm) x) : Prop :=
  ∃ t, (sim tm ι out).runFrom c t = d ∧ ∀ s ≤ t, Win tm H ((sim tm ι out).runFrom c s)

variable {tm ι out}

private theorem RW.refl {H : ℕ} {c : Cfg (nT tm) Bool (Ctl tm) x} (h : Win tm H c) :
    RW tm ι out H c c :=
  ⟨0, rfl, fun s hs => by rw [Nat.le_zero.1 hs]; exact h⟩

private theorem RW.trans {H : ℕ} {c d e : Cfg (nT tm) Bool (Ctl tm) x} (h₁ : RW tm ι out H c d)
    (h₂ : RW tm ι out H d e) : RW tm ι out H c e := by
  obtain ⟨t₁, rfl, w₁⟩ := h₁
  obtain ⟨t₂, rfl, w₂⟩ := h₂
  refine ⟨t₁ + t₂, Turing.MultiTapeTM.runFrom_add _ _ _, fun s hs => ?_⟩
  by_cases h : s ≤ t₁
  · exact w₁ s h
  · have := w₂ (s - t₁) (by omega)
    rwa [← Turing.MultiTapeTM.runFrom_add, Nat.add_sub_cancel' (by omega)] at this

private theorem RW.head {H : ℕ} {c d e : Cfg (nT tm) Bool (Ctl tm) x} (hc : Win tm H c)
    (h₁ : (sim tm ι out).step c = d) (h₂ : RW tm ι out H d e) : RW tm ι out H c e := by
  refine RW.trans ⟨1, ?_, fun s hs => ?_⟩ h₂
  · simpa [MultiTapeTM.runFrom] using h₁
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl
    · exact hc
    · have := h₂.choose_spec.2 0 (Nat.zero_le _)
      simpa [MultiTapeTM.runFrom, h₁] using this

variable (tm ι out)

private theorem win_view {H : ℕ} (st : Option (Ctl tm)) (ip : Fin (x.length + 2))
    (S : tm.K → List ℕ)
    (d : tm.K → ℤ) (o : List Bool) (h : ∀ k, -1 ≤ (S k).length + d k ∧ (S k).length + d k ≤ H) :
    Win tm H (view tm st ip S d o) := fun _ => h _

/-- Target of the simulation of one statement. -/
private def target (r : CodedCfg tm) (ip : Fin (x.length + 2)) (o : List Bool) :
    Cfg (nT tm) Bool (Ctl tm) x :=
  match r with
  | (some l, v', S') => view tm (some (.run (toQ tm (tm.m l)) v')) ip S' 0 o
  | (none, v', S') => view tm none ip S' 0 (o ++ [out v'])

private theorem mem_stmts₁_push {k : tm.K} {f : tm.σ → tm.Γ k} {q : TM2.Stmt tm.Γ tm.Λ tm.σ} :
    q ∈ TM2.stmts₁ (TM2.Stmt.push k f q) := by
  classical
  simp only [TM2.stmts₁]
  exact Finset.mem_insert_of_mem TM2.stmts₁_self

private theorem mem_stmts₁_peek {k : tm.K} {f : tm.σ → Option (tm.Γ k) → tm.σ}
    {q : TM2.Stmt tm.Γ tm.Λ tm.σ} : q ∈ TM2.stmts₁ (TM2.Stmt.peek k f q) := by
  classical
  simp only [TM2.stmts₁]
  exact Finset.mem_insert_of_mem TM2.stmts₁_self

private theorem mem_stmts₁_pop {k : tm.K} {f : tm.σ → Option (tm.Γ k) → tm.σ}
    {q : TM2.Stmt tm.Γ tm.Λ tm.σ} : q ∈ TM2.stmts₁ (TM2.Stmt.pop k f q) := by
  classical
  simp only [TM2.stmts₁]
  exact Finset.mem_insert_of_mem TM2.stmts₁_self

private theorem mem_stmts₁_load {g : tm.σ → tm.σ} {q : TM2.Stmt tm.Γ tm.Λ tm.σ} :
    q ∈ TM2.stmts₁ (TM2.Stmt.load g q) := by
  classical
  simp only [TM2.stmts₁]
  exact Finset.mem_insert_of_mem TM2.stmts₁_self

private theorem mem_stmts₁_branch {f : tm.σ → Bool} {q₁ q₂ : TM2.Stmt tm.Γ tm.Λ tm.σ} (b : Bool) :
    cond b q₁ q₂ ∈ TM2.stmts₁ (TM2.Stmt.branch f q₁ q₂) := by
  classical
  simp only [TM2.stmts₁]
  cases b
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self)
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self)

private theorem run_stmt (H : ℕ) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (hq : q ∈ allStmts tm) (v : tm.σ)
    (S : tm.K → List ℕ) (hS : ∀ k, ∀ c ∈ S k, c ≤ Bm tm)
    (hH : ∀ k, (S k).length + MetaMathlibExt.TM2Composition.pushes q ≤ H)
    (ip : Fin (x.length + 2)) (o : List Bool) :
    RW tm ι out H (view tm (some (.run (toQ tm q) v)) ip S 0 o)
      (target tm out (stepAuxC tm q v S) ip o) := by
  have win0 : ∀ (S : tm.K → List ℕ) st (o : List Bool), (∀ k, (S k).length ≤ H) →
      Win tm H (view tm st ip S 0 o) := fun S st o h =>
    win_view tm st ip S 0 o fun k => ⟨by simp only [Pi.zero_apply, add_zero]; omega,
      by simpa using h k⟩
  induction q generalizing v S with
  | push k f q ih =>
    have hq' := sub_mem tm hq (mem_stmts₁_push tm)
    have hS' : ∀ k', ∀ c ∈ Function.update S k (code tm k (f v) :: S k) k', c ≤ Bm tm := by
      intro k' c hc
      by_cases h : k' = k
      · subst h; simp only [Function.update_self, List.mem_cons] at hc
        rcases hc with rfl | hc
        exacts [code_le tm _ _, hS _ c hc]
      · rw [Function.update_of_ne h] at hc; exact hS k' c hc
    have hH' : ∀ k', (Function.update S k (code tm k (f v) :: S k) k').length +
        MetaMathlibExt.TM2Composition.pushes q ≤ H := by
      intro k'
      have := hH k'
      simp only [MetaMathlibExt.TM2Composition.pushes] at this
      by_cases h : k' = k
      · subst h; simp; omega
      · rw [Function.update_of_ne h]; omega
    refine RW.head (win0 S _ o fun k' => by have := hH k'; omega) ?_ (ih hq' v _ hS' hH')
    rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
    simp only [tr]
    have := act_apply tm (some (.run (toQ tm q) v)) 0
      (Function.update (nop tm) k (some (some (code tm k (f v))), 1)) none
      (some (.run ⟨_, hq⟩ v)) ip S (Function.update S k (code tm k (f v) :: S k)) 0 0 o
      (fun k' j => by
        by_cases h : k' = k
        · subst h; simp [wr, stTape_push]
        · simp [wr, nop, Function.update_of_ne h])
      (fun k' => by
        by_cases h : k' = k
        · subst h; simp
        · simp [nop, Function.update_of_ne h])
    simpa using this
  | peek k f q ih =>
    have hq' := sub_mem tm hq (mem_stmts₁_peek tm)
    have hH' : ∀ k', (S k').length + MetaMathlibExt.TM2Composition.pushes q ≤ H := fun k' => by
      simpa [MetaMathlibExt.TM2Composition.pushes] using hH k'
    have e1 : (sim tm ι out).step (view tm (some (.run (toQ tm (.peek k f q)) v)) ip S 0 o) =
        view tm (some (.back ⟨_, hq⟩ v)) ip S (Function.update 0 k (-1)) o := by
      rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
      simp only [tr]
      simpa using act_apply tm (some (.back ⟨_, hq⟩ v)) 0
        (Function.update (nop tm) k (none, -1)) none (some (.run ⟨_, hq⟩ v)) ip S S 0
        (Function.update 0 k (-1)) o
        (fun k' j => by
          by_cases h : k' = k
          · subst h; simp [wr]
          · simp [wr, nop, Function.update_of_ne h])
        (fun k' => by
          by_cases h : k' = k
          · subst h; simp
          · simp [nop, Function.update_of_ne h])
    have e2 : (sim tm ι out).step
        (view tm (some (.back ⟨_, hq⟩ v)) ip S (Function.update 0 k (-1)) o) =
        view tm (some (.run (toQ tm q) (f v (readTop tm k S)))) ip S 0 o := by
      rw [sim_step tm ι out _ _ rfl]
      simp only [tr]
      rw [rd_top tm _ ip S k o (hS k)]
      simpa [readTop] using act_apply tm (some (.run (toQ tm q) (f v (readTop tm k S)))) 0
        (Function.update (nop tm) k (none, 1)) none (some (.back ⟨_, hq⟩ v)) ip S S
        (Function.update 0 k (-1)) 0 o
        (fun k' j => by
          by_cases h : k' = k
          · subst h; simp [wr]
          · simp [wr, nop, Function.update_of_ne h])
        (fun k' => by
          by_cases h : k' = k
          · subst h; simp
          · simp [nop, Function.update_of_ne h])
    have wb : Win tm H (view tm (some (.back ⟨_, hq⟩ v)) ip S (Function.update 0 k (-1)) o) :=
      win_view tm _ ip S _ o fun k' => by
        have := hH' k'
        by_cases h : k' = k
        · subst h; simp; omega
        · simp [Function.update_of_ne h]; omega
    refine RW.head (win0 S _ o fun k' => by have := hH' k'; omega) e1 (RW.head wb e2 ?_)
    simpa [stepAuxC] using ih hq' _ S hS hH'
  | pop k f q ih =>
    have hq' := sub_mem tm hq (mem_stmts₁_pop tm)
    have hH' : ∀ k', (S k').length + MetaMathlibExt.TM2Composition.pushes q ≤ H := fun k' => by
      simpa [MetaMathlibExt.TM2Composition.pushes] using hH k'
    have e1 : (sim tm ι out).step (view tm (some (.run (toQ tm (.pop k f q)) v)) ip S 0 o) =
        view tm (some (.back ⟨_, hq⟩ v)) ip S (Function.update 0 k (-1)) o := by
      rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
      simp only [tr]
      simpa using act_apply tm (some (.back ⟨_, hq⟩ v)) 0
        (Function.update (nop tm) k (none, -1)) none (some (.run ⟨_, hq⟩ v)) ip S S 0
        (Function.update 0 k (-1)) o
        (fun k' j => by
          by_cases h : k' = k
          · subst h; simp [wr]
          · simp [wr, nop, Function.update_of_ne h])
        (fun k' => by
          by_cases h : k' = k
          · subst h; simp
          · simp [nop, Function.update_of_ne h])
    have e2 : (sim tm ι out).step
        (view tm (some (.back ⟨_, hq⟩ v)) ip S (Function.update 0 k (-1)) o) =
        view tm (some (.run (toQ tm q) (f v (readTop tm k S)))) ip
          (Function.update S k (S k).tail) 0 o := by
      rw [sim_step tm ι out _ _ rfl]
      simp only [tr]
      rw [rd_top tm _ ip S k o (hS k)]
      cases hk : S k with
      | nil =>
        have hu : Function.update S k [] = S := by rw [← hk]; exact Function.update_eq_self _ _
        simpa [readTop, hk, hu] using act_apply tm
          (some (.run (toQ tm q) (f v (readTop tm k S)))) 0
          (Function.update (nop tm) k (none, 1)) none (some (.back ⟨_, hq⟩ v)) ip S S
          (Function.update 0 k (-1)) 0 o
          (fun k' j => by
            by_cases h : k' = k
            · subst h; simp [wr]
            · simp [wr, nop, Function.update_of_ne h])
          (fun k' => by
            by_cases h : k' = k
            · subst h; simp [hk]
            · simp [nop, Function.update_of_ne h])
      | cons a t =>
        simpa [readTop, hk] using act_apply tm
          (some (.run (toQ tm q) (f v (readTop tm k S)))) 0
          (Function.update (nop tm) k (some none, 0)) none (some (.back ⟨_, hq⟩ v)) ip S
          (Function.update S k t) (Function.update 0 k (-1)) 0 o
          (fun k' j => by
            by_cases h : k' = k
            · subst h
              simp [wr, hk, stTape_pop]
            · simp [wr, nop, Function.update_of_ne h])
          (fun k' => by
            by_cases h : k' = k
            · subst h; simp [hk]
            · simp [nop, Function.update_of_ne h])
    have wb : Win tm H (view tm (some (.back ⟨_, hq⟩ v)) ip S (Function.update 0 k (-1)) o) :=
      win_view tm _ ip S _ o fun k' => by
        have := hH' k'
        by_cases h : k' = k
        · subst h; simp; omega
        · simp [Function.update_of_ne h]; omega
    have hS' : ∀ k', ∀ c ∈ Function.update S k (S k).tail k', c ≤ Bm tm := by
      intro k' c hc
      by_cases h : k' = k
      · subst h; simp only [Function.update_self] at hc; exact hS _ c (List.mem_of_mem_tail hc)
      · rw [Function.update_of_ne h] at hc; exact hS k' c hc
    have hH'' : ∀ k', (Function.update S k (S k).tail k').length +
        MetaMathlibExt.TM2Composition.pushes q ≤ H := by
      intro k'
      have := hH' k'
      by_cases h : k' = k
      · subst h; simp; omega
      · rw [Function.update_of_ne h]; omega
    refine RW.head (win0 S _ o fun k' => by have := hH' k'; omega) e1 (RW.head wb e2 ?_)
    simpa [stepAuxC] using ih hq' _ _ hS' hH''
  | load g q ih =>
    have hq' := sub_mem tm hq (mem_stmts₁_load tm)
    have hH' : ∀ k', (S k').length + MetaMathlibExt.TM2Composition.pushes q ≤ H := fun k' => by
      simpa [MetaMathlibExt.TM2Composition.pushes] using hH k'
    have e1 : (sim tm ι out).step (view tm (some (.run (toQ tm (.load g q)) v)) ip S 0 o) =
        view tm (some (.run (toQ tm q) (g v))) ip S 0 o := by
      rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
      simp only [tr]
      simpa using act_apply tm (some (.run (toQ tm q) (g v))) 0 (nop tm) none
        (some (.run ⟨_, hq⟩ v)) ip S S 0 0 o (fun k' j => by simp [wr, nop])
        (fun k' => by simp [nop])
    refine RW.head (win0 S _ o fun k' => by have := hH' k'; omega) e1 ?_
    simpa [stepAuxC] using ih hq' _ S hS hH'
  | branch f q₁ q₂ ih₁ ih₂ =>
    have e1 : (sim tm ι out).step
        (view tm (some (.run (toQ tm (.branch f q₁ q₂)) v)) ip S 0 o) =
        view tm (some (.run (toQ tm (cond (f v) q₁ q₂)) v)) ip S 0 o := by
      rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
      simp only [tr]
      simpa using act_apply tm (some (.run (toQ tm (cond (f v) q₁ q₂)) v)) 0 (nop tm) none
        (some (.run ⟨_, hq⟩ v)) ip S S 0 0 o (fun k' j => by simp [wr, nop])
        (fun k' => by simp [nop])
    refine RW.head (win0 S _ o fun k' => by
      have := hH k'; simp only [MetaMathlibExt.TM2Composition.pushes] at this; omega) e1 ?_
    have hm := sub_mem tm hq (mem_stmts₁_branch tm (f v))
    cases hf : f v
    · simp only [hf] at hm ⊢
      simpa [stepAuxC, hf] using ih₂ hm v S hS fun k' => by
        have := hH k'; simp only [MetaMathlibExt.TM2Composition.pushes] at this; omega
    · simp only [hf] at hm ⊢
      simpa [stepAuxC, hf] using ih₁ hm v S hS fun k' => by
        have := hH k'; simp only [MetaMathlibExt.TM2Composition.pushes] at this; omega
  | goto f =>
    have e1 : (sim tm ι out).step (view tm (some (.run (toQ tm (.goto f)) v)) ip S 0 o) =
        view tm (some (.run (toQ tm (tm.m (f v))) v)) ip S 0 o := by
      rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
      simp only [tr]
      simpa using act_apply tm (some (.run (toQ tm (tm.m (f v))) v)) 0 (nop tm) none
        (some (.run ⟨_, hq⟩ v)) ip S S 0 0 o (fun k' j => by simp [wr, nop])
        (fun k' => by simp [nop])
    have w := win0 S (some (.run (toQ tm (tm.m (f v))) v)) o fun k' => by
      have := hH k'; omega
    exact RW.head (win0 S _ o fun k' => by have := hH k'; omega) e1 (by
      simpa [stepAuxC, target] using RW.refl w)
  | halt =>
    have e1 : (sim tm ι out).step (view tm (some (.run (toQ tm .halt) v)) ip S 0 o) =
        view tm none ip S 0 (o ++ [out v]) := by
      rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
      simp only [tr]
      simpa using act_apply tm none 0 (nop tm) (some (out v))
        (some (.run ⟨_, hq⟩ v)) ip S S 0 0 o (fun k' j => by simp [wr, nop])
        (fun k' => by simp [nop])
    have w := win0 S none (o ++ [out v]) fun k' => by have := hH k'; omega
    exact RW.head (win0 S _ o fun k' => by have := hH k'; omega) e1 (by
      simpa [stepAuxC, target] using RW.refl w)

/-! ### Loading the input -/

private theorem init_eq : (sim tm ι out).initCfg x = view tm (some .load) 1 (fun _ => []) 0 [] := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i z; simp [view, stTape_nil, MultiTapeNTM.initCfg, Cfg.init]
  · funext i; simp [view, MultiTapeNTM.initCfg, Cfg.init]

private def gc (b : Bool) : ℕ := code tm tm.k₀ (ι b)

private theorem load_run (H : ℕ) (hH : x.length ≤ H) :
    ∀ j i (hi : i + j = x.length),
      RW tm ι out H (view tm (some .load) (⟨i + 1, by omega⟩ : Fin (x.length + 2))
          (Function.update (fun _ => []) tm.k₀ ((x.take i).map (gc tm ι)).reverse) 0 [])
        (view tm (some (.run (toQ tm (tm.m tm.main)) tm.initialState))
          (⟨x.length + 1, by omega⟩ : Fin (x.length + 2))
          (Function.update (fun _ => []) tm.k₀ (x.map (gc tm ι)).reverse) 0 []) := by
  have win : ∀ i (_ : i ≤ x.length) st (ip : Fin (x.length + 2)),
      Win tm H (view tm st ip (Function.update (fun _ => []) tm.k₀
        ((x.take i).map (gc tm ι)).reverse) 0 ([] : List Bool)) := by
    intro i hi st ip
    refine win_view tm _ _ _ _ _ fun k => ?_
    by_cases h : k = tm.k₀
    · subst h; simp; omega
    · simp [Function.update_of_ne h]
  intro j
  induction j with
  | zero =>
    intro i hi
    simp only [Nat.add_zero] at hi
    subst hi
    refine RW.head (win _ le_rfl _ _) ?_ (RW.refl (by simpa using win _ le_rfl _ _))
    rw [sim_step tm ι out _ _ rfl]
    have hin : (view tm (x := x) (some .load) ⟨x.length + 1, by omega⟩
        (Function.update (fun _ => []) tm.k₀ ((x.take x.length).map (gc tm ι)).reverse) 0
        []).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr rfl)
    rw [hin]
    simp only [tr, List.take_length]
    simpa using act_apply tm (some (.run (toQ tm (tm.m tm.main)) tm.initialState)) 0 (nop tm)
      none (some .load) ⟨x.length + 1, by omega⟩
      (Function.update (fun _ => []) tm.k₀ (x.map (gc tm ι)).reverse)
      (Function.update (fun _ => []) tm.k₀ (x.map (gc tm ι)).reverse) 0 0 []
      (fun k' j => by simp [wr, nop]) (fun k' => by simp [nop])
  | succ j ih =>
    intro i hi
    have hlt : i < x.length := by omega
    refine RW.head (win i (by omega) _ _) ?_ (ih (i + 1) (by omega))
    rw [sim_step tm ι out _ _ rfl]
    have hin : (view tm (x := x) (some .load) ⟨i + 1, by omega⟩
        (Function.update (fun _ => []) tm.k₀ ((x.take i).map (gc tm ι)).reverse) 0
        []).inputSymbol = some x[i] :=
      inputSymbolInner (cfg := view tm (x := x) (some .load)
        (⟨i + 1, by omega⟩ : Fin (x.length + 2)) _ 0 []) i
        (by simp [view]; omega) hlt
    rw [hin]
    simp only [tr]
    have hmove : moveInputPos (⟨i + 1, by omega⟩ : Fin (x.length + 2)) 1 = ⟨i + 1 + 1, by omega⟩ :=
      moveInputPos_pos_of_ne_right _ (by simp; omega)
    have htake : ((x.take (i + 1)).map (gc tm ι)).reverse =
        gc tm ι x[i] :: ((x.take i).map (gc tm ι)).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.map_append,
        List.reverse_append]
      rfl
    have := act_apply tm (some .load) 1
      (Function.update (nop tm) tm.k₀ (some (some (code tm tm.k₀ (ι x[i]))), 1)) none
      (some .load) (⟨i + 1, by omega⟩ : Fin (x.length + 2))
      (Function.update (fun _ => []) tm.k₀ ((x.take i).map (gc tm ι)).reverse)
      (Function.update (fun _ => []) tm.k₀ ((x.take (i + 1)).map (gc tm ι)).reverse) 0 0 []
      (fun k' j => by
        by_cases h : k' = tm.k₀
        · subst h
          simp only [Function.update_self, wr, Pi.zero_apply, add_zero, Option.map_some]
          rw [htake]
          exact stTape_push tm _ _ j
        · simp [wr, nop, Function.update_of_ne h])
      (fun k' => by
        by_cases h : k' = tm.k₀
        · subst h
          simp only [Function.update_self, Pi.zero_apply, add_zero]
          rw [htake]
          simp
        · simp [nop, Function.update_of_ne h])
    rw [hmove] at this
    simpa using this

/-! ### Running the machine -/

/-- **Start configuration.** `start tm ι x` has label `tm.main`, internal state
`tm.initialState`, the input $x$ encoded by `ι` and reversed on the input stack `tm.k₀`, and every
other stack empty. -/
@[expose] def start (x : List Bool) : tm.Cfg :=
  ⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ (x.map ι).reverse⟩

private theorem pushes_le (l : tm.Λ) :
    MetaMathlibExt.TM2Composition.pushes (tm.m l) ≤ MetaMathlibExt.TM2Composition.pushBound tm :=
  Finset.single_le_sum (f := fun l => MetaMathlibExt.TM2Composition.pushes (tm.m l))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)

private theorem run_steps (H : ℕ) (ip : Fin (x.length + 2)) :
    ∀ (T : ℕ) (l₀ : tm.Λ) (v₀ : tm.σ) (S₀ : ∀ k, List (tm.Γ k)) (vT : tm.σ)
      (ST : ∀ k, List (tm.Γ k)), Relevant tm S₀ →
      (flip bind tm.step)^[T] (some ⟨some l₀, v₀, S₀⟩) = some ⟨none, vT, ST⟩ →
      (∀ j c, (flip bind tm.step)^[j] (some ⟨some l₀, v₀, S₀⟩) = some c →
        ∀ k, (c.stk k).length + MetaMathlibExt.TM2Composition.pushBound tm ≤ H) →
      RW tm ι out H (view tm (some (.run (toQ tm (tm.m l₀)) v₀)) ip (encStk tm S₀) 0 [])
        (view tm none ip (encStk tm ST) 0 [out vT]) := by
  intro T
  induction T with
  | zero =>
    intro l₀ v₀ S₀ vT ST _ h _
    exact absurd (congrArg TM2.Cfg.l (Option.some.inj h)) (by simp)
  | succ T ih =>
    intro l₀ v₀ S₀ vT ST hrel h hb
    have hS : ∀ k, ∀ c ∈ encStk tm S₀ k, c ≤ Bm tm := by
      intro k c hc
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
      exact code_le tm k a
    have hH : ∀ k, (encStk tm S₀ k).length + MetaMathlibExt.TM2Composition.pushes (tm.m l₀) ≤ H :=
      fun k => by
        have := hb 0 _ rfl k
        have := pushes_le tm l₀
        simp only [encStk, List.length_map]
        simp only at *
        omega
    have r1 := run_stmt tm ι out H (tm.m l₀) (m_mem tm l₀) v₀ (encStk tm S₀) hS hH ip []
    obtain ⟨he, hrel'⟩ := stepAuxC_enc tm (tm.m l₀) (fun k =>
      (Set.subset_iUnion (fun l ↦ pushes tm k (tm.m l)) l₀).trans Set.subset_union_left) v₀ hrel
    rw [he] at r1
    rw [Function.iterate_succ_apply] at h
    have hstep : flip bind tm.step (some ⟨some l₀, v₀, S₀⟩) =
        some (TM2.stepAux (tm.m l₀) v₀ S₀ : tm.Cfg) := rfl
    rw [hstep] at h
    generalize (TM2.stepAux (tm.m l₀) v₀ S₀ : tm.Cfg) = c₁ at h r1 hrel' hstep
    obtain ⟨l₁, v₁, S₁⟩ := c₁
    cases l₁ with
    | none =>
      cases T with
      | zero =>
        simp only [Function.iterate_zero, id] at h
        obtain ⟨-, rfl, rfl⟩ := h
        simpa [target, enc] using r1
      | succ T =>
        have key : ∀ (c : tm.Cfg), c.l = none → ∀ n,
            (flip bind tm.step)^[n + 1] (some c) = none := by
          intro c hc n
          rw [Function.iterate_succ_apply]
          have : flip bind tm.step (some c) = none := by
            obtain ⟨l, v, S⟩ := c
            subst hc
            rfl
          rw [this]
          exact iterate_none tm n
        exact absurd ((key _ rfl T).symm.trans h) (by simp)
    | some l₁ =>
      refine r1.trans ?_
      simp only [target, enc]
      refine ih l₁ v₁ S₁ vT ST hrel' h fun j c hc => hb (j + 1) c ?_
      rw [Function.iterate_succ_apply, hstep]
      exact hc

/-! ### Space and time -/

private theorem space_of_win {St : Type} {k : ℕ} (M : MultiTapeTM k Bool St) (w : List Bool)
    (lo hi : ℤ)
    (h : ∀ s i, lo ≤ (M.runFrom (M.initCfg w) s).workTapePos i ∧
      (M.runFrom (M.initCfg w) s).workTapePos i ≤ hi) :
    M.RunsInSpace w (k * (hi + 1 - lo).toNat) := by
  intro p
  calc p.space ≤ ∑ _i : Fin k, (Finset.Icc lo hi).card :=
        MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath (S := fun _ => Finset.Icc lo hi)
          fun c hc i => by
            obtain ⟨n, rfl⟩ := RelSeries.mem_def.1 hc
            rw [MultiTapeTM.runPath_apply_eq_runFrom, p.head_eq]
            exact Finset.mem_Icc.2 (h _ i)
    _ = k * (hi + 1 - lo).toNat := by simp [Int.card_Icc]

private theorem relevant_start (x : List Bool) : Relevant tm (start tm ι x).stk := by
  intro k a ha
  by_cases hk : k = tm.k₀
  · exact Set.mem_union_right _ hk
  · simp [start, Function.update_of_ne hk] at ha

private theorem encStk_start (x : List Bool) :
    encStk tm (start tm ι x).stk =
      Function.update (fun _ => []) tm.k₀ (x.map (gc tm ι)).reverse := by
  funext k
  by_cases hk : k = tm.k₀
  · subst hk; simp [encStk, start, gc]
  · simp [encStk, start, Function.update_of_ne hk]

/-- **Simulating a stack-bounded multi-stack decider.** Let `tm` be a multi-stack machine, $\iota$
an encoding of bits as input symbols and $\mathrm{out}$ a readout of internal states. If on every
input $x$ the machine, started in `start tm ι x`, halts in some internal state $v$ with
$\mathrm{out}(v) = f(x)$, and every stack of every configuration reached has length at most
$H(|x|)$, then `sim tm ι out` decides $\{x \mid f(x) = \mathrm{true}\}$, uses space at most
`nT tm * (n + H n + pushBound tm + 2)` on inputs of length $n$, and halts within some time bound.
Here `nT tm` is the number of tapes of the simulation and `TM2Composition.pushBound tm` is the
number of push statements in the program of `tm`, which bounds the growth of any stack in one
step.

Source: derived here; the simulation keeps each stack one-hot on a group of tapes, one tape per
symbol code. -/
theorem sim_decides_of_stackBounded (f : List Bool → Bool) (H : ℕ → ℕ)
    (hrun : ∀ x, ∃ T vT ST, (flip bind tm.step)^[T] (some (start tm ι x)) = some ⟨none, vT, ST⟩ ∧
      out vT = f x)
    (hb : ∀ x j c, (flip bind tm.step)^[j] (some (start tm ι x)) = some c →
      ∀ k, (c.stk k).length ≤ H x.length) :
    Cslib.Turing.MultiTapeTM.Decides (sim tm ι out) {x | f x = true} ∧
    Cslib.Turing.MultiTapeTM.SpaceBoundedBy (sim tm ι out)
      (fun n => nT tm * (n + H n + MetaMathlibExt.TM2Composition.pushBound tm + 2)) ∧
    ∃ t, Cslib.Turing.MultiTapeTM.TimeBoundedBy (sim tm ι out) t := by
  have key : ∀ x : List Bool, ∃ t, ((sim tm ι out).runFrom ((sim tm ι out).initCfg x) t).Halted ∧
      ((sim tm ι out).runFrom ((sim tm ι out).initCfg x) t).output = [f x] ∧
      ∀ s, Win tm (x.length + H x.length + MetaMathlibExt.TM2Composition.pushBound tm)
        ((sim tm ι out).runFrom ((sim tm ι out).initCfg x) s) := by
    intro x
    obtain ⟨T, vT, ST, hT, hout⟩ := hrun x
    set Hw := x.length + H x.length + MetaMathlibExt.TM2Composition.pushBound tm
    have r1 := load_run tm ι out (x := x) Hw (by omega) x.length 0 (by omega)
    have r2 := run_steps tm ι out (x := x) Hw ⟨x.length + 1, by omega⟩ T tm.main tm.initialState
      (start tm ι x).stk vT ST (relevant_start tm ι x) hT (fun j c hc k => by
        have := hb x j c hc k; omega)
    rw [encStk_start] at r2
    simp only [List.take_zero, List.map_nil, List.reverse_nil] at r1
    have hnil : Function.update (fun _ : tm.K => ([] : List ℕ)) tm.k₀ [] = fun _ => [] :=
      Function.update_eq_self _ _
    rw [hnil] at r1
    obtain ⟨t, ht, hw⟩ := r1.trans r2
    have e : view tm (some .load) (⟨0 + 1, by omega⟩ : Fin (x.length + 2)) (fun _ => []) 0 [] =
        (sim tm ι out).initCfg x := by
      rw [init_eq]; congr 1
    rw [e] at ht hw
    refine ⟨t, by rw [ht]; rfl, by rw [ht, hout]; rfl, fun s => ?_⟩
    by_cases hs : s ≤ t
    · exact hw s hs
    · have := hw t le_rfl
      rwa [← Nat.add_sub_cancel' (le_of_not_ge hs), Turing.MultiTapeTM.runFrom_add,
        Cslib.Turing.MultiTapeTM.runFrom_of_halted (by rw [ht]; rfl)]
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · obtain ⟨t, ht, ho, -⟩ := key x
    refine ⟨t, ht, ?_⟩
    rw [ho]
    cases hf : f x <;> simp [MultiTapeTM.indicator, hf]
  · obtain ⟨t, -, -, hw⟩ := key x
    have := space_of_win (sim tm ι out) x (-1)
      ((x.length + H x.length + MetaMathlibExt.TM2Composition.pushBound tm : ℕ) : ℤ) hw
    refine this.mono (le_of_eq ?_)
    congr 1
  · classical
    have hh : ∀ x : List Bool, ∃ t, ((sim tm ι out).runFrom ((sim tm ι out).initCfg x) t).Halted :=
      fun x => (key x).imp fun _ h => h.1
    refine ⟨fun n => (List.finite_length_eq (α := Bool) n).toFinset.sup fun w => Nat.find (hh w),
      fun w => ?_⟩
    refine MultiTapeTM.runsInTime_of_halted
      (Cslib.Turing.MultiTapeTM.halted_runFrom_mono ?_ (Nat.find_spec (hh w)))
    exact Finset.le_sup (f := fun w => Nat.find (hh w)) (by simp)

end

end Simulation

end MetaMathlibExt.TM2MultiTape

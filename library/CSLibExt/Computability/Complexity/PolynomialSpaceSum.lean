/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArithMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Machines.Turing.MultiTape.TimeFromSpace
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Comparing exponentially long sums in polynomial space

A language that compares two sums of exponentially many natural numbers, each computed in
polynomial time from the input and its index, is in `PSPACE`: the sums are accumulated one term at
a time.

The accumulation is a loop, which applies a polynomial-time map again and again to a string that
stays polynomially long. The loop runs on a multi-tape machine that simulates a stack machine for
the map. Each symbol of each stack has a work tape of its own, which marks the cells that hold the
symbol, so every pass of the loop uses the same cells again. After a pass the output stack is moved
to the input stack, which reverses it.

## Main result

* `Cslib.Complexity.PolynomialSpaceSum.mem_PSPACE_of_sum_lt_sum`: public, without a page, for use
  in `CSLibExt.Complexity.KeyTheorems.BQPSubsetPSPACE`.

Source: derived here.
-/

namespace Cslib.Complexity.PolynomialSpaceSum

open _root_.Turing Function MetaMathlibExt
open MetaMathlibExt.TM2Composition (pushBound eval_mono update_nil_eq_initList
  update_haltList_stk haltList_stk_self initList_stk_length_le length_iter length_stepAux)
open MetaMathlibExt.TM2Program (iter_none)
open MetaMathlibExt.TM2Recursive (relevant relevant_finite Relevant relevant_update
  relevant_initList stepC_enc optStepC_iterate)

noncomputable section

/-! ### Stacks on tapes -/

section Cell

variable {α : Type}

-- The tape of the symbol `x` for the stack `l`, whose bottom is in cell `0`.
open Classical in
private def cell (l : List α) (x : α) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ l.reverse[z.toNat]? = some x then some true else none

-- What the tape of the symbol `x` shows in a cell that holds `y`.
open Classical in
private def mark (y : Option α) (x : α) : Option Bool := if y = some x then some true else none

private theorem cell_push (l : List α) (x y : α) :
    update (cell l x) l.length (mark (some y) x) = cell (y :: l) x := by
  classical
  funext z
  by_cases hz : z = l.length
  · subst hz
    simp [cell, mark]
  · rw [update_of_ne hz]
    simp only [cell, List.reverse_cons]
    by_cases h0 : 0 ≤ z
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have hn : n ≠ l.reverse.length := by simpa using hz
      rcases lt_or_gt_of_ne hn with h | h
      · simp only [Int.toNat_natCast, List.getElem?_append_left h]
      · have h' : (l.reverse ++ [y]).length ≤ n := by simpa using h
        simp only [Int.toNat_natCast, List.getElem?_eq_none h.le, List.getElem?_eq_none h']
    · simp [h0]

private theorem cell_pop (l : List α) (x y : α) :
    update (cell (y :: l) x) l.length (mark none x) = cell l x := by
  rw [← cell_push, update_idem]
  exact update_eq_self_iff.mpr (by simp [cell, mark])

private theorem cell_top (l : List α) (x : α) :
    cell l x ((l.length : ℤ) - 1) = mark l.head? x := by
  cases l with
  | nil => simp [cell, mark]
  | cons y l =>
    rw [← cell_push, show ((y :: l).length : ℤ) - 1 = l.length by simp, update_self]
    rfl

end Cell

/-! ### The looping machine -/

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

section Machine

variable (M : FinTM2)

-- The work tapes: one for each stack and each symbol that can occur on it.
private abbrev Track := Σ k : M.K, relevant M k

private instance instFiniteTrack : Finite (Track M) :=
  have := fun k => (relevant_finite M k).to_subtype
  inferInstance

private abbrev width : ℕ := Nat.card (Track M)

private def idx : Track M ≃ Fin (width M) := Finite.equivFin (Track M)

private abbrev Stm := TM2.Stmt M.Γ M.Λ M.σ

-- The statements that occur in the program.
private def Prog : Set (Stm M) := ⋃ l, ↑(TM2.stmts₁ (M.m l))

private instance instFintypeProg : Fintype (Prog M) :=
  (Set.finite_iUnion fun l => (TM2.stmts₁ (M.m l)).finite_toSet).fintype

-- The machine makes room on the input stack, loads the input and runs passes. In a pass it executes
-- the statement `q` in the internal state `v`; a push first makes room, then writes its symbol.
-- After a pass it reads the verdict, and may carry the output to the input stack for the next one.
private inductive Ctl
  | start | load | verdict | carry
  | exec (q : Prog M) (v : M.σ)
  | write (q : Prog M) (v : M.σ)
deriving Fintype

open Classical in
private def execute (q : Stm M) (v : M.σ) : Option (Ctl M) :=
  if h : q ∈ Prog M then some (.exec ⟨q, h⟩ v) else none

-- For each stack, the symbol to write under its heads, if any, and their move.
private abbrev Op := ∀ k, Option (Option (M.Γ k)) × SignType

private abbrev stay : Op M := fun _ => (none, 0)

private def act (c : Option (Ctl M)) (d : SignType) (op : Op M) (o : Option Bool) :
    Action (width M) Bool (Ctl M) :=
  ⟨d, fun i => ((op ((idx M).symm i).1).1.map fun y => mark y ((idx M).symm i).2.1,
    (op ((idx M).symm i).1).2), o, c⟩

-- The symbol of stack `k` that its heads read.
open Classical in
private def top (r : Fin (width M) → Option Bool) (k : M.K) : Option (M.Γ k) :=
  if h : ∃ x : relevant M k, r (idx M ⟨k, x⟩) = some true then some h.choose.1 else none

variable (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool)

private def tr : Ctl M → Option Bool → (Fin (width M) → Option Bool) →
    Action (width M) Bool (Ctl M)
  | .start, _, _ => act M (some .load) 0 (fun k => (none, if k = M.k₀ then 0 else -1)) none
  | .load, some b, _ =>
    act M (some .load) 1 (update (stay M) M.k₀ (some (some (e₀.symm b)), 1)) none
  | .load, none, _ => act M (execute M (M.m M.main) M.initialState) 0
      (update (stay M) M.k₀ (some (some (e₀.symm false)), 0)) none
  | .verdict, _, r =>
    match (top M r M.k₁).map e₁ with
    | some true => act M (some .carry) 0 (update (stay M) M.k₀ (none, 1)) none
    | o => act M none 0 (stay M) (some o.isSome)
  | .carry, _, r =>
    match top M r M.k₁ with
    | some x => act M (some .carry) 0
        (update (update (stay M) M.k₀ (some (some (e₀.symm (e₁ x))), 1)) M.k₁ (some none, -1)) none
    | none => act M (execute M (M.m M.main) M.initialState) 0
        (update (stay M) M.k₀ (some (some (e₀.symm true)), 0)) none
  | .exec ⟨.push k f q, h⟩ v, _, _ =>
    act M (some (.write ⟨.push k f q, h⟩ v)) 0 (update (stay M) k (none, 1)) none
  | .exec ⟨.peek k f q, _⟩ v, _, r => act M (execute M q (f v (top M r k))) 0 (stay M) none
  | .exec ⟨.pop k f q, _⟩ v, _, r => act M (execute M q (f v (top M r k))) 0
      (update (stay M) k (match top M r k with
        | some _ => (some none, -1)
        | none => (none, 0))) none
  | .exec ⟨.load a q, _⟩ v, _, _ => act M (execute M q (a v)) 0 (stay M) none
  | .exec ⟨.branch f q₁ q₂, _⟩ v, _, _ => act M (execute M (cond (f v) q₁ q₂) v) 0 (stay M) none
  | .exec ⟨.goto f, _⟩ v, _, _ => act M (execute M (M.m (f v)) v) 0 (stay M) none
  | .exec ⟨.halt, _⟩ _, _, _ => act M (some .verdict) 0 (stay M) none
  | .write ⟨.push k f q, _⟩ v, _, _ =>
    act M (execute M q v) 0 (update (stay M) k (some (some (f v)), 0)) none
  | .write _ _, _, _ => act M none 0 (stay M) none

-- The looping machine for `M`, whose input and output alphabets are identified with the bits.
private def mach : MultiTapeTM (width M) Bool (Ctl M) := MultiTapeTM.ofTr .start (tr M e₀ e₁)

end Machine

section Simulation

variable {M : FinTM2} {w : List Bool}

-- The heads of a stack rest on its top symbol, or one cell above when `u` says that there is room
-- for one more symbol.
private def height (S : ∀ k, List (M.Γ k)) (u : Option M.K) (k : M.K) : ℤ :=
  (S k).length - 1 + if u = some k then 1 else 0

-- The configuration with the stacks `S` on the work tapes.
private def view (c : Option (Ctl M)) (p : Fin (w.length + 2)) (S : ∀ k, List (M.Γ k))
    (u : Option M.K) (o : List Bool) : Cfg (width M) Bool (Ctl M) w :=
  ⟨c, p, fun i => cell (S ((idx M).symm i).1) ((idx M).symm i).2.1,
    fun i => height S u ((idx M).symm i).1, o⟩

section Act

variable {c c' : Option (Ctl M)} {p : Fin (w.length + 2)} {S S' : ∀ k, List (M.Γ k)}
  {u u' : Option M.K} {o : List Bool} {d : SignType} {b : Option Bool}

-- An action seen on the stacks: `hh` follows the heads and `hc` the tapes.
private theorem act_view {op : Op M}
    (hh : ∀ k, height S u k + ((op k).2.cast : ℤ) = height S' u' k)
    (hc : ∀ k x, (match (op k).1 with
      | none => cell (S k) x
      | some y => update (cell (S k) x) (height S u k) (mark y x)) = cell (S' k) x) :
    (act M c' d op b).apply (view c p S u o) =
      view c' (moveInputPos p d) S' u' (o ++ b.toList) := by
  refine Cfg.ext rfl rfl (funext fun i => Eq.trans ?_ (hc _ _)) (funext fun i => hh _) rfl
  simp only [act, Action.apply, view]
  cases (op ((idx M).symm i).1).1 <;> rfl

private theorem act_stay :
    (act M c' d (stay M) b).apply (view c p S u o) =
      view c' (moveInputPos p d) S u (o ++ b.toList) :=
  act_view (fun _ => by simp) fun _ _ => rfl

-- An action on the tapes of one stack.
private theorem act_one {k : M.K} {a : Option (Option (M.Γ k))} {m : SignType} {l : List (M.Γ k)}
    (hu : ∀ j ≠ k, (u = some j ↔ u' = some j))
    (hh : height S u k + (m.cast : ℤ) = l.length - 1 + if u' = some k then 1 else 0)
    (hc : ∀ x, (match a with
      | none => cell (S k) x
      | some y => update (cell (S k) x) (height S u k) (mark y x)) = cell l x) :
    (act M c' d (update (stay M) k (a, m)) b).apply (view c p S u o) =
      view c' (moveInputPos p d) (update S k l) u' (o ++ b.toList) := by
  refine act_view (fun j => ?_) fun j => ?_ <;> by_cases hj : j = k
  · subst hj; simpa [height] using hh
  · simp [height, update_of_ne hj, hu j hj]
  · subst hj; simpa using hc
  · simp [update_of_ne hj]

-- Make room above stack `k`.
private theorem act_raise (k : M.K) :
    (act M c' d (update (stay M) k (none, 1)) b).apply (view c p S none o) =
      view c' (moveInputPos p d) S (some k) (o ++ b.toList) := by
  refine (act_one (u' := some k) (l := S k) (fun j hj => ?_) ?_ fun x => rfl).trans
    (by rw [update_eq_self])
  · simp [Ne.symm hj]
  · simp [height]

-- Fill the room above stack `k`, and make room again if `r`.
private theorem act_put (k : M.K) (y : M.Γ k) (r : Bool) :
    (act M c' d (update (stay M) k (some (some y), if r then 1 else 0)) b).apply
      (view c p S (some k) o) = view c' (moveInputPos p d) (update S k (y :: S k))
        (if r then some k else none) (o ++ b.toList) := by
  refine act_one (fun j hj => ?_) ?_ fun x => ?_
  · cases r <;> simp [Ne.symm hj]
  · cases r <;> simp [height]
  · simpa [height] using cell_push (S k) x y

private theorem top_view {k : M.K} (hS : Relevant M S) (hu : u ≠ some k) :
    top M (view c p S u o).workTapeSymbols k = (S k).head? := by
  classical
  have hr (x : relevant M k) :
      (view c p S u o).workTapeSymbols (idx M ⟨k, x⟩) = mark (S k).head? x.1 := by
    change cell (S ((idx M).symm (idx M ⟨k, x⟩)).1) ((idx M).symm (idx M ⟨k, x⟩)).2.1
      (height S u ((idx M).symm (idx M ⟨k, x⟩)).1) = _
    rw [Equiv.symm_apply_apply]
    simp [height, hu, cell_top]
  unfold top
  split_ifs with h
  · have := h.choose_spec
    rw [hr] at this
    simpa [mark, eq_comm] using this
  · cases hy : (S k).head? with
    | none => rfl
    | some y =>
      exact absurd ⟨⟨y, hS k y (List.mem_of_mem_head? hy)⟩, by simp [hr, hy, mark]⟩ h

end Act

variable (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool)

private theorem step_view (q : Ctl M) (p : Fin (w.length + 2)) (S : ∀ k, List (M.Γ k))
    (u : Option M.K) (o : List Bool) :
    (mach M e₀ e₁).step (view (some q) p S u o) =
      (tr M e₀ e₁ q (view (some q) p S u o).inputSymbol
        (view (some q) p S u o).workTapeSymbols).apply (view (some q) p S u o) := by
  rw [mach, Cslib.Turing.MultiTapeTM.step_ofTr]
  rfl

-- A run on which every work head stays in `[-W, W]`.
private abbrev Go (W : ℕ) : Cfg (width M) Bool (Ctl M) w → Cfg (width M) Bool (Ctl M) w → Prop :=
  Relation.ReflTransGen fun x y => (mach M e₀ e₁).step x = y ∧
    (∀ i, x.workTapePos i ∈ window W) ∧ ∀ i, y.workTapePos i ∈ window W

variable {e₀ e₁} {W : ℕ}

private theorem go_path {x y : Cfg (width M) Bool (Ctl M) w} (h : Go e₀ e₁ W x y)
    (hx : ∀ i, x.workTapePos i ∈ window W) :
    ∃ P : (mach M e₀ e₁).RunPath w, P.head = x ∧ P.last = y ∧ P.InWindow W := by
  induction h with
  | refl => exact ⟨.singleton _ x, rfl, rfl, by rintro c ⟨i, rfl⟩; exact hx⟩
  | @tail y z _ hyz ih =>
    obtain ⟨P, hP, hl, hw⟩ := ih
    refine ⟨P.snoc z (hl ▸ MultiTapeTM.step_iff.mpr hyz.1), by simpa using hP, by simp,
      fun c hc => ?_⟩
    rcases RelSeries.mem_snoc.mp hc with hc | rfl
    exacts [hw c hc, hyz.2.2]

private theorem view_window (hW : 1 ≤ W) {c : Option (Ctl M)} {p : Fin (w.length + 2)}
    {S : ∀ k, List (M.Γ k)} {u : Option M.K} {o : List Bool} (hS : ∀ k, (S k).length ≤ W)
    (i : Fin (width M)) : (view c p S u o).workTapePos i ∈ window W := by
  have := hS ((idx M).symm i).1
  simp only [view, height, mem_window]
  split_ifs <;> omega

private theorem go_step (hW : 1 ≤ W) {c c' : Option (Ctl M)} {p p' : Fin (w.length + 2)}
    {S S' : ∀ k, List (M.Γ k)} {u u' : Option M.K} {o o' : List Bool}
    (h : (mach M e₀ e₁).step (view c p S u o) = view c' p' S' u' o')
    (hS : ∀ k, (S k).length ≤ W) (hS' : ∀ k, (S' k).length ≤ W) :
    Go e₀ e₁ W (view c p S u o) (view c' p' S' u' o') :=
  .single ⟨h, view_window hW hS, view_window hW hS'⟩

/-! ### One pass of the loop -/

-- The control state between two steps of `M`.
private def next (d : TM2.Cfg M.Γ M.Λ M.σ) : Option (Ctl M) :=
  match d.l with
  | none => some .verdict
  | some l => execute M (M.m l) d.var

private theorem execute_eq {q : Stm M} (h : ↑(TM2.stmts₁ q) ⊆ Prog M) (v : M.σ) :
    execute M q v = some (.exec ⟨q, h TM2.stmts₁_self⟩ v) :=
  dite_eq_left _

-- The machine executes one statement of `M`.
private theorem exec_go (hW : 1 ≤ W) (p : Fin (w.length + 2)) (o : List Bool) (q : Stm M)
    (v : M.σ) (S : ∀ k, List (M.Γ k)) (hq : ↑(TM2.stmts₁ q) ⊆ Prog M)
    (hp : ∀ k, TM2Recursive.pushes M k q ⊆ relevant M k) (hS : Relevant M S)
    (hl : ∀ k, (S k).length + TM2Composition.pushes q ≤ W) :
    Go e₀ e₁ W (view (execute M q v) p S none o)
      (view (next (TM2.stepAux q v S)) p (TM2.stepAux q v S).stk none o) := by
  classical
  have hl₀ {S : ∀ k, List (M.Γ k)} {n : ℕ} (hl : ∀ k, (S k).length + n ≤ W) (k : M.K) :
      (S k).length ≤ W := (Nat.le_add_right _ _).trans (hl k)
  -- A step that leaves the stacks as they are.
  have hstay {q : Stm M} (hq : ↑(TM2.stmts₁ q) ⊆ Prog M) {v : M.σ} {S : ∀ k, List (M.Γ k)}
      (hS : Relevant M S) (hl : ∀ k, (S k).length ≤ W) {c : Option (Ctl M)}
      (h : ∀ i r, (∀ k, top M r k = (S k).head?) →
        tr M e₀ e₁ (.exec ⟨q, hq TM2.stmts₁_self⟩ v) i r = act M c 0 (stay M) none) :
      Go e₀ e₁ W (view (execute M q v) p S none o) (view c p S none o) := by
    refine go_step hW ?_ hl hl
    rw [execute_eq hq, step_view, h _ _ fun k => top_view hS (by simp)]
    exact act_stay.trans (by simp)
  have hins {q q' : Stm M} (hq : ↑(insert q' (TM2.stmts₁ q)) ⊆ Prog M) :
      ↑(TM2.stmts₁ q) ⊆ Prog M := fun _ h => hq (Finset.mem_insert_of_mem h)
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2Composition.pushes] at hl
    have hl' (j : M.K) :
        (update S k (f v :: S k) j).length + TM2Composition.pushes q ≤ W := by
      refine le_trans ?_ (hl j)
      by_cases hj : j = k
      · subst hj; simp; omega
      · simp [update_of_ne hj]
    refine ((go_step (c' := some (.write ⟨_, hq TM2.stmts₁_self⟩ v)) (p' := p) (u' := some k)
      (o' := o) hW ?_ (hl₀ hl) (hl₀ hl)).trans (go_step hW ?_ (hl₀ hl) (hl₀ hl'))).trans
        (ih v _ (hins hq) (fun j => Set.subset_union_right.trans (hp j))
          (relevant_update M hS fun x hx => ?_) hl')
    · rw [execute_eq hq, step_view]
      exact (act_raise k).trans (by simp)
    · rw [step_view]
      exact (act_put k (f v) false).trans (by simp)
    · rcases List.mem_cons.mp hx with rfl | hx
      exacts [hp k (Set.mem_union_left _ (by simp)), hS k x hx]
  | peek k f q ih =>
    exact (hstay hq hS (hl₀ hl) fun i r h => by simp only [tr, h]).trans
      (ih _ S (hins hq) hp hS hl)
  | pop k f q ih =>
    have hl' (j : M.K) :
        (update S k (S k).tail j).length + TM2Composition.pushes q ≤ W := by
      refine le_trans ?_ (hl j)
      by_cases hj : j = k
      · subst hj; simp [TM2Composition.pushes]
      · simp [update_of_ne hj, TM2Composition.pushes]
    refine (go_step hW ?_ (hl₀ hl) (hl₀ hl')).trans (ih _ _ (hins hq) hp
      (relevant_update M hS fun x hx => hS k x (List.mem_of_mem_tail hx)) hl')
    rw [execute_eq hq, step_view]
    simp only [tr, top_view hS (Option.some_ne_none k).symm]
    cases hk : S k with
    | nil =>
      refine (act_one (l := []) (fun j _ => Iff.rfl) ?_ fun x => ?_).trans (by simp)
      · simp [height, hk]
      · simp [hk]
    | cons y l =>
      refine (act_one (l := l) (fun j _ => Iff.rfl) ?_ fun x => ?_).trans (by simp)
      · simp [height, hk, sub_eq_add_neg]
      · simpa [height, hk] using cell_pop l x y
  | load a q ih =>
    exact (hstay hq hS (hl₀ hl) fun _ _ _ => rfl).trans (ih _ S (hins hq) hp hS hl)
  | branch f q₁ q₂ ih₁ ih₂ =>
    refine (hstay hq hS (hl₀ hl) fun _ _ _ => rfl).trans ?_
    simp only [TM2Composition.pushes] at hl
    cases hf : f v with
    | true =>
      simpa [TM2.stepAux, hf] using ih₁ v S
        (fun _ h => hq (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
        (fun j => Set.subset_union_left.trans (hp j)) hS fun j => by have := hl j; omega
    | false =>
      simpa [TM2.stepAux, hf] using ih₂ v S
        (fun _ h => hq (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
        (fun j => Set.subset_union_right.trans (hp j)) hS fun j => by have := hl j; omega
  | goto f => exact hstay hq hS (hl₀ hl) fun _ _ _ => rfl
  | halt => exact hstay hq hS (hl₀ hl) fun _ _ _ => rfl

-- The machine follows a run of `M`.
private theorem run_go (hW : 1 ≤ W) (p : Fin (w.length + 2)) (o : List Bool) {n : ℕ}
    {c d : M.Cfg} (h : (flip bind M.step)^[n] (some c) = some d) (hc : Relevant M c.stk)
    (hl : ∀ k, (c.stk k).length + pushBound M * n ≤ W) :
    Go e₀ e₁ W (view (next c) p c.stk none o) (view (next d) p d.stk none o) := by
  induction n generalizing c with
  | zero =>
    obtain rfl : c = d := Option.some.inj h
    exact .refl
  | succ n ih =>
    obtain ⟨l, v, S⟩ := c
    rw [iterate_succ_apply] at h
    cases l with
    | none => exact absurd (h.symm.trans (iter_none M.step n)) (Option.some_ne_none d)
    | some l =>
      have hpl : TM2Composition.pushes (M.m l) ≤ pushBound M :=
        Finset.single_le_sum (f := fun l => TM2Composition.pushes (M.m l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      have hl (k : M.K) : (S k).length + (pushBound M * n + pushBound M) ≤ W :=
        Nat.mul_succ _ _ ▸ hl k
      refine (exec_go hW p o (M.m l) v S (Set.subset_iUnion_of_subset l subset_rfl) (fun k =>
        (Set.subset_iUnion (fun l => TM2Recursive.pushes M k (M.m l)) l).trans
          Set.subset_union_left) hc fun k => ?_).trans (ih h
            ((stepC_enc M (c := (⟨some l, v, S⟩ : TM2.Cfg M.Γ M.Λ M.σ)) hc).2 _ rfl) fun k => ?_)
      · have := hl k
        omega
      · have := hl k
        have := length_stepAux k (M.m l) v S
        simp only at *
        omega

/-! ### Loading the input -/

-- The stacks that hold the bits `y` on the input stack and nothing else.
private def filled (e₀ : M.Γ M.k₀ ≃ Bool) (y : List Bool) : ∀ k, List (M.Γ k) :=
  update (fun _ => []) M.k₀ (y.map e₀.symm)

private theorem length_filled (y : List Bool) (k : M.K) : (filled e₀ y k).length ≤ y.length := by
  rw [filled, update_nil_eq_initList]
  exact (initList_stk_length_le M _ k).trans (by simp)

private theorem filled_cons (b : Bool) (y : List Bool) :
    update (filled e₀ y) M.k₀ (e₀.symm b :: filled e₀ y M.k₀) = filled e₀ (b :: y) := by
  simp [filled]

private theorem step_init : (mach M e₀ e₁).step ((mach M e₀ e₁).initCfg w) =
    view (some .load) 1 (filled e₀ []) (some M.k₀) [] := by
  have he (k : M.K) : filled e₀ [] k = [] :=
    List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (length_filled [] k))
  rw [mach, Cslib.Turing.MultiTapeTM.step_ofTr]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · simp [Cslib.Turing.MultiTapeTM.stepWith, view, tr, act]
  · funext i z
    simp [Cslib.Turing.MultiTapeTM.stepWith, view, tr, act, he, cell]
  · funext i
    by_cases hi : M.k₀ = ((idx M).symm i).1
    · simp [Cslib.Turing.MultiTapeTM.stepWith, view, tr, act, he, height, ← hi]
    · simp [Cslib.Turing.MultiTapeTM.stepWith, view, tr, act, he, height, hi, Ne.symm hi]

-- Loading the input leaves its last bit on top.
private theorem load_go (hw : w.length + 1 ≤ W) (j : ℕ) (hj : j ≤ w.length) :
    Go e₀ e₁ W (view (w := w) (some .load) 1 (filled e₀ []) (some M.k₀) [])
      (view (some .load) ⟨j + 1, by omega⟩ (filled e₀ (w.take j).reverse) (some M.k₀) []) := by
  induction j with
  | zero =>
    rw [show (⟨0 + 1, by omega⟩ : Fin (w.length + 2)) = 1 from Fin.ext (by simp)]
    exact .refl
  | succ j ih =>
    refine (ih (by omega)).trans (go_step (by omega) ?_
      (fun k => (length_filled _ k).trans (by simp; omega))
      fun k => (length_filled _ k).trans (by simp; omega))
    rw [step_view, inputSymbolInner j (by simp [view, Nat.add_comm]) (by omega)]
    refine (act_put M.k₀ (e₀.symm w[j]) true).trans ?_
    rw [filled_cons, List.take_succ_eq_append_getElem (by omega), List.reverse_append]
    congr 1
    refine Fin.ext ?_
    have := val_moveInputPos_eq (⟨j + 1, by omega⟩ : Fin (w.length + 2)) 1
    simp at this ⊢
    omega

-- Write a bit on the input stack, for which there is room, and start a pass.
private theorem act_mark {c : Option (Ctl M)} {p : Fin (w.length + 2)} {y o : List Bool}
    (b : Bool) :
    (act M (execute M (M.m M.main) M.initialState) 0
        (update (stay M) M.k₀ (some (some (e₀.symm b)), 0)) none).apply
      (view c p (filled e₀ y) (some M.k₀) o) =
        view (execute M (M.m M.main) M.initialState) p (filled e₀ (b :: y)) none o :=
  (act_put M.k₀ (e₀.symm b) false).trans (by simp [filled_cons])

/-! ### Carrying an output to the input stack -/

-- The bits `y` on the input stack and the bits `z`, in the output alphabet, on the output stack.
private def both (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool) (y z : List Bool) :
    ∀ k, List (M.Γ k) :=
  update (filled e₀ y) M.k₁ (z.map e₁.symm)

private theorem length_both (y z : List Bool) (k : M.K) :
    (both e₀ e₁ y z k).length ≤ y.length + z.length := by
  by_cases hk : k = M.k₁
  · subst hk; simp [both]
  · rw [both, update_of_ne hk]
    exact (length_filled y k).trans (Nat.le_add_right _ _)

-- Carrying the output `z` reverses it, and the next pass starts.
private theorem carry_go (hk : M.k₀ ≠ M.k₁) (p : Fin (w.length + 2)) (o y z : List Bool)
    (hz : ∀ b ∈ z, e₁.symm b ∈ relevant M M.k₁) (hl : y.length + z.length + 1 ≤ W) :
    Go e₀ e₁ W (view (some .carry) p (both e₀ e₁ y z) (some M.k₀) o)
      (view (execute M (M.m M.main) M.initialState) p (filled e₀ (true :: (z.reverse ++ y)))
        none o) := by
  have htop {y z : List Bool} (hz : ∀ b ∈ z, e₁.symm b ∈ relevant M M.k₁) :
      top M (view (some .carry) p (both e₀ e₁ y z) (some M.k₀) o).workTapeSymbols M.k₁ =
        (z.map e₁.symm).head? := by
    rw [top_view ?_ (by simpa using hk)]
    · simp [both]
    · refine relevant_update M (relevant_update M (fun k x hx => ?_) fun x _ =>
        Set.mem_union_right _ rfl) fun x hx => ?_
      · simp at hx
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        exact hz b hb
  induction z generalizing y with
  | nil =>
    refine go_step (by omega) ?_ (fun k => (length_both y [] k).trans (by omega)) fun k =>
      (length_filled _ k).trans (by simpa using hl)
    rw [step_view]
    simp only [tr, htop hz, List.map_nil, List.head?_nil]
    rw [show both e₀ e₁ y [] = filled e₀ y by simp [both, filled, update_of_ne hk.symm]]
    exact act_mark true
  | cons b z ih =>
    have hl' : y.length + z.length + 2 ≤ W := by simpa [Nat.add_assoc] using hl
    have h : (mach M e₀ e₁).step (view (some .carry) p (both e₀ e₁ y (b :: z)) (some M.k₀) o) =
        view (some .carry) p (both e₀ e₁ (b :: y) z) (some M.k₀) o := by
      rw [step_view]
      simp only [tr, htop hz, List.map_cons, List.head?_cons]
      refine (act_view (S' := both e₀ e₁ (b :: y) z) (u' := some M.k₀) (fun k => ?_)
        fun k x => ?_).trans (by simp) <;>
      by_cases h₁ : k = M.k₁
      · subst h₁
        simp [height, both, hk, sub_eq_add_neg]
      · by_cases h₀ : k = M.k₀
        · subst h₀
          simp [height, both, filled, update_of_ne hk]
        · simp [height, both, filled, update_of_ne h₁, update_of_ne h₀]
      · subst h₁
        simpa [height, both, hk] using cell_pop (z.map e₁.symm) x (e₁.symm b)
      · by_cases h₀ : k = M.k₀
        · subst h₀
          simpa [height, both, filled, update_of_ne hk] using
            cell_push (y.map e₀.symm) x (e₀.symm b)
        · simp [both, filled, update_of_ne h₁, update_of_ne h₀]
    refine (go_step (by omega) h (fun k => (length_both _ _ k).trans (by simp; omega)) fun k =>
      (length_both _ _ k).trans (by simp; omega)).trans ?_
    simpa using ih (b :: y) (fun b hb => hz b (List.mem_cons_of_mem _ hb)) (by simp; omega)

/-! ### Runs of the loop -/

-- Repeated application of `G`, from the string `y` and on strings of length at most `n`, ends with
-- the verdict `b`. An empty output rejects, one that starts with `false` accepts, and one that
-- starts with `true` is reversed, marked with `true` in front and handed back.
private inductive Loops (G : List Bool → List Bool) (n : ℕ) : List Bool → Bool → Prop
  | reject {y : List Bool} (hy : y.length ≤ n) (h : G y = []) : Loops G n y false
  | accept {y t : List Bool} (hy : y.length ≤ n) (h : G y = false :: t) : Loops G n y true
  | again {y t : List Bool} {b : Bool} (hy : y.length ≤ n) (h : G y = true :: t)
      (ht : Loops G n (true :: (t.reverse ++ [true])) b) : Loops G n y b

section Loops

variable {G : List Bool → List Bool} {T : Polynomial ℕ}
  (hG : ∀ y, ∃ s ≤ T.eval y.length, (flip bind M.step)^[s] (some (initList M (y.map e₀.symm))) =
    some (haltList M ((G y).map e₁.symm)))
include hG

-- A pass that starts with the string `y` ends with `G y` on the output stack.
private theorem pass_go {n : ℕ} (hW : n + pushBound M * T.eval n + 1 ≤ W)
    (p : Fin (w.length + 2)) {y : List Bool} (hy : y.length ≤ n) :
    Relevant M (both e₀ e₁ [] (G y)) ∧ (∀ k, (both e₀ e₁ [] (G y) k).length + 1 ≤ W) ∧
      Go e₀ e₁ W (view (execute M (M.m M.main) M.initialState) p (filled e₀ y) none [])
        (view (some .verdict) p (both e₀ e₁ [] (G y)) none []) := by
  obtain ⟨s, ht, hs⟩ := hG y
  have hstk : (haltList M ((G y).map e₁.symm)).stk = both e₀ e₁ [] (G y) := by
    have h := congrArg (update · M.k₁ ((G y).map e₁.symm))
      (update_haltList_stk M ((G y).map e₁.symm))
    simp only [update_idem] at h
    rw [update_eq_self_iff.mpr (haltList_stk_self M _).symm] at h
    simp [h, both, filled]
  have hm := Nat.mul_le_mul_left (pushBound M) (ht.trans (eval_mono T hy))
  have hrel := (optStepC_iterate M s (o := some (initList M (y.map e₀.symm))) (by
    rintro c ⟨⟩; exact relevant_initList M _)).2 _ hs
  have hlen (k : M.K) := length_iter M k s _ _ hs
  have hinit (k : M.K) := initList_stk_length_le M (y.map e₀.symm) k
  simp only [hstk, List.length_map] at hrel hlen hinit
  refine ⟨hrel, fun k => by have := hlen k; have := hinit k; omega, ?_⟩
  have := run_go (e₀ := e₀) (e₁ := e₁) (W := W) (by omega) p [] hs (relevant_initList M _)
    fun k => by have := hinit k; omega
  rwa [hstk, ← update_nil_eq_initList] at this

private theorem loops_go (hk : M.k₀ ≠ M.k₁) {n : ℕ} (hW : n + pushBound M * T.eval n + 1 ≤ W)
    (p : Fin (w.length + 2)) {y : List Bool} {b : Bool} (h : Loops G n y b) :
    ∃ S u, Go e₀ e₁ W (view (execute M (M.m M.main) M.initialState) p (filled e₀ y) none [])
      (view none p S u [b]) := by
  -- A pass that starts with the string `y`, and the step that reads its verdict.
  have hpass {y : List Bool} (hy : y.length ≤ n) {c : Option (Ctl M)} {u : Option M.K}
      {o : List Bool} (h : ∀ i r, top M r M.k₁ = ((G y).map e₁.symm).head? →
        (tr M e₀ e₁ .verdict i r).apply
          (view (w := w) (some .verdict) p (both e₀ e₁ [] (G y)) none []) =
            view c p (both e₀ e₁ [] (G y)) u o) :
      Go e₀ e₁ W (view (execute M (M.m M.main) M.initialState) p (filled e₀ y) none [])
        (view c p (both e₀ e₁ [] (G y)) u o) := by
    obtain ⟨hr, hl, hgo⟩ := pass_go hG hW p hy
    have hl (k : M.K) := (Nat.le_succ _).trans (hl k)
    refine hgo.trans (go_step (by omega) ?_ hl hl)
    rw [step_view]
    exact h _ _ ((top_view hr (Option.some_ne_none M.k₁).symm).trans (by simp [both]))
  induction h with
  | reject hy h =>
    refine ⟨_, none, hpass hy fun i r hr => ?_⟩
    simp only [tr, hr, h, List.map_nil, List.head?_nil, Option.map_none]
    exact act_stay.trans (by simp)
  | accept hy h =>
    refine ⟨_, none, hpass hy fun i r hr => ?_⟩
    simp only [tr, hr, h, List.map_cons, List.head?_cons, Option.map_some, Equiv.apply_symm_apply]
    exact act_stay.trans (by simp)
  | @again y t b hy h _ ih =>
    obtain ⟨hr, hl, -⟩ := pass_go hG hW p hy
    obtain ⟨S, u, hS⟩ := ih
    refine ⟨S, u, (hpass hy (c := some .carry) (u := some M.k₀) (o := []) fun i r hr => ?_).trans
      ((carry_go hk p [] [] (G y) (fun b hb => hr M.k₁ _ (by simpa [both] using hb))
        (by simpa [both] using hl M.k₁)).trans (by simpa [h] using hS))⟩
    simp only [tr, hr, h, List.map_cons, List.head?_cons, Option.map_some, Equiv.apply_symm_apply]
    exact (act_raise M.k₀).trans (by simp)

-- The looping machine outputs the verdict on its input, in space linear in `W`.
private theorem loops_computes (hk : M.k₀ ≠ M.k₁) {n : ℕ}
    (hW : n + pushBound M * T.eval n + 1 ≤ W) (hw : w.length + 2 ≤ W) {b : Bool}
    (h : Loops G n (false :: w.reverse) b) :
    ∃ t, (mach M e₀ e₁).ComputesInTimeAndSpace w [b] t (width M * (2 * W + 1)) := by
  have hl (y : List Bool) (hy : y.length ≤ W) (k : M.K) : (filled e₀ y k).length ≤ W :=
    (length_filled y k).trans hy
  have h₀ : Go e₀ e₁ W ((mach M e₀ e₁).initCfg w)
      (view (some .load) 1 (filled e₀ []) (some M.k₀) []) :=
    .single ⟨step_init, fun i => by simp [mem_window],
      view_window (by omega) (hl [] (Nat.zero_le _))⟩
  have h₁ : Go e₀ e₁ W (view (w := w) (some .load) ⟨w.length + 1, by omega⟩
      (filled e₀ (w.take w.length).reverse) (some M.k₀) [])
      (view (execute M (M.m M.main) M.initialState) ⟨w.length + 1, by omega⟩
        (filled e₀ (false :: w.reverse)) none []) := by
    rw [List.take_length]
    refine go_step (by omega) ?_ (hl w.reverse (by simp; omega))
      (hl (false :: w.reverse) (by simp; omega))
    rw [step_view, inputSymbol_eq_none_of_boundary (.inr rfl)]
    exact act_mark false
  obtain ⟨S, u, h₂⟩ := loops_go (w := w) hG hk hW ⟨w.length + 1, by omega⟩ h
  obtain ⟨P, hP, hlast, hwin⟩ := go_path (((h₀.trans (load_go (by omega) w.length le_rfl)).trans
    h₁).trans h₂) fun i => by simp [mem_window]
  exact ⟨P.length, MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mpr
    ⟨P, hP, hlast ▸ rfl, hlast ▸ rfl, le_rfl, hwin.space_le⟩⟩

end Loops

end Simulation

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.Classes

-- A language is in `PSPACE` when a loop of a polynomial-time map on strings of polynomial length
-- decides it.
private theorem mem_PSPACE_of_loops {G : List Bool → List Bool} (hG : IsPolyTime G)
    {L : DecisionProblem} (p : Polynomial ℕ)
    (h : ∀ x, Loops G (p.eval x.length) (false :: x.reverse) (L x)) : L ∈ PSPACE := by
  obtain ⟨T₀⟩ := Cslib.Complexity.Preimage.raw_computable hG
  -- Composition with the identity makes the output stack another one than the input stack.
  let T := TM2Composition.compComputable T₀ (idComputableInPolyTime (fun x : List Bool => x))
  have hk : T.tm.k₀ ≠ T.tm.k₁ := fun h => by cases h
  have hT (y : List Bool) : ∃ s ≤ T.time.eval y.length, (flip bind T.tm.step)^[s]
      (some (initList T.tm (y.map T.inputAlphabet.symm))) =
        some (haltList T.tm ((G y).map T.outputAlphabet.symm)) := by
    obtain ⟨⟨s, hs⟩, ht⟩ := T.outputsFun y
    exact ⟨s, ht, hs⟩
  let q : Polynomial ℕ := p + .C (pushBound T.tm) * T.time.comp p + .X + .C 2
  have hq (n : ℕ) : q.eval n = p.eval n + pushBound T.tm * T.time.eval (p.eval n) + n + 2 := by
    simp [q]
  have key (x : List Bool) := loops_computes hT hk (n := p.eval x.length) (W := q.eval x.length)
    (by rw [hq]; omega) (by rw [hq]; omega) (h x)
  let m := width T.tm
  let machine := mach T.tm T.inputAlphabet T.outputAlphabet
  have hs : Cslib.Turing.MultiTapeTM.SpaceBoundedBy machine fun n => m * (2 * q.eval n + 1) :=
    fun x => (key x).choose_spec.2.2
  obtain ⟨a, b, ht⟩ := Cslib.Turing.MultiTapeTM.exists_exponential_time_bound machine
  obtain ⟨c, e, -, hc⟩ := CookLevin.Hardness.eval_le_pow q
  have hc (n : ℕ) : q.eval n ≤ (1 + c) ^ e * n ^ e + c ^ e := by
    refine (hc n).trans ?_
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · rw [← mul_pow]
      exact (Nat.pow_le_pow_left (by nlinarith) e).trans (Nat.le_add_right _ _)
  refine Set.mem_iUnion.mpr ⟨e, Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mpr
    ⟨m * (2 * (1 + c) ^ e), m * (2 * c ^ e + 1), m, Ctl T.tm, inferInstance, machine, fun x => ?_,
      hs.mono fun n => ?_, fun n => (n + 2) * a * 2 ^ (b * (m * (2 * q.eval n + 1))), fun x => ?_⟩⟩
  · convert (key x).choose_spec.1 using 2
    by_cases hx : L x = true <;> simp [MultiTapeTM.indicator, langOf, hx]
  · calc m * (2 * q.eval n + 1) ≤ m * (2 * ((1 + c) ^ e * n ^ e + c ^ e) + 1) := by
          gcongr; exact hc n
      _ = m * (2 * (1 + c) ^ e) * n ^ e + m * (2 * c ^ e + 1) := by ring
  · obtain ⟨t, ht', -⟩ := (key x).choose_spec.1
    exact ht x _ (hs x) ⟨t, ht'⟩

/-! ### Exponential sums -/

section Sum

open BitstringEncoding Computability PolynomialEncoding
open PolynomialEncoding.StreamScan PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open PolynomialEncoding.BinaryNatArith (isPolyTime_reverse)

-- The state of the loop: the input, the number of terms still to add, and the two sums so far.
private abbrev Acc := List Bool × ℕ × ℕ × ℕ

variable {f g : List Bool × ℕ → ℕ} {K : List Bool → ℕ}

private def advance (f g : List Bool × ℕ → ℕ) (s : Acc) : Acc :=
  (s.1, s.2.1 - 1, s.2.2.1 + f (s.1, s.2.1 - 1), s.2.2.2 + g (s.1, s.2.1 - 1))

private theorem polyRaw_advance (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (advance f g) := by
  have h₁ : PolyRaw fun s : Acc => s.1 := .fst
  have h₂ : PolyRaw fun s : Acc => s.2.1 - 1 := .natSub .snd_fst (.const 1)
  have h₃ : PolyRaw fun s : Acc => s.2.2 := .snd_snd
  exact .pair h₁ (.pair h₂ (.pair (.natAdd (.comp h₃ .fst) (.comp (.pair h₁ h₂) hf))
    (.natAdd (.comp h₃ .snd) (.comp (.pair h₁ h₂) hg))))

private theorem exists_lt_two_pow {α : Type} [BitstringEncoding α] {h : α → ℕ} (hh : PolyRaw h) :
    ∃ q : Polynomial ℕ, ∀ a, h a < 2 ^ q.eval (bitEncode a).length := by
  obtain ⟨H, hH, he⟩ := hh
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hH
  refine ⟨q, fun a => Nat.size_le.mp ?_⟩
  have := hq (bitEncode a)
  rwa [he, BinaryNatEncoding.length_bitEncode] at this

-- A language that compares two sums is in `PSPACE` when the number of terms, which may be
-- exponential, and the terms are computed in polynomial time, in binary.
public theorem mem_PSPACE_of_sum_lt_sum {L : DecisionProblem} (hK : PolyRaw K) (hf : PolyRaw f)
    (hg : PolyRaw g) (hL : ∀ x, L x = true ↔
      ∑ i ∈ Finset.range (K x), g (x, i) < ∑ i ∈ Finset.range (K x), f (x, i)) : L ∈ PSPACE := by
  obtain ⟨F, hF, hFe⟩ := polyRaw_advance hf hg
  obtain ⟨D, hD, hDe⟩ : PolyRaw fun s : Acc => decide (s.2.1 = 0) :=
    .comp (.pair .snd_fst (.const 0)) .natEq
  obtain ⟨A, hA, hAe⟩ : PolyRaw fun s : Acc => decide (s.2.2.2 < s.2.2.1) :=
    .comp (.pair (.comp .snd_snd .snd) (.comp .snd_snd .fst)) .natLt
  have hI : IsPolyTime fun x => bitEncode ((x, K x, 0, 0) : Acc) :=
    (PolyRaw.pair .id (.pair hK (.const ((0, 0) : ℕ × ℕ)))).isPolyTime.comp polyEncode
  -- The input, reversed and after the mark `false`, starts the sums; the encoding of a state,
  -- reversed and between two marks `true`, continues them.
  let G (s : List Bool) : List Bool :=
    if s.headD false then
      if (D s.tail.reverse.tail).headD false then
        if (A s.tail.reverse.tail).headD false then [false] else []
      else [true] ++ F s.tail.reverse.tail
    else [true] ++ bitEncode ((s.tail.reverse, K s.tail.reverse, 0, 0) : Acc)
  have hr : IsPolyTime fun s : List Bool => s.tail.reverse := polyTail.comp isPolyTime_reverse
  have ht : IsPolyTime fun s : List Bool => s.tail.reverse.tail := hr.comp polyTail
  have hG : IsPolyTime G := polyIte (polyHead polyId)
    (polyIte (polyHead (ht.comp hD)) (polyIte (polyHead (ht.comp hA)) (polyConst [false])
      (polyConst [])) (polyAppend (polyConst [true]) (ht.comp hF)))
    (polyAppend (polyConst [true]) (hr.comp hI))
  have hGs (s : Acc) : G (true :: ((bitEncode s).reverse ++ [true])) =
      if s.2.1 = 0 then if s.2.2.2 < s.2.2.1 then [false] else [] else
        true :: bitEncode (advance f g s) := by
    simp [G, hDe, hAe, hFe, PolyRaw.encode_bool]
  have hGx (x : List Bool) : G (false :: x.reverse) = true :: bitEncode ((x, K x, 0, 0) : Acc) := by
    simp [G]
  -- `K x < 2 ^ κ`, a term is at most `2 ^ φ`, and a state takes at most `p` bits.
  obtain ⟨k, hk⟩ := exists_lt_two_pow hK
  obtain ⟨q, hq⟩ := exists_lt_two_pow (hf.natAdd hg)
  let κ : Polynomial ℕ := k.comp (.C 3 * .X)
  let φ : Polynomial ℕ := q.comp (.C 6 * .X + .C 1 + κ)
  let p : Polynomial ℕ := .C 6 * .X + .C 5 * κ + .C 3 * φ + .C 6
  have hκ (x : List Bool) : K x < 2 ^ κ.eval x.length := by
    simpa [κ, length_bitEncode_bits] using hk x
  have hφ (x : List Bool) {i : ℕ} (hi : i < K x) :
      f (x, i) + g (x, i) ≤ 2 ^ φ.eval x.length := by
    refine (hq (x, i)).le.trans (Nat.pow_le_pow_right two_pos ?_)
    have := Nat.size_le.mpr (hi.trans (hκ x))
    simp only [φ, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    refine eval_mono q ?_
    rw [PolyRaw.encode_pair, List.length_append, length_delimit, length_bitEncode_bits,
      BinaryNatEncoding.length_bitEncode]
    omega
  have hp (x : List Bool) {j P Q : ℕ} (hj : j ≤ K x) (hP : P ≤ K x * 2 ^ φ.eval x.length)
      (hQ : Q ≤ K x * 2 ^ φ.eval x.length) :
      (true :: ((bitEncode ((x, j, P, Q) : Acc)).reverse ++ [true])).length ≤ p.eval x.length := by
    have h₁ := Nat.size_le.mpr (hj.trans_lt (hκ x))
    have h₂ {P : ℕ} (hP : P ≤ K x * 2 ^ φ.eval x.length) :
        P.size ≤ κ.eval x.length + φ.eval x.length :=
      Nat.size_le.mpr (hP.trans_lt (by rw [pow_add]; gcongr; exact hκ x))
    have h₃ := h₂ hP
    have h₄ := h₂ hQ
    simp only [p, PolyRaw.encode_pair, List.length_cons, List.length_append, List.length_reverse,
      length_delimit, length_bitEncode_bits, BinaryNatEncoding.length_bitEncode, List.length_nil,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have key (x : List Bool) (j : ℕ) : ∀ P Q, j ≤ K x →
      P + j * 2 ^ φ.eval x.length ≤ K x * 2 ^ φ.eval x.length →
      Q + j * 2 ^ φ.eval x.length ≤ K x * 2 ^ φ.eval x.length →
      Loops G (p.eval x.length) (true :: ((bitEncode ((x, j, P, Q) : Acc)).reverse ++ [true]))
        (decide (Q + ∑ i ∈ Finset.range j, g (x, i) < P + ∑ i ∈ Finset.range j, f (x, i))) := by
    induction j with
    | zero =>
      intro P Q hj hP hQ
      have hl := hp x hj ((Nat.le_add_right _ _).trans hP) ((Nat.le_add_right _ _).trans hQ)
      by_cases h : Q < P
      · simpa [h] using Loops.accept (t := []) hl (by rw [hGs]; simp [h])
      · simpa [h] using Loops.reject hl (by rw [hGs]; simp [h])
    | succ j ih =>
      intro P Q hj hP hQ
      have hl := hp x hj ((Nat.le_add_right _ _).trans hP) ((Nat.le_add_right _ _).trans hQ)
      rw [Nat.succ_mul] at hP hQ
      have := hφ x hj
      have hs : G (true :: ((bitEncode ((x, j + 1, P, Q) : Acc)).reverse ++ [true])) =
          true :: bitEncode ((x, j, P + f (x, j), Q + g (x, j)) : Acc) := by
        rw [hGs, ite_eq_right j.succ_ne_zero]
        rfl
      rw [Finset.sum_range_succ_comm, Finset.sum_range_succ_comm, ← add_assoc, ← add_assoc]
      exact .again hl hs (ih _ _ (by omega) (by omega) (by omega))
  refine mem_PSPACE_of_loops hG p fun x => .again ?_ (hGx x) ?_
  · have := hp x (Nat.zero_le (K x)) (Nat.zero_le _) (Nat.zero_le _)
    simp [PolyRaw.encode_pair, length_bitEncode_bits] at this ⊢
    omega
  · have := key x (K x) 0 0 le_rfl (by simp) (by simp)
    rw [Nat.zero_add, Nat.zero_add] at this
    convert this
    rw [Bool.eq_iff_iff, hL x, decide_eq_true_iff]

end Sum

end

end Cslib.Complexity.PolynomialSpaceSum

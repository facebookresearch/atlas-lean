/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.Basic
public import MathlibExt.Computability.TuringMachine.Program
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestStackTape

@[expose] public section

/-! # Time-preserving simulation of binary multi-stack machines -/

namespace Cslib.Complexity.TM2ToMultiTape

open _root_.Turing Function
open ClosestWorkTape

set_option autoImplicit false

variable {k : ℕ} {Λ σ : Type}

/- TM2 statements whose stacks all have Boolean alphabet. -/
abbrev Stmt (k : ℕ) (Λ σ : Type) := TM2.Stmt (fun _ : Fin k => Bool) Λ σ

/- TM2 configurations whose stacks all have Boolean alphabet. -/
abbrev StackCfg (k : ℕ) (Λ σ : Type) := TM2.Cfg (fun _ : Fin k => Bool) Λ σ

/- The interpreter's control before restricting the statement register to program subtrees. -/
inductive Control (k : ℕ) (Λ σ : Type)
  | scan
  | copy
  | flush
  | emit
  | eval (s : Stmt k Λ σ) (v : σ)
  | read (s : Stmt k Λ σ) (v : σ)

variable {Q : Type} {input : List Bool}

/- The single work tape on which an action operates; all other tapes stay unchanged. -/
def workAction (i : Fin k) (w : Option (Option Bool)) (m : SignType) :
    Fin k → Option (Option Bool) × SignType :=
  update (fun _ => (none, 0)) i (w, m)

/- An action changing only the machine state. -/
def jump (q : Option Q) : Action k Bool Q := ⟨0, fun _ => (none, 0), none, q⟩

/- A pop on a nonempty stack erases its top; a pop on an empty stack restores its head. -/
def finishPop (b : Option Bool) : Option (Option Bool) × SignType :=
  match b with
  | none => (none, .pos)
  | some _ => (some none, 0)

variable (M : Λ → Stmt k Λ σ) (start : Λ) (initial : σ) (iIn iOut : Fin k)

/- Interpreter transitions, including a right scan and left copy of the input and a top-first
flush of the output. A pending read retains the originating statement and local variables. -/
def tr : Control k Λ σ → Option Bool → (Fin k → Option Bool) → Action k Bool (Control k Λ σ)
  | .scan, some _, _ => { jump (some .scan) with inputTape := .pos }
  | .scan, none, _ => { jump (some .copy) with inputTape := .neg }
  | .copy, some b, _ => ⟨.neg, workAction iIn (some (some b)) .pos, none, some .copy⟩
  | .copy, none, _ => jump (some (.eval (M start) initial))
  | .flush, _, _ => ⟨0, workAction iOut none .neg, none, some .emit⟩
  | .emit, _, w =>
    match w iOut with
    | none => jump none
    | some b => ⟨0, workAction iOut (some none) 0, some b, some .flush⟩
  | .eval (.push i f s) v, _, _ =>
    ⟨0, workAction i (some (some (f v))) .pos, none, some (.eval s v)⟩
  | .eval (.peek i f s) v, _, _ =>
    ⟨0, workAction i none .neg, none, some (.read (.peek i f s) v)⟩
  | .eval (.pop i f s) v, _, _ =>
    ⟨0, workAction i none .neg, none, some (.read (.pop i f s) v)⟩
  | .eval (.load f s) v, _, _ => jump (some (.eval s (f v)))
  | .eval (.branch f s t) v, _, _ => jump (some (.eval (cond (f v) s t) v))
  | .eval (.goto f) v, _, _ => jump (some (.eval (M (f v)) v))
  | .eval .halt _, _, _ => jump (some .flush)
  | .read (.peek i f s) v, _, w => ⟨0, workAction i none .pos, none, some (.eval s (f v (w i)))⟩
  | .read (.pop i f s) v, _, w =>
    ⟨0, workAction i (finishPop (w i)).1 (finishPop (w i)).2, none, some (.eval s (f v (w i)))⟩
  | .read _ _, _, _ => jump none

/- The unrestricted interpreter. Only finitely many controls are used by a finite program. -/
def machine : MultiTapeTM k Bool (Control k Λ σ) :=
  MultiTapeTM.ofTr .scan (tr M start initial iIn iOut)

include iIn iOut in
private theorem step_eq {c : Cfg k Bool (Control k Λ σ) input} {q : Control k Λ σ}
    (h : c.state = some q) :
    (machine M start initial iIn iOut).step c = (tr M start initial iIn iOut q c.inputSymbol
      c.workTapeSymbols).apply c := by
  rw [machine, MultiTapeTM.step_of_state h, MultiTapeTM.tr_ofTr]

/- The work tape heads sit at the first blanks above the represented stacks. -/
def Stacks (S : Fin k → List Bool) (c : Cfg k Bool Q input) : Prop :=
  ∀ i, Holds (S i) (c.workTapePos i) (c.workTapes i)

/- The chosen head is one cell left of its usual position, ready to read the top. -/
def AtTop (i : Fin k) (S : Fin k → List Bool) (c : Cfg k Bool Q input) : Prop :=
  ∀ j, Holds (S j) (c.workTapePos j + if j = i then 1 else 0) (c.workTapes j)

@[simp] private theorem int_cast_pos : (SignType.pos.cast : ℤ) = 1 := rfl
@[simp] private theorem int_cast_neg : (SignType.neg.cast : ℤ) = -1 := rfl
@[simp] private theorem int_cast_zero : (SignType.zero.cast : ℤ) = 0 := rfl

private theorem jump_stacks {S : Fin k → List Bool} {c : Cfg k Bool Q input} (q : Option Q)
    (h : Stacks S c) : Stacks S ((jump q).apply c) := by
  intro j
  simpa [Action.apply, jump] using h j

private theorem push_stacks {S : Fin k → List Bool} {c : Cfg k Bool Q input} (h : Stacks S c)
    (i : Fin k) (b : Bool) (m : SignType) (q : Option Q) :
    Stacks (update S i (b :: S i))
      ((⟨m, workAction i (some (some b)) .pos, none, q⟩ : Action k Bool Q).apply c) := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa [Action.apply, workAction] using (push (h i) b)
  · simpa [Action.apply, workAction, update_of_ne hji] using h j

private theorem lower_stacks {S : Fin k → List Bool} {c : Cfg k Bool Q input} (h : Stacks S c)
    (i : Fin k) (q : Option Q) :
    AtTop i S ((⟨0, workAction i none .neg, none, q⟩ : Action k Bool Q).apply c) := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa [Action.apply, workAction] using h i
  · simpa [Action.apply, workAction, update_of_ne hji, hji] using h j

private theorem top_symbol {S : Fin k → List Bool} {i : Fin k} {c : Cfg k Bool Q input}
    (h : AtTop i S c) : c.workTapeSymbols i = (S i).head? := by
  simpa [AtTop, Cfg.workTapeSymbols] using (read_top (h i))

private theorem restore_stacks {S : Fin k → List Bool} {i : Fin k} {c : Cfg k Bool Q input}
    (h : AtTop i S c) (q : Option Q) :
    Stacks S ((⟨0, workAction i none .pos, none, q⟩ : Action k Bool Q).apply c) := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa [Action.apply, workAction] using h i
  · simpa [Action.apply, workAction, update_of_ne hji, hji] using h j

private theorem erase_stacks {S : Fin k → List Bool} {i : Fin k} {c : Cfg k Bool Q input}
    (h : AtTop i S c) {b : Bool} {xs : List Bool} (hi : S i = b :: xs) (o : Option Bool)
    (q : Option Q) : Stacks (update S i xs)
      ((⟨0, workAction i (some none) 0, o, q⟩ : Action k Bool Q).apply c) := by
  intro j
  by_cases hji : j = i
  · subst j
    have hh := h i
    simp only [hi] at hh
    simpa [Action.apply, workAction] using (pop hh)
  · simpa [Action.apply, workAction, update_of_ne hji, hji] using h j

private theorem pop_stacks {S : Fin k → List Bool} {i : Fin k} {c : Cfg k Bool Q input}
    (h : AtTop i S c) (q : Option Q) : Stacks (update S i (S i).tail)
      ((⟨0, workAction i (finishPop (c.workTapeSymbols i)).1 (finishPop (c.workTapeSymbols i)).2,
        none, q⟩ : Action k Bool Q).apply c) := by
  rw [top_symbol h]
  cases hi : S i with
  | nil =>
    have hu : update S i ([] : List Bool) = S := by rw [← hi, update_eq_self]
    simpa only [List.head?_nil, List.tail_nil, finishPop, hu] using restore_stacks h q
  | cons b xs => exact erase_stacks h hi none q

/- The running control at a TM2 step boundary, or the flush control after a TM2 halt. -/
def entry (l : Option Λ) (v : σ) : Control k Λ σ :=
  l.elim .flush (fun a => .eval (M a) v)

/- A TM2 configuration represented at the boundary between interpreter statements. -/
def Represents (d : StackCfg k Λ σ) (c : Cfg k Bool (Control k Λ σ) input) : Prop :=
  c.state = some (entry M d.l d.var) ∧ Stacks d.stk c

/- Maximum number of interpreter transitions on a path through one statement. -/
def cost : Stmt k Λ σ → ℕ
  | .push _ _ s | .load _ s => 1 + cost s
  | .peek _ _ s | .pop _ _ s => 2 + cost s
  | .branch _ s t => 1 + max (cost s) (cost t)
  | .goto _ | .halt => 1

/- The interpreter executes a statement within its static cost, without changing the output. -/
theorem run_stmt (s : Stmt k Λ σ) (v : σ) (S : Fin k → List Bool)
    (c : Cfg k Bool (Control k Λ σ) input) (hq : c.state = some (.eval s v)) (hs : Stacks S c) :
    ∃ t ≤ cost s,
      let d := (machine M start initial iIn iOut).runFrom c t
      Represents M (TM2.stepAux s v S) d ∧ d.output = c.output := by
  let tm := machine M start initial iIn iOut
  change ∃ t ≤ cost s, Represents M (TM2.stepAux s v S) ((tm).runFrom c t) ∧
    ((tm).runFrom c t).output = c.output
  induction s generalizing v S c with
  | push i f s ih =>
    have h := step_eq M start initial iIn iOut hq
    rw [tr] at h
    have hd := push_stacks hs i (f v) 0 (some (.eval s v))
    rw [← h] at hd
    obtain ⟨t, ht, hr, ho⟩ := ih v _ ((tm).step c) (by rw [h]; rfl) hd
    refine ⟨1 + t, Nat.add_le_add_left ht 1, ?_⟩
    rw [MultiTapeTM.runFrom_add]
    exact ⟨hr, ho.trans (by rw [h]; simp [Action.apply])⟩
  | peek i f s ih =>
    have h := step_eq M start initial iIn iOut hq
    rw [tr] at h
    have hd := lower_stacks hs i (some (.read (.peek i f s) v))
    rw [← h] at hd
    have h' := step_eq M start initial iIn iOut (c := (tm).step c)
      (q := .read (.peek i f s) v) (by rw [h]; rfl)
    rw [tr, top_symbol hd] at h'
    have hd' := restore_stacks hd (some (.eval s (f v (S i).head?)))
    rw [← h'] at hd'
    obtain ⟨t, ht, hr, ho⟩ := ih _ S ((tm).step ((tm).step c)) (by rw [h']; rfl) hd'
    refine ⟨2 + t, Nat.add_le_add_left ht 2, ?_⟩
    rw [MultiTapeTM.runFrom_add, show (tm).runFrom c 2 = (tm).step ((tm).step c) from rfl]
    exact ⟨hr, ho.trans (by rw [h', Action.apply_output, h]; simp [Action.apply])⟩
  | pop i f s ih =>
    have h := step_eq M start initial iIn iOut hq
    rw [tr] at h
    have hd := lower_stacks hs i (some (.read (.pop i f s) v))
    rw [← h] at hd
    have h' := step_eq M start initial iIn iOut (c := (tm).step c)
      (q := .read (.pop i f s) v) (by rw [h]; rfl)
    rw [tr] at h'
    have hd' := pop_stacks hd (some (.eval s (f v (((tm).step c).workTapeSymbols i))))
    rw [← h'] at hd'
    obtain ⟨t, ht, hr, ho⟩ := ih _ _ ((tm).step ((tm).step c)) (by rw [h']; rfl) hd'
    refine ⟨2 + t, Nat.add_le_add_left ht 2, ?_⟩
    rw [MultiTapeTM.runFrom_add, show (tm).runFrom c 2 = (tm).step ((tm).step c) from rfl]
    rw [top_symbol hd] at hr
    exact ⟨hr, ho.trans (by rw [h', Action.apply_output, h]; simp [Action.apply])⟩
  | load f s ih =>
    have h := step_eq M start initial iIn iOut hq
    rw [tr] at h
    have hd := jump_stacks (some (.eval s (f v))) hs
    rw [← h] at hd
    obtain ⟨t, ht, hr, ho⟩ := ih _ _ ((tm).step c) (by rw [h]; rfl) hd
    refine ⟨1 + t, Nat.add_le_add_left ht 1, ?_⟩
    rw [MultiTapeTM.runFrom_add]
    exact ⟨hr, ho.trans (by rw [h]; simp [Action.apply, jump])⟩
  | branch f s u ih₁ ih₂ =>
    have h := step_eq M start initial iIn iOut hq
    rw [tr] at h
    have hd := jump_stacks (some (.eval (cond (f v) s u) v)) hs
    rw [← h] at hd
    have hq' : ((tm).step c).state = some (.eval (cond (f v) s u) v) := by rw [h]; rfl
    have ho' : ((tm).step c).output = c.output := by rw [h]; simp [Action.apply, jump]
    cases hf : f v with
    | false =>
      simp only [hf, Bool.cond_false] at hq'
      obtain ⟨t, ht, hr, ho⟩ := ih₂ _ _ ((tm).step c) hq' hd
      refine ⟨1 + t, Nat.add_le_add_left (ht.trans (le_max_right _ _)) 1, ?_⟩
      rw [MultiTapeTM.runFrom_add, TM2.stepAux, hf, Bool.cond_false]
      exact ⟨hr, ho.trans ho'⟩
    | true =>
      simp only [hf, Bool.cond_true] at hq'
      obtain ⟨t, ht, hr, ho⟩ := ih₁ _ _ ((tm).step c) hq' hd
      refine ⟨1 + t, Nat.add_le_add_left (ht.trans (le_max_left _ _)) 1, ?_⟩
      rw [MultiTapeTM.runFrom_add, TM2.stepAux, hf, Bool.cond_true]
      exact ⟨hr, ho.trans ho'⟩
  | goto f =>
    have h := step_eq M start initial iIn iOut hq
    rw [tr] at h
    refine ⟨1, le_rfl, ?_⟩
    change Represents M (TM2.stepAux (.goto f) v S) ((tm).step c) ∧ ((tm).step c).output = c.output
    rw [h]
    exact ⟨⟨rfl, jump_stacks _ hs⟩, by simp [Action.apply, jump]⟩
  | halt =>
    have h := step_eq M start initial iIn iOut hq
    rw [tr] at h
    refine ⟨1, le_rfl, ?_⟩
    change Represents M (TM2.stepAux .halt v S) ((tm).step c) ∧ ((tm).step c).output = c.output
    rw [h]
    exact ⟨⟨rfl, jump_stacks _ hs⟩, by simp [Action.apply, jump]⟩

section Runs

variable [Fintype Λ]

/- A uniform upper bound on the number of tape transitions per TM2 step. -/
def cycleBound : ℕ := Finset.univ.sup fun l => cost (M l)

/- A bounded TM2 run is simulated from a representing configuration, with no output writes. -/
theorem run_le {B : ℕ} {d e : StackCfg k Λ σ}
    (h : MetaMathlibExt.TM2Program.RunLe M B d e)
    (c : Cfg k Bool (Control k Λ σ) input) (hc : Represents M d c) :
    ∃ t ≤ cycleBound M * B,
      let f := (machine M start initial iIn iOut).runFrom c t
      Represents M e f ∧ f.output = c.output := by
  obtain ⟨n, hn, h⟩ := h
  have sim : ∃ t ≤ cycleBound M * n,
      let f := (machine M start initial iIn iOut).runFrom c t
      Represents M e f ∧ f.output = c.output := by
    induction n generalizing d c with
    | zero =>
      change some d = some e at h
      cases Option.some.inj h
      exact ⟨0, Nat.zero_le _, hc, rfl⟩
    | succ n ih =>
      unfold MetaMathlibExt.TM2Program.Run at h
      rw [iterate_succ_apply] at h
      change (flip bind (TM2.step M))^[n] (TM2.step M d) = some e at h
      obtain ⟨l, v, S⟩ := d
      cases l with
      | none =>
        change (flip bind (TM2.step M))^[n] none = some e at h
        rw [MetaMathlibExt.TM2Program.iter_none] at h
        contradiction
      | some l =>
        obtain ⟨a, ha, hrep, hout⟩ := run_stmt M start initial iIn iOut (M l) v S c hc.1 hc.2
        obtain ⟨b, hb, hrep', hout'⟩ := ih _ hrep (Nat.le_of_succ_le hn) h
        have hcost : cost (M l) ≤ cycleBound M :=
          Finset.le_sup (f := fun l => cost (M l)) (Finset.mem_univ l)
        refine ⟨a + b, ?_, ?_⟩
        · rw [Nat.mul_succ, Nat.add_comm (cycleBound M * n)]
          exact Nat.add_le_add (ha.trans hcost) hb
        · rw [MultiTapeTM.runFrom_add]
          exact ⟨hrep', hout'.trans hout⟩
  obtain ⟨t, ht, hrep, hout⟩ := sim
  exact ⟨t, ht.trans (Nat.mul_le_mul_left _ hn), hrep, hout⟩

end Runs

section IO

local notation "tm" => machine M start initial iIn iOut

/- An input word on a single designated stack, with all other stacks empty. -/
def loaded (i : Fin k) (xs : List Bool) : Fin k → List Bool := update (fun _ => []) i xs

private theorem input_at {c : Cfg k Bool (Control k Λ σ) input} {j : ℕ}
    (hp : c.inputPos.val = j + 1) (hj : j < input.length) :
    c.inputSymbol = some input[j] := inputSymbolInner j (by omega) hj

private theorem scan_right (r j : ℕ) (c : Cfg k Bool (Control k Λ σ) input)
    (hj : j + r = input.length) (hp : c.inputPos.val = j + 1) (hq : c.state = some .scan)
    (hw : Stacks (fun _ => []) c) :
    let d := (tm).runFrom c r
    d.inputPos.val = input.length + 1 ∧ d.state = some .scan ∧
      Stacks (fun _ => []) d ∧ d.output = c.output := by
  induction r generalizing j c with
  | zero =>
    change c.inputPos.val = input.length + 1 ∧ _
    exact ⟨by omega, hq, hw, rfl⟩
  | succ r ih =>
    have hj' : j < input.length := by omega
    have hs := step_eq M start initial iIn iOut hq
    rw [input_at hp hj', tr] at hs
    have hp' : ((tm).step c).inputPos.val = (j + 1) + 1 := by
      rw [hs, Action.apply_inputPos]
      change (moveInputPos c.inputPos .pos).val = _
      rw [moveInputPos_pos_of_ne_right _ (by omega)]
      change c.inputPos.val + 1 = _
      rw [hp]
    have hw' : Stacks (fun _ => []) ((tm).step c) := by
      rw [hs]
      exact jump_stacks (some .scan) hw
    obtain ⟨hp'', hq', hw'', ho⟩ := ih (j + 1) ((tm).step c) (by omega) hp'
      (by rw [hs]; rfl) hw'
    rw [Cslib.Turing.MultiTapeTM.runFrom_succ']
    exact ⟨hp'', hq', hw'', ho.trans (by rw [hs]; simp [Action.apply, jump])⟩

private theorem copy_left (j : ℕ) (c : Cfg k Bool (Control k Λ σ) input)
    (hp : c.inputPos.val = j) (hj : j ≤ input.length) (hq : c.state = some .copy)
    (hw : Stacks (loaded iIn (input.drop j)) c) :
    let d := (tm).runFrom c (j + 1)
    Represents M ⟨some start, initial, loaded iIn input⟩ d ∧ d.output = c.output := by
  induction j generalizing c with
  | zero =>
    have hs := step_eq M start initial iIn iOut hq
    rw [inputSymbol_eq_none_of_boundary (Or.inl hp), tr] at hs
    change Represents M ⟨some start, initial, loaded iIn input⟩ ((tm).step c) ∧
      ((tm).step c).output = c.output
    rw [hs]
    exact ⟨⟨rfl, jump_stacks _ hw⟩, by simp [Action.apply, jump]⟩
  | succ j ih =>
    have hj' : j < input.length := by omega
    have hs := step_eq M start initial iIn iOut hq
    rw [input_at hp hj', tr] at hs
    have hp' : ((tm).step c).inputPos.val = j := by
      rw [hs, Action.apply_inputPos]
      change (moveInputPos c.inputPos .neg).val = _
      rw [moveInputPos_neg_of_ne_left _ (fun he => by
        have hz : c.inputPos.val = 0 := (congrArg Fin.val he).trans (Fin.val_zero _)
        omega)]
      change c.inputPos.val - 1 = j
      omega
    have hw' : Stacks (loaded iIn (input.drop j)) ((tm).step c) := by
      rw [hs]
      have hh := push_stacks hw iIn input[j] .neg (some .copy)
      rw [loaded, update_self, update_idem] at hh
      rwa [List.drop_eq_getElem_cons hj']
    obtain ⟨hr, ho⟩ := ih ((tm).step c) hp' (by omega) (by rw [hs]; rfl) hw'
    rw [Cslib.Turing.MultiTapeTM.runFrom_succ']
    exact ⟨hr, ho.trans (by rw [hs]; simp [Action.apply])⟩

/- The real machine initialization copies the input in stack order in `2 * |input| + 2` steps. -/
theorem load_input :
    let d := (tm).runFrom ((tm).initCfg input) (input.length + 1 + (input.length + 1))
    Represents M ⟨some start, initial, loaded iIn input⟩ d ∧ d.output = [] := by
  let c := (tm).initCfg input
  have hpos : c.inputPos.val = 1 := by
    change 1 % (input.length + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hwork : Stacks (fun _ => []) c := fun _ => holds_empty _
  obtain ⟨hp, hq, hw, ho⟩ := scan_right M start initial iIn iOut input.length 0 c
    (Nat.zero_add _) hpos rfl hwork
  let d := (tm).runFrom c input.length
  change d.inputPos.val = input.length + 1 at hp
  have hs := step_eq M start initial iIn iOut hq
  change (tm).step d =
    (tr M start initial iIn iOut .scan d.inputSymbol d.workTapeSymbols).apply d at hs
  rw [inputSymbol_eq_none_of_boundary (Or.inr hp), tr] at hs
  have hp' : ((tm).step d).inputPos.val = input.length := by
    rw [hs, Action.apply_inputPos]
    change (moveInputPos d.inputPos .neg).val = _
    rw [moveInputPos_neg_of_ne_left _ (fun he => by
      have hz : d.inputPos.val = 0 := (congrArg Fin.val he).trans (Fin.val_zero _)
      omega)]
    change d.inputPos.val - 1 = _
    omega
  have hw' : Stacks (loaded iIn (input.drop input.length)) ((tm).step d) := by
    rw [hs, List.drop_length, loaded, update_eq_self]
    exact jump_stacks (some .copy) hw
  obtain ⟨hr, ho'⟩ := copy_left M start initial iIn iOut input.length ((tm).step d) hp' le_rfl
    (by rw [hs]; rfl) hw'
  change Represents M _ ((tm).runFrom c (input.length + 1 + (input.length + 1))) ∧
    ((tm).runFrom c (input.length + 1 + (input.length + 1))).output = []
  rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_succ c input.length]
  exact ⟨hr, ho'.trans ((by rw [hs]; simp [Action.apply, jump] :
    ((tm).step d).output = d.output).trans ho)⟩

/- The output stack is emitted in list order, halting after two transitions per bit and two more
for the final blank. -/
theorem flush_output (S : Fin k → List Bool) (xs : List Bool)
    (c : Cfg k Bool (Control k Λ σ) input) (hq : c.state = some .flush)
    (hw : Stacks S c) (hx : S iOut = xs) :
    let d := (tm).runFrom c (2 * xs.length + 2)
    d.Halted ∧ d.output = c.output ++ xs := by
  induction xs generalizing c S with
  | nil =>
    have h₁ := step_eq M start initial iIn iOut hq
    rw [tr] at h₁
    have hh := lower_stacks hw iOut (some .emit)
    rw [← h₁] at hh
    have h₂ := step_eq M start initial iIn iOut (c := (tm).step c) (q := .emit)
      (by rw [h₁]; rfl)
    rw [tr, top_symbol hh, hx] at h₂
    change ((tm).step ((tm).step c)).Halted ∧ ((tm).step ((tm).step c)).output = _
    rw [h₂]
    refine ⟨rfl, ?_⟩
    simp [Action.apply, jump, h₁]
  | cons b xs ih =>
    have h₁ := step_eq M start initial iIn iOut hq
    rw [tr] at h₁
    have hh := lower_stacks hw iOut (some .emit)
    rw [← h₁] at hh
    have h₂ := step_eq M start initial iIn iOut (c := (tm).step c) (q := .emit)
      (by rw [h₁]; rfl)
    rw [tr, top_symbol hh, hx, List.head?_cons] at h₂
    have hw' := erase_stacks hh hx (some b) (some .flush)
    rw [← h₂] at hw'
    obtain ⟨halted, out⟩ := ih _ ((tm).step ((tm).step c)) (by rw [h₂]; rfl)
      hw' (update_self _ _ _)
    rw [show 2 * (b :: xs).length + 2 = 2 + (2 * xs.length + 2) by simp; omega,
      MultiTapeTM.runFrom_add]
    refine ⟨halted, out.trans ?_⟩
    rw [h₂, Action.apply_output, h₁]
    simp [Action.apply, List.append_assoc]

end IO

end Cslib.Complexity.TM2ToMultiTape

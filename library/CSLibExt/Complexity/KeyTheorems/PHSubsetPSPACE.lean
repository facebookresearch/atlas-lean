/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The polynomial hierarchy is contained in PSPACE

Source:
L. J. Stockmeyer, "The polynomial-time hierarchy", Theoretical Computer Science 3 (1977), 1-22;
S. Arora and B. Barak, Computational Complexity: A Modern Approach, 2009, Theorem 5.4.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2MultiTapeFinite
import MathlibExt.Computability.TuringMachine.Program

/-!
# The polynomial hierarchy is contained in PSPACE

This module proves `ph_subset_pspace`: every decision problem in the polynomial hierarchy `PH`
belongs to `PSPACE`, the class of problems decided by a deterministic multi-tape machine in
polynomial space.

A `Σ_k^p` problem is given by a witness bound `p` and a polynomial-time verifier, a multi-stack
machine with input and output alphabets each equivalent to `Bool` and arbitrary auxiliary
stack alphabets. The decider uses binary stacks. It first computes `p(|x|)` in unary by
Horner's rule. It then enumerates the witnesses
of every quantifier level depth first, keeping only the current witness and a depth counter per
level, and combines the answers by disjunction on existential levels and conjunction on
universal levels. At the leaves it writes the encoding of the input and the current witnesses
onto the verifier's input stack, runs the verifier on binary copies of its stacks (one copy per
bit of a fixed-width code for the input symbols and the finitely many symbols the verifier
can push), and reads back the answer.

The run of the decider is cut into chunks of polynomial length at whose ends every stack has
polynomial height. The binary multi-stack interpreter on multi-tape machines keeps every work
tape head at a fixed offset from the height of its stack at the end of each simulated step and
moves each head by at most one cell per step. So the multi-tape decider visits polynomially many
cells, although its running time can be exponential.

## Main results

- `ph_subset_pspace`: `PH ⊆ PSPACE`.

## References

- L. J. Stockmeyer, "The polynomial-time hierarchy", *Theoretical Computer Science* 3 (1977),
  1-22.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Theorem 5.4.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PHSubsetPSPACE

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-! ### Chunked runs of multi-stack machines -/

section Chunk

open _root_.Turing

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/- A run cut into chunks of at most `D` steps, with every stack of length at most `H` at every
cut point. -/
private inductive ChunkRun (M : Λ → TM2.Stmt Γ Λ σ) (D H : ℕ) :
    TM2.Cfg Γ Λ σ → TM2.Cfg Γ Λ σ → Prop
  | refl (c : TM2.Cfg Γ Λ σ) : (∀ q, (c.stk q).length ≤ H) → ChunkRun M D H c c
  | step {c d e : TM2.Cfg Γ Λ σ} (n : ℕ) : n ≤ D → MetaMathlibExt.TM2Program.Run M n c d →
      (∀ q, (c.stk q).length ≤ H) → ChunkRun M D H d e → ChunkRun M D H c e

private theorem ChunkRun.trans {M : Λ → TM2.Stmt Γ Λ σ} {D H : ℕ} {c d e : TM2.Cfg Γ Λ σ}
    (h₁ : ChunkRun M D H c d) (h₂ : ChunkRun M D H d e) : ChunkRun M D H c e := by
  induction h₁ with
  | refl _ _ => exact h₂
  | step n hn hr hb _ ih => exact .step n hn hr hb (ih h₂)

private theorem ChunkRun.single {M : Λ → TM2.Stmt Γ Λ σ} {D H n : ℕ} {c d : TM2.Cfg Γ Λ σ}
    (hr : MetaMathlibExt.TM2Program.Run M n c d) (hn : n ≤ D)
    (hc : ∀ q, (c.stk q).length ≤ H) (hd : ∀ q, (d.stk q).length ≤ H) : ChunkRun M D H c d :=
  .step n hn hr hc (.refl d hd)

/- Rename the stacks of a statement on binary stacks along an equivalence. -/
private def renS {K' : Type} (e : K ≃ K') :
    TM2.Stmt (fun _ : K => Bool) Λ σ → TM2.Stmt (fun _ : K' => Bool) Λ σ
  | .push q f s => .push (e q) f (renS e s)
  | .peek q f s => .peek (e q) f (renS e s)
  | .pop q f s => .pop (e q) f (renS e s)
  | .load f s => .load f (renS e s)
  | .branch f s t => .branch f (renS e s) (renS e t)
  | .goto f => .goto f
  | .halt => .halt

/- A configuration with renamed stacks. -/
private def renC {K' : Type} (e : K ≃ K') (c : TM2.Cfg (fun _ : K => Bool) Λ σ) :
    TM2.Cfg (fun _ : K' => Bool) Λ σ := ⟨c.l, c.var, c.stk ∘ e.symm⟩

private theorem update_comp_symm {K' : Type} [DecidableEq K'] (e : K ≃ K')
    (S : K → List Bool) (q : K) (l : List Bool) :
    Function.update (S ∘ e.symm) (e q) l = Function.update S q l ∘ e.symm := by
  funext h
  by_cases hh : h = e q
  · subst hh; simp
  · have : e.symm h ≠ q := fun h' => hh (by rw [← h']; simp)
    simp [Function.update_of_ne hh, Function.update_of_ne this]

private theorem stepAux_renS {K' : Type} [DecidableEq K'] (e : K ≃ K')
    (s : TM2.Stmt (fun _ : K => Bool) Λ σ) (v : σ) (S : K → List Bool) :
    TM2.stepAux (renS e s) v (S ∘ e.symm) = renC e (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push q f s ih =>
    simp only [renS, TM2.stepAux]
    rw [show (S ∘ e.symm) (e q) = S q by simp, update_comp_symm, ih]
  | peek q f s ih =>
    simp only [renS, TM2.stepAux]
    rw [show (S ∘ e.symm) (e q) = S q by simp, ih]
  | pop q f s ih =>
    simp only [renS, TM2.stepAux]
    rw [show (S ∘ e.symm) (e q) = S q by simp, update_comp_symm, ih]
  | load f s ih => exact ih _ _
  | branch f s t ih₁ ih₂ =>
    simp only [renS, TM2.stepAux]
    cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => rfl
  | halt => rfl

private theorem iterate_renS {K' : Type} [DecidableEq K'] (e : K ≃ K')
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ) (n : ℕ) :
    ∀ c, (flip bind (TM2.step fun l => renS e (M l)))^[n] (some (renC e c)) =
      ((flip bind (TM2.step M))^[n] (some c)).map (renC e) := by
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      change (flip bind (TM2.step fun l => renS e (M l)))^[n] none = Option.map _
        ((flip bind (TM2.step M))^[n] none)
      rw [MetaMathlibExt.TM2Program.iter_none, MetaMathlibExt.TM2Program.iter_none]
      rfl
    | some l =>
      change (flip bind (TM2.step fun l => renS e (M l)))^[n]
          (some (TM2.stepAux (renS e (M l)) v (S ∘ e.symm))) =
        Option.map _ ((flip bind (TM2.step M))^[n] (some (TM2.stepAux (M l) v S)))
      rw [stepAux_renS, ih]

private theorem ChunkRun.ren {K' : Type} [DecidableEq K'] (e : K ≃ K')
    {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ} {D H : ℕ} {c d : TM2.Cfg (fun _ : K => Bool) Λ σ}
    (h : ChunkRun M D H c d) : ChunkRun (fun l => renS e (M l)) D H (renC e c) (renC e d) := by
  induction h with
  | refl c hc => exact .refl _ (fun q => hc (e.symm q))
  | step n hn hr hb _ ih =>
    refine .step n hn ?_ (fun q => hb (e.symm q)) ih
    unfold MetaMathlibExt.TM2Program.Run at hr ⊢
    rw [iterate_renS, hr]
    rfl

end Chunk

/-! ### Space of the binary multi-stack interpreter -/

section Space

open _root_.Turing Function Cslib.Complexity.TM2ToMultiTape

variable {k : ℕ} {Λ σ : Type}
variable {input : List Bool} {Q : Type}

@[simp] private theorem cast_pos' : (SignType.pos.cast : ℤ) = 1 := rfl
@[simp] private theorem cast_neg' : (SignType.neg.cast : ℤ) = -1 := rfl
@[simp] private theorem cast_zero' : (SignType.zero.cast : ℤ) = 0 := rfl

/- Represented stacks, with every head at a fixed offset from the height of its stack. -/
private def SP (S : Fin k → List Bool) (δ : Fin k → ℤ) (c : Cfg k Bool Q input) : Prop :=
  Stacks S c ∧ ∀ i, c.workTapePos i = (S i).length + δ i

/- The chosen head is one cell below its usual position. -/
private def TP (i : Fin k) (S : Fin k → List Bool) (δ : Fin k → ℤ) (c : Cfg k Bool Q input) :
    Prop :=
  AtTop i S c ∧ ∀ j, c.workTapePos j + (if j = i then 1 else 0) = (S j).length + δ j

private theorem stepEq (M : Λ → Stmt k Λ σ) (start : Λ) (initial : σ) (iIn iOut : Fin k)
    {c : Cfg k Bool (Control k Λ σ) input} {q : Control k Λ σ}
    (h : c.state = some q) :
    (machine M start initial iIn iOut).step c = (tr M start initial iIn iOut q c.inputSymbol
      c.workTapeSymbols).apply c := by
  rw [machine, MultiTapeTM.step_of_state h, MultiTapeTM.tr_ofTr]

private theorem jumpSP {S : Fin k → List Bool} {δ : Fin k → ℤ} {c : Cfg k Bool Q input}
    (q : Option Q) (h : SP S δ c) : SP S δ ((jump q).apply c) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simpa [Action.apply, jump] using h.1 j
  · simpa [Action.apply, jump] using h.2 j

private theorem pushSP {S : Fin k → List Bool} {δ : Fin k → ℤ} {c : Cfg k Bool Q input}
    (h : SP S δ c) (i : Fin k) (b : Bool) (m : SignType) (q : Option Q) :
    SP (update S i (b :: S i)) δ
      ((⟨m, workAction i (some (some b)) .pos, none, q⟩ : Action k Bool Q).apply c) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · by_cases hji : j = i
    · subst j
      simpa [Action.apply, workAction] using Cslib.Complexity.ClosestWorkTape.push (h.1 i) b
    · simpa [Action.apply, workAction, update_of_ne hji] using h.1 j
  · by_cases hji : j = i
    · subst j
      simp only [Action.apply, workAction, update_self, h.2 i, List.length_cons,
        SignType.pos_eq_one, SignType.coe_one]
      push_cast
      ring
    · simpa [Action.apply, workAction, update_of_ne hji] using h.2 j

private theorem lowerTP {S : Fin k → List Bool} {δ : Fin k → ℤ} {c : Cfg k Bool Q input}
    (h : SP S δ c) (i : Fin k) (q : Option Q) :
    TP i S δ ((⟨0, workAction i none .neg, none, q⟩ : Action k Bool Q).apply c) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · by_cases hji : j = i
    · subst j
      simpa [Action.apply, workAction] using h.1 i
    · simpa [Action.apply, workAction, update_of_ne hji, hji] using h.1 j
  · by_cases hji : j = i
    · subst j
      simp only [Action.apply, workAction, update_self, ite_true, ← h.2 i]
      simp
    · simpa [Action.apply, workAction, update_of_ne hji, hji] using h.2 j

private theorem topSym {S : Fin k → List Bool} {δ : Fin k → ℤ} {i : Fin k}
    {c : Cfg k Bool Q input} (h : TP i S δ c) : c.workTapeSymbols i = (S i).head? := by
  simpa [AtTop, Cfg.workTapeSymbols] using
    (Cslib.Complexity.ClosestWorkTape.read_top (h.1 i))

private theorem restoreSP {S : Fin k → List Bool} {δ : Fin k → ℤ} {i : Fin k}
    {c : Cfg k Bool Q input} (h : TP i S δ c) (q : Option Q) :
    SP S δ ((⟨0, workAction i none .pos, none, q⟩ : Action k Bool Q).apply c) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · by_cases hji : j = i
    · subst j
      simpa [Action.apply, workAction] using h.1 i
    · simpa [Action.apply, workAction, update_of_ne hji, hji] using h.1 j
  · by_cases hji : j = i
    · subst j
      have := h.2 i
      simp only [ite_true] at this
      simp only [Action.apply, workAction, update_self, ← this]
      simp
    · simpa [Action.apply, workAction, update_of_ne hji, hji] using h.2 j

private theorem eraseSP {S : Fin k → List Bool} {δ : Fin k → ℤ} {i : Fin k}
    {c : Cfg k Bool Q input} (h : TP i S δ c) {b : Bool} {xs : List Bool} (hi : S i = b :: xs)
    (o : Option Bool) (q : Option Q) : SP (update S i xs) δ
      ((⟨0, workAction i (some none) 0, o, q⟩ : Action k Bool Q).apply c) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · by_cases hji : j = i
    · subst j
      have hh := h.1 i
      simp only [hi] at hh
      simpa [Action.apply, workAction] using Cslib.Complexity.ClosestWorkTape.pop hh
    · simpa [Action.apply, workAction, update_of_ne hji, hji] using h.1 j
  · by_cases hji : j = i
    · subst j
      have := h.2 i
      simp only [ite_true, hi, List.length_cons] at this
      simp only [Action.apply, workAction, update_self, SignType.coe_zero]
      push_cast at this ⊢
      linarith
    · simpa [Action.apply, workAction, update_of_ne hji, hji] using h.2 j

private theorem popSP {S : Fin k → List Bool} {δ : Fin k → ℤ} {i : Fin k}
    {c : Cfg k Bool Q input} (h : TP i S δ c) (q : Option Q) : SP (update S i (S i).tail) δ
      ((⟨0, workAction i (finishPop (c.workTapeSymbols i)).1 (finishPop (c.workTapeSymbols i)).2,
        none, q⟩ : Action k Bool Q).apply c) := by
  rw [topSym h]
  cases hi : S i with
  | nil =>
    have hu : update S i ([] : List Bool) = S := by rw [← hi, update_eq_self]
    simpa only [List.head?_nil, List.tail_nil, finishPop, hu] using restoreSP h q
  | cons b xs => exact eraseSP h hi none q

/- One interpreted statement, with head offsets preserved. -/
private theorem runStmtSP (M : Λ → Stmt k Λ σ) (start : Λ) (initial : σ) (iIn iOut : Fin k)
    (s : Stmt k Λ σ) (v : σ) (S : Fin k → List Bool) (δ : Fin k → ℤ)
    (c : Cfg k Bool (Control k Λ σ) input) (hq : c.state = some (.eval s v)) (hs : SP S δ c) :
    ∃ t ≤ cost s,
      let d := (machine M start initial iIn iOut).runFrom c t
      d.state = some (entry M (TM2.stepAux s v S).l (TM2.stepAux s v S).var) ∧
        SP (TM2.stepAux s v S).stk δ d ∧ d.output = c.output := by
  let tm := machine M start initial iIn iOut
  change ∃ t ≤ cost s, ((tm).runFrom c t).state = _ ∧ SP _ δ ((tm).runFrom c t) ∧
    ((tm).runFrom c t).output = c.output
  induction s generalizing v S c with
  | push i f s ih =>
    have h := stepEq M start initial iIn iOut hq
    rw [tr] at h
    have hd := pushSP hs i (f v) 0 (some (.eval s v))
    rw [← h] at hd
    obtain ⟨t, ht, hr, hp, ho⟩ := ih v _ ((tm).step c) (by rw [h]; rfl) hd
    refine ⟨1 + t, Nat.add_le_add_left ht 1, ?_⟩
    rw [MultiTapeTM.runFrom_add]
    exact ⟨hr, hp, ho.trans (by rw [h]; simp [Action.apply])⟩
  | peek i f s ih =>
    have h := stepEq M start initial iIn iOut hq
    rw [tr] at h
    have hd := lowerTP hs i (some (.read (.peek i f s) v))
    rw [← h] at hd
    have h' := stepEq M start initial iIn iOut (c := (tm).step c)
      (q := .read (.peek i f s) v) (by rw [h]; rfl)
    rw [tr, topSym hd] at h'
    have hd' := restoreSP hd (some (.eval s (f v (S i).head?)))
    rw [← h'] at hd'
    obtain ⟨t, ht, hr, hp, ho⟩ := ih _ S ((tm).step ((tm).step c)) (by rw [h']; rfl) hd'
    refine ⟨2 + t, Nat.add_le_add_left ht 2, ?_⟩
    rw [MultiTapeTM.runFrom_add, show (tm).runFrom c 2 = (tm).step ((tm).step c) from rfl]
    exact ⟨hr, hp, ho.trans (by rw [h', Action.apply_output, h]; simp [Action.apply])⟩
  | pop i f s ih =>
    have h := stepEq M start initial iIn iOut hq
    rw [tr] at h
    have hd := lowerTP hs i (some (.read (.pop i f s) v))
    rw [← h] at hd
    have h' := stepEq M start initial iIn iOut (c := (tm).step c)
      (q := .read (.pop i f s) v) (by rw [h]; rfl)
    rw [tr] at h'
    have hd' := popSP hd (some (.eval s (f v (((tm).step c).workTapeSymbols i))))
    rw [← h'] at hd'
    obtain ⟨t, ht, hr, hp, ho⟩ := ih _ _ ((tm).step ((tm).step c)) (by rw [h']; rfl) hd'
    refine ⟨2 + t, Nat.add_le_add_left ht 2, ?_⟩
    rw [MultiTapeTM.runFrom_add, show (tm).runFrom c 2 = (tm).step ((tm).step c) from rfl]
    rw [topSym hd] at hr hp
    exact ⟨hr, hp, ho.trans (by rw [h', Action.apply_output, h]; simp [Action.apply])⟩
  | load f s ih =>
    have h := stepEq M start initial iIn iOut hq
    rw [tr] at h
    have hd := jumpSP (some (.eval s (f v))) hs
    rw [← h] at hd
    obtain ⟨t, ht, hr, hp, ho⟩ := ih _ _ ((tm).step c) (by rw [h]; rfl) hd
    refine ⟨1 + t, Nat.add_le_add_left ht 1, ?_⟩
    rw [MultiTapeTM.runFrom_add]
    exact ⟨hr, hp, ho.trans (by rw [h]; simp [Action.apply, jump])⟩
  | branch f s u ih₁ ih₂ =>
    have h := stepEq M start initial iIn iOut hq
    rw [tr] at h
    have hd := jumpSP (some (.eval (cond (f v) s u) v)) hs
    rw [← h] at hd
    have hq' : ((tm).step c).state = some (.eval (cond (f v) s u) v) := by rw [h]; rfl
    have ho' : ((tm).step c).output = c.output := by rw [h]; simp [Action.apply, jump]
    cases hf : f v with
    | false =>
      simp only [hf, Bool.cond_false] at hq' hd
      obtain ⟨t, ht, hr, hp, ho⟩ := ih₂ _ _ ((tm).step c) hq' hd
      refine ⟨1 + t, Nat.add_le_add_left (ht.trans (le_max_right _ _)) 1, ?_⟩
      rw [MultiTapeTM.runFrom_add, TM2.stepAux, hf, Bool.cond_false]
      exact ⟨hr, hp, ho.trans ho'⟩
    | true =>
      simp only [hf, Bool.cond_true] at hq' hd
      obtain ⟨t, ht, hr, hp, ho⟩ := ih₁ _ _ ((tm).step c) hq' hd
      refine ⟨1 + t, Nat.add_le_add_left (ht.trans (le_max_left _ _)) 1, ?_⟩
      rw [MultiTapeTM.runFrom_add, TM2.stepAux, hf, Bool.cond_true]
      exact ⟨hr, hp, ho.trans ho'⟩
  | goto f =>
    have h := stepEq M start initial iIn iOut hq
    rw [tr] at h
    refine ⟨1, le_rfl, ?_⟩
    change ((tm).step c).state = _ ∧ SP _ δ ((tm).step c) ∧ ((tm).step c).output = c.output
    rw [h]
    exact ⟨rfl, jumpSP _ hs, by simp [Action.apply, jump]⟩
  | halt =>
    have h := stepEq M start initial iIn iOut hq
    rw [tr] at h
    refine ⟨1, le_rfl, ?_⟩
    change ((tm).step c).state = _ ∧ SP _ δ ((tm).step c) ∧ ((tm).step c).output = c.output
    rw [h]
    exact ⟨rfl, jumpSP _ hs, by simp [Action.apply, jump]⟩

/- A head moves by at most one cell per step. -/
private theorem pos_step {Q : Type} (tm : MultiTapeTM k Bool Q) (c : Cfg k Bool Q input)
    (i : Fin k) : |(tm.step c).workTapePos i - c.workTapePos i| ≤ 1 := by
  cases h : c.state with
  | none => rw [MultiTapeTM.step_of_halt h]; simp
  | some q => rw [MultiTapeTM.step_of_state h]; exact workTapePos_apply_le _ _ _

private theorem pos_run {Q : Type} (tm : MultiTapeTM k Bool Q) (c : Cfg k Bool Q input)
    (i : Fin k) (t : ℕ) : |(tm.runFrom c t).workTapePos i - c.workTapePos i| ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [MultiTapeTM.runFrom_succ]
    have := pos_step tm (tm.runFrom c t) i
    push_cast
    calc _ ≤ |(tm.step (tm.runFrom c t)).workTapePos i - (tm.runFrom c t).workTapePos i| +
          |(tm.runFrom c t).workTapePos i - c.workTapePos i| := abs_sub_le _ _ _
      _ ≤ 1 + t := by linarith
      _ = t + 1 := by ring

variable [Fintype Λ]

/- An exact TM2 run, with head offsets preserved. -/
private theorem runSP (M : Λ → Stmt k Λ σ) (start : Λ) (initial : σ) (iIn iOut : Fin k)
    {n : ℕ} {d e : StackCfg k Λ σ} (h : MetaMathlibExt.TM2Program.Run M n d e)
    (δ : Fin k → ℤ) (c : Cfg k Bool (Control k Λ σ) input)
    (hc : c.state = some (entry M d.l d.var)) (hs : SP d.stk δ c) :
    ∃ t ≤ cycleBound M * n,
      let f := (machine M start initial iIn iOut).runFrom c t
      f.state = some (entry M e.l e.var) ∧ SP e.stk δ f ∧ f.output = c.output := by
  induction n generalizing d c with
  | zero =>
    change some d = some e at h
    cases Option.some.inj h
    exact ⟨0, Nat.zero_le _, hc, hs, rfl⟩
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
      obtain ⟨a, ha, hrep, hsp, hout⟩ := runStmtSP M start initial iIn iOut (M l) v S δ c hc hs
      obtain ⟨b, hb, hrep', hsp', hout'⟩ := ih h _ hrep hsp
      have hcost : cost (M l) ≤ cycleBound M :=
        Finset.le_sup (f := fun l => cost (M l)) (Finset.mem_univ l)
      refine ⟨a + b, ?_, ?_⟩
      · rw [Nat.mul_succ, Nat.add_comm (cycleBound M * n)]
        exact Nat.add_le_add (ha.trans hcost) hb
      · rw [MultiTapeTM.runFrom_add]
        exact ⟨hrep', hsp', hout'.trans hout⟩

/- A chunked run keeps every head within `B` cells of the origin. -/
private theorem chunkSP (M : Λ → Stmt k Λ σ) (start : Λ) (initial : σ) (iIn iOut : Fin k)
    {D H : ℕ} {d e : StackCfg k Λ σ} (h : ChunkRun M D H d e)
    (δ : Fin k → ℤ) (B : ℤ) (hB : ∀ i, (H : ℤ) + |δ i| + (cycleBound M * D : ℕ) ≤ B)
    (c : Cfg k Bool (Control k Λ σ) input)
    (hc : c.state = some (entry M d.l d.var)) (hs : SP d.stk δ c) :
    ∃ t, let f := (machine M start initial iIn iOut).runFrom c t
      f.state = some (entry M e.l e.var) ∧ SP e.stk δ f ∧ f.output = c.output ∧
      ∀ s ≤ t, ∀ i, |((machine M start initial iIn iOut).runFrom c s).workTapePos i| ≤ B := by
  induction h generalizing c with
  | refl d hd =>
    refine ⟨0, hc, hs, rfl, fun s hs' i => ?_⟩
    obtain rfl : s = 0 := by omega
    rw [Cslib.Turing.MultiTapeTM.runFrom_zero, hs.2 i]
    have := hd i
    have := hB i
    have : (0 : ℤ) ≤ ((cycleBound M * D : ℕ) : ℤ) := by positivity
    calc |((d.stk i).length : ℤ) + δ i| ≤ |((d.stk i).length : ℤ)| + |δ i| := abs_add_le _ _
      _ ≤ B := by rw [abs_of_nonneg (by positivity)]; push_cast at *; linarith
  | step n hn hr hb _ ih =>
    obtain ⟨t₁, ht₁, hrep, hsp, hout⟩ := runSP M start initial iIn iOut hr δ c hc hs
    obtain ⟨t₂, hrep', hsp', hout', hpos⟩ := ih _ hrep hsp
    refine ⟨t₁ + t₂, ?_, ?_, ?_, fun s hs' i => ?_⟩
    · rw [MultiTapeTM.runFrom_add]; exact hrep'
    · rw [MultiTapeTM.runFrom_add]; exact hsp'
    · rw [MultiTapeTM.runFrom_add]; exact hout'.trans hout
    · rcases le_or_gt s t₁ with hst | hst
      · have h1 := pos_run (machine M start initial iIn iOut) c i s
        have h2 := hb i
        have h3 := hB i
        have h4 : (s : ℤ) ≤ ((cycleBound M * D : ℕ) : ℤ) := by
          have := Nat.mul_le_mul_left (cycleBound M) hn
          push_cast at this ⊢
          omega
        rw [hs.2 i] at h1
        rw [abs_le] at h1 ⊢
        have h5 := abs_le.mp (le_refl |δ i|)
        constructor <;> push_cast at * <;> linarith [neg_abs_le (δ i), le_abs_self (δ i)]
      · obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_lt hst
        have := hpos (s' + 1) (by omega) i
        rwa [show t₁ + s' + 1 = t₁ + (s' + 1) by omega, MultiTapeTM.runFrom_add]

/- A chunked run of a binary multi-stack program from the loaded input to a halt with a single
output bit gives a finite-state multi-tape decider, with the space used bounded in terms of the
chunk length, the stack bound and the input length. -/
private theorem spaceDecider [Finite σ] (M : Λ → Stmt k Λ σ) (start : Λ) (initial : σ)
    (iIn iOut : Fin k) :
    ∃ (N : ℕ) (tm : MultiTapeTM k Bool (Fin N)), ∀ (x : List Bool) (D H : ℕ)
      (d : StackCfg k Λ σ) (b : Bool),
      ChunkRun M D H ⟨some start, initial, loaded iIn x⟩ d → d.l = none → d.stk iOut = [b] →
      tm.Computes x [b] ∧ (∃ T, tm.RunsInTime x T) ∧
        tm.RunsInSpace x (k * (2 * (H + 3 * x.length + 6 + cycleBound M * D) + 1)) := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Live M)
  refine ⟨N, finMachine M start initial iIn iOut e, fun x D H d b h hd hb => ?_⟩
  let m := machine M start initial iIn iOut
  let f := finMachine M start initial iIn iOut e
  let A := x.length + 1 + (x.length + 1)
  let c₀ := m.initCfg x
  let c₁ := m.runFrom c₀ A
  obtain ⟨h₁, o₁⟩ := load_input M start initial iIn iOut (input := x)
  let δ : Fin k → ℤ := fun i => c₁.workTapePos i - ((loaded iIn x i).length : ℤ)
  have hsp : SP (loaded iIn x) δ c₁ := ⟨h₁.2, fun i => by simp [δ]⟩
  have hlen : ∀ i, (loaded iIn x i).length ≤ x.length := fun i => by
    by_cases hi : i = iIn
    · subst hi; simp [loaded]
    · simp [loaded, Function.update_of_ne hi]
  have hδ : ∀ i, |δ i| ≤ (A + x.length : ℕ) := fun i => by
    have h1 : |c₁.workTapePos i - c₀.workTapePos i| ≤ A := pos_run m c₀ i A
    have h2 : c₀.workTapePos i = 0 := rfl
    have h3 := hlen i
    rw [h2, sub_zero] at h1
    rw [abs_le] at h1 ⊢
    simp only [δ]
    push_cast at h1 h3 ⊢
    constructor <;> omega
  let B : ℤ := (H + 3 * x.length + 2 + cycleBound M * D : ℕ)
  have hB : ∀ i, (H : ℤ) + |δ i| + (cycleBound M * D : ℕ) ≤ B := fun i => by
    have := hδ i
    simp only [B, A] at this ⊢
    push_cast at this ⊢
    linarith
  obtain ⟨t, hst, hsp', ho, hpos⟩ := chunkSP M start initial iIn iOut h δ B hB c₁ h₁.1 hsp
  let c₂ := m.runFrom c₁ t
  have hq : c₂.state = some .flush := by
    have : c₂.state = some (entry M d.l d.var) := hst
    rw [this, hd]
    rfl
  obtain ⟨hf, ofinal⟩ := flush_output M start initial iIn iOut _ _ c₂ hq hsp'.1 hb
  have hT : m.runFrom c₀ (A + t + 4) = m.runFrom c₂ 4 := by
    rw [MultiTapeTM.runFrom_add c₀ (A + t) 4, MultiTapeTM.runFrom_add c₀ A t]
  have hhalt : (m.runFrom c₀ (A + t + 4)).Halted := hT ▸ hf
  have hout : (m.runFrom c₀ (A + t + 4)).output = [b] := by
    rw [hT]
    refine ofinal.trans ?_
    rw [show c₂.output = [] from ho.trans o₁, List.nil_append]
  -- every head stays within `B + 4` cells of the origin
  have hall : ∀ n i, |(m.runFrom c₀ n).workTapePos i| ≤ B + 4 := by
    intro n i
    rcases le_or_gt n A with hn | hn
    · have h1 := pos_run m c₀ i n
      have h2 : c₀.workTapePos i = 0 := rfl
      rw [h2, sub_zero] at h1
      have : (n : ℤ) ≤ B := by
        have : n ≤ H + 3 * x.length + 2 + cycleBound M * D := by omega
        simp only [B]
        exact_mod_cast this
      linarith
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_lt hn
    rcases le_or_gt (n' + 1) t with hn' | hn'
    · have := hpos (n' + 1) hn' i
      rw [show A + n' + 1 = A + (n' + 1) by omega, MultiTapeTM.runFrom_add]
      linarith
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn'.le
    have hc₂ : |c₂.workTapePos i| ≤ B := hpos t le_rfl i
    rcases le_or_gt r 4 with hr4 | hr4
    · have h1 := pos_run m c₂ i r
      rw [show A + n' + 1 = A + t + r by omega, MultiTapeTM.runFrom_add c₀ (A + t) r,
        MultiTapeTM.runFrom_add c₀ A t]
      have : |(m.runFrom c₂ r).workTapePos i| ≤ |c₂.workTapePos i| + r := by
        have := abs_sub_abs_le_abs_sub ((m.runFrom c₂ r).workTapePos i) (c₂.workTapePos i)
        linarith
      have : (r : ℤ) ≤ 4 := by exact_mod_cast hr4
      linarith
    · rw [MultiTapeTM.runFrom_eq_of_halt m c₀ (show A + t + 4 ≤ A + n' + 1 by omega) hhalt, hT]
      have h1 := pos_run m c₂ i 4
      have : |(m.runFrom c₂ 4).workTapePos i| ≤ |c₂.workTapePos i| + 4 := by
        have := abs_sub_abs_le_abs_sub ((m.runFrom c₂ 4).workTapePos i) (c₂.workTapePos i)
        push_cast at h1
        linarith
      linarith
  have hsync (n : ℕ) : forgetCfg M e (f.runFrom (f.initCfg x) n) = m.runFrom c₀ n :=
    forget_run M start initial iIn iOut e x n
  have hfh : (f.runFrom (f.initCfg x) (A + t + 4)).Halted := by
    have := congrArg Cfg.state (hsync (A + t + 4))
    rw [hhalt] at this
    simpa [forgetCfg] using this
  refine ⟨⟨A + t + 4, hfh, ?_⟩, ⟨A + t + 4, MultiTapeTM.runsInTime_of_halted hfh⟩, fun p => ?_⟩
  · have := congrArg Cfg.output (hsync (A + t + 4))
    rw [hout] at this
    simpa [forgetCfg] using this
  · let Bn : ℕ := H + 3 * x.length + 6 + cycleBound M * D
    have hBn : B + 4 = (Bn : ℤ) := by simp only [B, Bn]; push_cast; ring
    have hmem : ∀ c ∈ p.toRunPath, ∀ i, c.workTapePos i ∈ window Bn := by
      intro c hc i
      obtain ⟨j, rfl⟩ := hc
      rw [MultiTapeTM.runPath_apply_eq_runFrom, p.head_eq]
      have := congrArg (fun c => c.workTapePos i) (hsync j)
      simp only [forgetCfg, Cfg.mapState_workTapePos] at this
      rw [mem_window, this]
      have h1 := hall j i
      rw [hBn, ← Int.natCast_natAbs] at h1
      exact_mod_cast h1
    refine (MultiTapeNTM.RunPath.space_le_sum_card _ hmem).trans (le_of_eq ?_)
    simp only [card_window, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Bn]

end Space

/-! ### The host machine: stacks, labels and states -/

/- Stacks of the host machine: input, output, a reversed copy of the input, a scratch stack,
four counters for evaluating the witness bound, a depth counter and a witness for every
quantifier level, and the binary copies of the stacks of the embedded verifier. -/
private inductive HK (KR : Type) (W k : ℕ) : Type
  | inp | out | xr | t | a | ad | n | c
  | d (j : Fin k) | w (j : Fin k) | r (q : KR) (i : Fin (W + 1))
  deriving DecidableEq, Fintype

/- Labels of the host machine. -/
private inductive HL (ΛR : Type) (k L : ℕ) : Type
  | cpIn | cnt | cntBack
  | mh (i : Fin L) | mb (i : Fin L) | ml (i : Fin L) | mr (i : Fin L)
  | me (i : Fin L) | md (i : Fin L) | mv (i : Fin L)
  | dist
  | enter (j : Fin k) | node (j : Fin k) | after (j : Fin k) | ret (j : Fin k)
  | lwS (j : Fin k) | lwL (j : Fin k) | lwB (j : Fin k)
  | lxS | lxL | lxB
  | rl (l : ΛR) | leafOut | final
  deriving Fintype

/- States of the host machine: the state of the embedded verifier, a buffer for one encoded
symbol, one accumulator per quantifier level, and a scratch slot for popped bits. -/
private structure HS (σR : Type) (W k : ℕ) : Type where
  v : σR
  u : Fin (W + 1) → Option Bool
  acc : Fin (k + 1) → Bool
  f : Option Bool

private instance {σR : Type} [Inhabited σR] {W k : ℕ} :
    MetaMathlibExt.TM2Program.Flag (HS σR W k) :=
  ⟨fun b => ⟨default, fun _ => none, fun _ => false, some b⟩, fun st => st.f.getD false,
    fun _ => rfl⟩

private abbrev HSt (KR ΛR σR : Type) (W k L : ℕ) :=
  _root_.Turing.TM2.Stmt (fun _ : HK KR W k => Bool) (HL ΛR k L) (HS σR W k)

/-! ### Translating the verifier to binary stacks -/

section Translate

open _root_.Turing Function

variable {KR : Type} [DecidableEq KR] {ΓR : KR → Type} {ΛR σR : Type} {W k L : ℕ}

/- The statement occurrences of a program push the symbol `p` for some state. -/
private def PushIn (p : Σ q, ΓR q) : TM2.Stmt ΓR ΛR σR → Prop
  | .push q f s => (∃ v, p = ⟨q, f v⟩) ∨ PushIn p s
  | .peek _ _ s | .pop _ _ s | .load _ s => PushIn p s
  | .branch _ s t => PushIn p s ∨ PushIn p t
  | .goto _ | .halt => False

omit [DecidableEq KR] in
private theorem pushIn_finite [Finite σR] (s : TM2.Stmt ΓR ΛR σR) :
    {p : Σ q, ΓR q | PushIn p s}.Finite := by
  induction s with
  | push q f s ih =>
    refine ((Set.finite_range fun v => (⟨q, f v⟩ : Σ q, ΓR q)).union ih).subset ?_
    rintro p (⟨v, rfl⟩ | hp)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr hp
  | peek _ _ s ih | pop _ _ s ih | load _ s ih => exact ih
  | branch _ s t ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ | halt => exact Set.finite_empty

/- Push the binary code of a symbol onto the copies `js` of a verifier stack. -/
private def pushChain (code : (Σ q, ΓR q) → Fin (W + 1) → Bool) (q : KR)
    (g : HS σR W k → ΓR q) (js : List (Fin (W + 1))) (cont : HSt KR ΛR σR W k L) :
    HSt KR ΛR σR W k L :=
  js.foldr (fun i c => .push (.r q i) (fun st => code ⟨q, g st⟩ i) c) cont

/- Read (and, if `pop`, remove) the top bits of the copies `js` of a verifier stack into the
buffer. -/
private def readChain (q : KR) (pop : Bool) (js : List (Fin (W + 1)))
    (cont : HSt KR ΛR σR W k L) : HSt KR ΛR σR W k L :=
  js.foldr (fun i c => bif pop then .pop (.r q i) (fun st o => {st with u := update st.u i o}) c
    else .peek (.r q i) (fun st o => {st with u := update st.u i o}) c) cont

/- The stacks after pushing the code of `g` onto the copies `js` of stack `q`. -/
private def pushedS (code : (Σ q, ΓR q) → Fin (W + 1) → Bool) (q : KR) (g : ΓR q)
    (js : List (Fin (W + 1))) (S : HK KR W k → List Bool) : HK KR W k → List Bool
  | .r q' i => if q' = q ∧ i ∈ js then code ⟨q, g⟩ i :: S (.r q' i) else S (.r q' i)
  | h => S h

private theorem stepAux_pushChain (code : (Σ q, ΓR q) → Fin (W + 1) → Bool) (q : KR)
    (g : HS σR W k → ΓR q) (js : List (Fin (W + 1))) (hjs : js.Nodup)
    (cont : HSt KR ΛR σR W k L) (st : HS σR W k) (S : HK KR W k → List Bool) :
    TM2.stepAux (pushChain code q g js cont) st S =
      TM2.stepAux cont st (pushedS code q (g st) js S) := by
  induction js generalizing S with
  | nil =>
    congr 1
    funext h
    cases h <;> simp [pushedS]
  | cons j js ih =>
    rw [List.nodup_cons] at hjs
    simp only [pushChain, List.foldr_cons, TM2.stepAux] at ih ⊢
    rw [ih hjs.2]
    congr 1
    funext h
    cases h with
    | r q' i =>
      by_cases hq : q' = q
      · subst hq
        by_cases hi : i = j
        · subst hi
          simp [pushedS, hjs.1]
        · simp [pushedS, hi]
      · simp [pushedS, hq]
    | _ => simp [pushedS]

/- The stacks after reading the copies `js` of stack `q`. -/
private def readS (q : KR) (pop : Bool) (js : List (Fin (W + 1))) (S : HK KR W k → List Bool) :
    HK KR W k → List Bool
  | .r q' i => if pop ∧ q' = q ∧ i ∈ js then (S (.r q' i)).tail else S (.r q' i)
  | h => S h

private theorem stepAux_readChain (q : KR) (pop : Bool) (js : List (Fin (W + 1)))
    (hjs : js.Nodup) (cont : HSt KR ΛR σR W k L) (st : HS σR W k) (S : HK KR W k → List Bool) :
    TM2.stepAux (readChain q pop js cont) st S =
      TM2.stepAux cont {st with u := fun i => if i ∈ js then (S (.r q i)).head? else st.u i}
        (readS q pop js S) := by
  induction js generalizing st S with
  | nil =>
    have hst : ({st with u := (fun i => if i ∈ ([] : List (Fin (W + 1)))
        then (S (.r q i)).head? else st.u i)} : HS σR W k) = st := by cases st; simp
    rw [hst]
    congr 1
    funext h
    cases h <;> simp [readS]
  | cons j js ih =>
    rw [List.nodup_cons] at hjs
    cases pop with
    | false =>
      simp only [readChain, List.foldr_cons, Bool.cond_false, TM2.stepAux] at ih ⊢
      rw [ih hjs.2]
      have hS : readS q false js S = readS q false (j :: js) S := by
        funext h; cases h <;> simp [readS]
      rw [hS]
      congr 2
      funext i
      by_cases hi : i = j
      · subst hi; simp [hjs.1]
      · simp [hi]
    | true =>
      simp only [readChain, List.foldr_cons, Bool.cond_true, TM2.stepAux] at ih ⊢
      rw [ih hjs.2]
      congr 1
      · congr 1
        funext i
        by_cases hi : i = j
        · subst hi; simp [hjs.1]
        · simp [hi]
      · funext h
        cases h with
        | r q' i =>
          by_cases hq : q' = q
          · subst hq
            by_cases hi : i = j
            · subst hi
              simp [readS, hjs.1]
            · simp [readS, hi]
          · simp [readS, hq]
        | _ => simp [readS]

/- Decoding a buffer back to a symbol of `Sym` on stack `q`. -/
private noncomputable def decodeSym (code : (Σ q, ΓR q) → Fin (W + 1) → Bool)
    (Sym : Set (Σ q, ΓR q)) (q : KR) (u : Fin (W + 1) → Option Bool) : Option (ΓR q) := by
  classical
  exact if h : ∃ g : ΓR q, (⟨q, g⟩ : Σ q, ΓR q) ∈ Sym ∧ u = fun i => some (code ⟨q, g⟩ i)
    then some h.choose else none

omit [DecidableEq KR] in
private theorem decodeSym_eq (code : (Σ q, ΓR q) → Fin (W + 1) → Bool) (Sym : Set (Σ q, ΓR q))
    (hinj : Set.InjOn code Sym) (q : KR) (l : List (ΓR q))
    (hl : ∀ g ∈ l, (⟨q, g⟩ : Σ q, ΓR q) ∈ Sym) :
    decodeSym code Sym q (fun i => (l.map fun g => code ⟨q, g⟩ i).head?) = l.head? := by
  classical
  cases l with
  | nil =>
    have hne : ¬ ∃ g : ΓR q, (⟨q, g⟩ : Σ q, ΓR q) ∈ Sym ∧
        (fun i => (([] : List (ΓR q)).map fun g => code ⟨q, g⟩ i).head?) =
          fun i => some (code ⟨q, g⟩ i) := by
      rintro ⟨g, -, h⟩
      have := congrFun h 0
      simp at this
    unfold decodeSym
    simp only [hne, ↓reduceDIte]
    rfl
  | cons g l =>
    have hg := hl g (by simp)
    have hex : ∃ g' : ΓR q, (⟨q, g'⟩ : Σ q, ΓR q) ∈ Sym ∧
        (fun i => ((g :: l).map fun g => code ⟨q, g⟩ i).head?) =
          fun i => some (code ⟨q, g'⟩ i) := ⟨g, hg, by simp⟩
    unfold decodeSym
    simp only [hex, ↓reduceDIte]
    obtain ⟨hm, he⟩ := hex.choose_spec
    have hc : code ⟨q, g⟩ = code ⟨q, hex.choose⟩ := by
      funext i
      have := congrFun he i
      simpa using this
    have := hinj hg hm hc
    rw [Sigma.mk.inj_iff] at this
    rw [← eq_of_heq this.2]
    rfl

/- The verifier statement compiled onto the binary copies of its stacks. A halt continues at
`leafOut`. -/
private noncomputable def trR (code : (Σ q, ΓR q) → Fin (W + 1) → Bool)
    (Sym : Set (Σ q, ΓR q)) : TM2.Stmt ΓR ΛR σR → HSt KR ΛR σR W k L
  | .push q f s => pushChain code q (fun st => f st.v) (List.finRange (W + 1)) (trR code Sym s)
  | .peek q f s => readChain q false (List.finRange (W + 1))
      (.load (fun st => {st with v := f st.v (decodeSym code Sym q st.u)}) (trR code Sym s))
  | .pop q f s => readChain q true (List.finRange (W + 1))
      (.load (fun st => {st with v := f st.v (decodeSym code Sym q st.u)}) (trR code Sym s))
  | .load f s => .load (fun st => {st with v := f st.v}) (trR code Sym s)
  | .branch f s t => .branch (fun st => f st.v) (trR code Sym s) (trR code Sym t)
  | .goto f => .goto (fun st => .rl (f st.v))
  | .halt => .goto (fun _ => .leafOut)

/- The binary copies hold the codes of the verifier stacks. -/
private def EncR (code : (Σ q, ΓR q) → Fin (W + 1) → Bool) (SR : ∀ q, List (ΓR q))
    (SH : HK KR W k → List Bool) : Prop :=
  ∀ q i, SH (.r q i) = (SR q).map fun g => code ⟨q, g⟩ i

/- Every symbol on a verifier stack lies in `Sym`. -/
private def InSym (Sym : Set (Σ q, ΓR q)) (SR : ∀ q, List (ΓR q)) : Prop :=
  ∀ q, ∀ g ∈ SR q, (⟨q, g⟩ : Σ q, ΓR q) ∈ Sym

/- Two host stack assignments agreeing outside the verifier copies. -/
private def Frame (SH SH' : HK KR W k → List Bool) : Prop :=
  ∀ h, (∀ q i, h ≠ .r q i) → SH' h = SH h

omit [DecidableEq KR] in
private theorem Frame.trans {SH₁ SH₂ SH₃ : HK KR W k → List Bool} (h₁ : Frame SH₁ SH₂)
    (h₂ : Frame SH₂ SH₃) : Frame SH₁ SH₃ := fun h hh => (h₂ h hh).trans (h₁ h hh)

/- The host label of a verifier label; the halt continues at `leafOut`. -/
private def labR : Option ΛR → HL ΛR k L
  | none => .leafOut
  | some l => .rl l

private theorem readS_nonr (q : KR) (pop : Bool) (js : List (Fin (W + 1)))
    (S : HK KR W k → List Bool) (h : HK KR W k) (hh : ∀ q i, h ≠ .r q i) :
    readS q pop js S h = S h := by
  cases h with
  | r q i => exact absurd rfl (hh q i)
  | _ => rfl

private theorem readS_false (q : KR) (js : List (Fin (W + 1))) (S : HK KR W k → List Bool) :
    readS q false js S = S := by
  funext h; cases h <;> simp [readS]

/- One verifier step is one host step. -/
private theorem trR_stepAux (code : (Σ q, ΓR q) → Fin (W + 1) → Bool) (Sym : Set (Σ q, ΓR q))
    (hinj : Set.InjOn code Sym) (s : TM2.Stmt ΓR ΛR σR) (hs : ∀ p, PushIn p s → p ∈ Sym)
    (st : HS σR W k) (SR : ∀ q, List (ΓR q)) (SH : HK KR W k → List Bool)
    (henc : EncR code SR SH) (hin : InSym Sym SR) :
    let e := TM2.stepAux (trR (L := L) code Sym s) st SH
    let d := TM2.stepAux s st.v SR
    e.l = some (labR d.l) ∧ e.var.v = d.var ∧ e.var.acc = st.acc ∧ e.var.f = st.f ∧
      EncR code d.stk e.stk ∧ InSym Sym d.stk ∧ Frame SH e.stk := by
  induction s generalizing st SR SH with
  | push q f s ih =>
    simp only [trR, TM2.stepAux]
    rw [stepAux_pushChain code q _ _ (List.nodup_finRange _)]
    refine ih (fun p hp => hs p (Or.inr hp)) st _ _ (fun q' i => ?_) (fun q' g hg => ?_) |>.imp
      id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp id
        (fun h => h.imp id (fun h' => Frame.trans (fun h hh => ?_) h'))))))
    · by_cases hq : q' = q
      · subst hq
        simp [pushedS, henc q' i]
      · simp [pushedS, hq, henc q' i]
    · by_cases hq : q' = q
      · subst hq
        rw [update_self, List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact hs _ (Or.inl ⟨st.v, rfl⟩)
        · exact hin q' g hg
      · rw [update_of_ne hq] at hg
        exact hin q' g hg
    · cases h with
      | r q i => exact absurd rfl (hh q i)
      | _ => rfl
  | peek q f s ih =>
    simp only [trR, TM2.stepAux]
    rw [stepAux_readChain q false _ (List.nodup_finRange _), readS_false]
    simp only [TM2.stepAux, List.mem_finRange, ite_true]
    have hdec : decodeSym code Sym q (fun i => (SH (.r q i)).head?) = (SR q).head? := by
      simp only [henc q]
      exact decodeSym_eq code Sym hinj q (SR q) (hin q)
    rw [hdec]
    exact ih hs _ SR SH henc hin
  | pop q f s ih =>
    simp only [trR, TM2.stepAux]
    rw [stepAux_readChain q true _ (List.nodup_finRange _)]
    simp only [TM2.stepAux, List.mem_finRange, ite_true]
    have hdec : decodeSym code Sym q (fun i => (SH (.r q i)).head?) = (SR q).head? := by
      simp only [henc q]
      exact decodeSym_eq code Sym hinj q (SR q) (hin q)
    rw [hdec]
    refine ih hs _ _ _ (fun q' i => ?_) (fun q' g hg => ?_) |>.imp
      id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp id
        (fun h => h.imp id (fun h' => Frame.trans (fun h hh => ?_) h'))))))
    · by_cases hq : q' = q
      · subst hq
        simp [readS, henc q' i, List.map_tail]
      · simp [readS, hq, henc q' i]
    · by_cases hq : q' = q
      · subst hq
        rw [update_self] at hg
        exact hin q' g (List.mem_of_mem_tail hg)
      · rw [update_of_ne hq] at hg
        exact hin q' g hg
    · cases h with
      | r q i => exact absurd rfl (hh q i)
      | _ => rfl
  | load f s ih =>
    simp only [trR, TM2.stepAux]
    exact ih hs _ SR SH henc hin
  | branch f s t ih₁ ih₂ =>
    simp only [trR, TM2.stepAux]
    cases f st.v
    · exact ih₂ (fun p hp => hs p (Or.inr hp)) st SR SH henc hin
    · exact ih₁ (fun p hp => hs p (Or.inl hp)) st SR SH henc hin
  | goto f =>
    exact ⟨rfl, rfl, rfl, rfl, henc, hin, fun _ _ => rfl⟩
  | halt =>
    exact ⟨rfl, rfl, rfl, rfl, henc, hin, fun _ _ => rfl⟩

/- A verifier run is a host run of the same length, through the translated statements. -/
private theorem trR_run (code : (Σ q, ΓR q) → Fin (W + 1) → Bool) (Sym : Set (Σ q, ΓR q))
    (hinj : Set.InjOn code Sym) (Rm : ΛR → TM2.Stmt ΓR ΛR σR)
    (hsym : ∀ l p, PushIn p (Rm l) → p ∈ Sym) (M : HL ΛR k L → HSt KR ΛR σR W k L)
    (hM : ∀ l, M (.rl l) = trR code Sym (Rm l)) (n : ℕ) :
    ∀ (c d : TM2.Cfg ΓR ΛR σR), MetaMathlibExt.TM2Program.Run Rm n c d →
      ∀ (st : HS σR W k) (SH : HK KR W k → List Bool), st.v = c.var → EncR code c.stk SH →
      InSym Sym c.stk → ∃ (st' : HS σR W k) (SH' : HK KR W k → List Bool),
        MetaMathlibExt.TM2Program.Run M n ⟨some (labR c.l), st, SH⟩
          ⟨some (labR d.l), st', SH'⟩ ∧ st'.v = d.var ∧ st'.acc = st.acc ∧ st'.f = st.f ∧
        EncR code d.stk SH' ∧ InSym Sym d.stk ∧ Frame SH SH' := by
  induction n with
  | zero =>
    intro c d h st SH hv henc hin
    change some c = some d at h
    cases Option.some.inj h
    exact ⟨st, SH, MetaMathlibExt.TM2Program.Run.zero _, hv, rfl, rfl, henc, hin,
      fun _ _ => rfl⟩
  | succ n ih =>
    intro c d h st SH hv henc hin
    unfold MetaMathlibExt.TM2Program.Run at h
    rw [Function.iterate_succ_apply] at h
    change (flip bind (TM2.step Rm))^[n] (TM2.step Rm c) = some d at h
    obtain ⟨l, v, SR⟩ := c
    cases l with
    | none =>
      change (flip bind (TM2.step Rm))^[n] none = some d at h
      rw [MetaMathlibExt.TM2Program.iter_none] at h
      contradiction
    | some l =>
      change st.v = v at hv
      obtain ⟨hl, hvar, hacc, hf, henc', hin', hfr⟩ :=
        trR_stepAux (L := L) code Sym hinj (Rm l) (hsym l) st SR SH henc hin
      rw [hv] at hl hvar henc' hin'
      have hstep : TM2.step M ⟨some (.rl l), st, SH⟩ =
          some (TM2.stepAux (trR code Sym (Rm l)) st SH) := by
        change some (TM2.stepAux (M (.rl l)) st SH) = _
        rw [hM l]
      generalize TM2.stepAux (trR code Sym (Rm l)) st SH = e at *
      obtain ⟨el, evar, estk⟩ := e
      simp only at hl hvar hacc hf henc' hfr
      subst hl
      obtain ⟨st', SH', hrun, hv', hacc', hf', henc'', hin'', hfr'⟩ :=
        ih _ d h _ _ hvar henc' hin'
      exact ⟨st', SH', MetaMathlibExt.TM2Program.Run.head hstep hrun, hv',
        hacc'.trans hacc, hf'.trans hf, henc'', hin'', hfr.trans hfr'⟩

private theorem pushedS_update (code : (Σ q, ΓR q) → Fin (W + 1) → Bool) (q : KR) (g : ΓR q)
    (js : List (Fin (W + 1))) (S : HK KR W k → List Bool) (h₀ : HK KR W k)
    (hh : ∀ q i, h₀ ≠ .r q i) (l : List Bool) :
    pushedS code q g js (update S h₀ l) = update (pushedS code q g js S) h₀ l := by
  funext h
  cases h with
  | r q' i => simp [pushedS, update_of_ne (Ne.symm (hh q' i))]
  | _ => cases h₀ <;> simp_all [pushedS, update_apply]

end Translate

/-! ### Horner evaluation -/

/- Horner evaluation of a list of coefficients, highest degree first. -/
private def hornerV (n : ℕ) (l : List ℕ) : ℕ := l.foldl (fun acc a => acc * n + a) 0

private theorem foldl_horner_le (n : ℕ) (l : List ℕ) :
    ∀ a, l.foldl (fun acc a => acc * n + a) a ≤ (a + l.sum) * (n + 1) ^ l.length := by
  induction l with
  | nil => intro a; simp
  | cons c l ih =>
    intro a
    rw [List.foldl_cons, List.sum_cons, List.length_cons, pow_succ]
    refine (ih _).trans ?_
    have : a * n + c + l.sum ≤ (a + (c + l.sum)) * (n + 1) := by
      have e : (a + (c + l.sum)) * (n + 1) = a * n + c + l.sum + (a + c * n + l.sum * n) := by
        ring
      omega
    calc (a * n + c + l.sum) * (n + 1) ^ l.length
        ≤ ((a + (c + l.sum)) * (n + 1)) * (n + 1) ^ l.length := Nat.mul_le_mul_right _ this
      _ = (a + (c + l.sum)) * ((n + 1) ^ l.length * (n + 1)) := by ring

private theorem hornerV_le (n : ℕ) (l : List ℕ) : hornerV n l ≤ l.sum * (n + 1) ^ l.length := by
  simpa [hornerV] using foldl_horner_le n l 0

private theorem foldl_horner_range (n : ℕ) (c : ℕ → ℕ) (d : ℕ) :
    ∀ a, ((List.range (d + 1)).reverse.map c).foldl (fun acc a => acc * n + a) a =
      a * n ^ (d + 1) + ∑ i ∈ Finset.range (d + 1), c i * n ^ i := by
  induction d with
  | zero => intro a; simp
  | succ d ih =>
    intro a
    rw [List.range_succ, List.reverse_append, List.map_append, List.foldl_append]
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil]
    rw [ih, Finset.sum_range_succ _ (d + 1)]
    ring

private theorem hornerV_eval (p : Polynomial ℕ) (n : ℕ) :
    hornerV n ((List.range (p.natDegree + 1)).reverse.map p.coeff) = p.eval n := by
  rw [hornerV, foldl_horner_range, Polynomial.eval_eq_sum_range]
  simp

private theorem hornerV_take_succ (n : ℕ) (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    hornerV n (l.take (i + 1)) = hornerV n (l.take i) * n + l[i] := by
  simp only [hornerV, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ### The encoding of a verifier input -/

/- The six bits encoding one witness bit inside a self-delimiting block. -/
private def blk (b : Bool) : List Bool := [true, true, true, b, true, false]

/- The self-delimiting block encoding a bitstring. -/
private def encW (w : List Bool) : List Bool := (w.map blk).flatten ++ [false]

private theorem bitEncode_listBool (w : List Bool) :
    MetaMathlibExt.BitstringEncoding.bitEncode w = (w.map fun b => [true, b, false]).flatten := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [show MetaMathlibExt.BitstringEncoding.bitEncode (b :: w) =
      [true, b, false] ++ MetaMathlibExt.BitstringEncoding.bitEncode w from rfl, ih]
    rfl

private theorem delimit_eq (l : List Bool) :
    MetaMathlibExt.BitstringEncoding.delimit l = (l.map fun c => [true, c]).flatten ++ [false] := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [MetaMathlibExt.BitstringEncoding.delimit, ih]

private theorem delimit_bitEncode (w : List Bool) :
    MetaMathlibExt.BitstringEncoding.delimit (MetaMathlibExt.BitstringEncoding.bitEncode w) =
      encW w := by
  rw [bitEncode_listBool, delimit_eq, encW]
  congr 1
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, ih]
    rfl

private theorem bitEncode_pair (x : List Bool) (l : List (List Bool)) :
    MetaMathlibExt.BitstringEncoding.bitEncode (x, l) = encW x ++ (l.map encW).flatten := by
  rw [show MetaMathlibExt.BitstringEncoding.bitEncode (x, l) =
      MetaMathlibExt.BitstringEncoding.delimit (MetaMathlibExt.BitstringEncoding.bitEncode x) ++
        ((l.map MetaMathlibExt.BitstringEncoding.bitEncode).map
          MetaMathlibExt.BitstringEncoding.delimit).flatten from rfl,
    delimit_bitEncode, List.map_map]
  congr 2
  exact List.map_congr_left (fun w _ => delimit_bitEncode w)

private theorem polyEval_mono (q : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : q.eval n ≤ q.eval m := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial j c =>
    simp only [Polynomial.eval_monomial]
    gcongr

private theorem length_encW (w : List Bool) : (encW w).length = 6 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [encW, List.map_cons, List.flatten_cons, List.length_append,
      List.length_cons] at ih ⊢; simp [blk] at ih ⊢; omega

private theorem length_flatten_encW (b : ℕ) :
    ∀ l : List (List Bool), (∀ w ∈ l, w.length ≤ b) →
      ((l.map encW).flatten).length ≤ l.length * (6 * b + 1) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons w l ih =>
    intro hl
    have h1 := hl w (by simp)
    have h2 := ih (fun v hv => hl v (by simp [hv]))
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_encW,
      List.length_cons]
    nlinarith

/-! ### Enumerating bitstrings of bounded length -/

private theorem exists_split (P : List Bool → Prop) (r : ℕ) (w : List Bool) :
    (∃ u : List Bool, u.length ≤ r + 1 ∧ P (w ++ u)) ↔
      P w ∨ (∃ u : List Bool, u.length ≤ r ∧ P (w ++ [false] ++ u)) ∨
        (∃ u : List Bool, u.length ≤ r ∧ P (w ++ [true] ++ u)) := by
  constructor
  · rintro ⟨u, hu, hp⟩
    rcases u with _ | ⟨c, u⟩
    · exact Or.inl (by simpa using hp)
    · simp only [List.length_cons, Nat.add_le_add_iff_right] at hu
      cases c
      · exact Or.inr (Or.inl ⟨u, hu, by simpa using hp⟩)
      · exact Or.inr (Or.inr ⟨u, hu, by simpa using hp⟩)
  · rintro (hp | ⟨u, hu, hp⟩ | ⟨u, hu, hp⟩)
    · exact ⟨[], by simp, by simpa using hp⟩
    · exact ⟨false :: u, by simpa using hu, by simpa using hp⟩
    · exact ⟨true :: u, by simpa using hu, by simpa using hp⟩

private theorem forall_split (P : List Bool → Prop) (r : ℕ) (w : List Bool) :
    (∀ u : List Bool, u.length ≤ r + 1 → P (w ++ u)) ↔
      P w ∧ (∀ u : List Bool, u.length ≤ r → P (w ++ [false] ++ u)) ∧
        (∀ u : List Bool, u.length ≤ r → P (w ++ [true] ++ u)) := by
  constructor
  · intro h
    refine ⟨by simpa using h [] (by simp), fun u hu => ?_, fun u hu => ?_⟩
    · simpa using h (false :: u) (by simpa using hu)
    · simpa using h (true :: u) (by simpa using hu)
  · rintro ⟨h₀, h₁, h₂⟩ u hu
    rcases u with _ | ⟨c, u⟩
    · simpa using h₀
    · simp only [List.length_cons, Nat.add_le_add_iff_right] at hu
      cases c
      · simpa using h₁ u hu
      · simpa using h₂ u hu

private theorem exists_zero (P : List Bool → Prop) (w : List Bool) :
    (∃ u : List Bool, u.length ≤ 0 ∧ P (w ++ u)) ↔ P w := by
  constructor
  · rintro ⟨u, hu, hp⟩
    rw [Nat.le_zero, List.length_eq_zero_iff] at hu
    simpa [hu] using hp
  · exact fun hp => ⟨[], le_rfl, by simpa using hp⟩

private theorem forall_zero (P : List Bool → Prop) (w : List Bool) :
    (∀ u : List Bool, u.length ≤ 0 → P (w ++ u)) ↔ P w := by
  constructor
  · exact fun h => by simpa using h [] le_rfl
  · intro hp u hu
    rw [Nat.le_zero, List.length_eq_zero_iff] at hu
    simpa [hu] using hp

/-! ### The host program -/

section Program

open _root_.Turing Function MetaMathlibExt.TM2Program

variable {KR ΛR σR : Type} {W k L : ℕ}

/- The bit in the scratch slot. -/
private def bitS (st : HS σR W k) : Bool := st.f.getD false

/- Pop `a` until it is empty, running `body` once per popped bit (stored in the scratch slot). -/
private def loopS (src : HK KR W k) (body : HSt KR ΛR σR W k L → HSt KR ΛR σR W k L)
    (self next : HL ΛR k L) : HSt KR ΛR σR W k L :=
  .pop src (fun st o => {st with f := o})
    (.branch (fun st => st.f.isSome) (body (.goto fun _ => self)) (.goto fun _ => next))

/- The entry label of quantifier level `m`, or of the leaf when `m = k`. -/
private def callL (m : ℕ) : HL ΛR k L :=
  if h : m < k then .enter ⟨m, h⟩ else if h' : 0 < k then .lwS ⟨k - 1, by omega⟩ else .lxS

/- The return label of quantifier level `m - 1` for level `m`, or the final label for `m = 0`. -/
private def exitL (m : ℕ) : HL ΛR k L :=
  if h : 0 < m ∧ m - 1 < k then .after ⟨m - 1, h.2⟩ else .final

/- The label after Horner step `i`. -/
private def hNext (i : ℕ) : HL ΛR k L := if h : i < L then .mh ⟨i, h⟩ else .dist

/- Level `j` is existential when `j` is even. -/
private def isEx (j : Fin k) : Bool := decide (j.val % 2 = 0)

/- Combine the accumulator of level `j` with the value of one witness. -/
private def comb (j : Fin k) (a b : Bool) : Bool := if isEx j then a || b else a && b

/- Running a pop loop to the end. -/
private theorem loopS_run [DecidableEq KR] {M : HL ΛR k L → HSt KR ΛR σR W k L}
    {src : HK KR W k} {body : HSt KR ΛR σR W k L → HSt KR ΛR σR W k L} {self next : HL ΛR k L}
    (hM : M self = loopS src body self next)
    (eff : Bool → (HK KR W k → List Bool) → HK KR W k → List Bool)
    (hbody : ∀ (st : HS σR W k) (b : Bool) S, st.f = some b →
      TM2.stepAux (body (.goto fun _ => self)) st S = ⟨some self, st, eff b S⟩)
    (hcomm : ∀ b S l, eff b (update S src l) = update (eff b S) src l) :
    ∀ (xs : List Bool) (st : HS σR W k) (S : HK KR W k → List Bool), S src = xs →
      Run M (xs.length + 1) ⟨some self, st, S⟩
        ⟨some next, {st with f := none}, xs.foldl (fun S b => eff b S) (update S src [])⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro st S hS
    refine Run.single ?_
    simp [hM, loopS, TM2.stepAux, hS]
  | cons b xs ih =>
    intro st S hS
    have hstep : TM2.step M ⟨some self, st, S⟩ =
        some ⟨some self, {st with f := some b}, eff b (update S src xs)⟩ := by
      simp only [TM2.step, hM, loopS, TM2.stepAux, hS, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true]
      rw [hbody _ b _ rfl]
    have h' := ih {st with f := some b} (eff b (update S src xs))
      (by rw [hcomm, update_self])
    have h := Run.head hstep h'
    have hS' : xs.foldl (fun S b => eff b S) (update (eff b (update S src xs)) src []) =
        (b :: xs).foldl (fun S b => eff b S) (update S src []) := by
      rw [List.foldl_cons, hcomm, update_idem, ← hcomm]
    rw [hS'] at h
    exact h

private theorem foldl_push [DecidableEq KR] (dst : HK KR W k) (xs : List Bool) :
    ∀ S : HK KR W k → List Bool, xs.foldl (fun S b => update S dst (b :: S dst)) S =
      update S dst (xs.reverse ++ S dst) := by
  induction xs with
  | nil => intro S; simp
  | cons b xs ih =>
    intro S
    rw [List.foldl_cons, ih]
    simp [update_idem]

/- A loop moving the bits of `src` onto `dst`, reversing them. -/
private theorem moveLoop_run [DecidableEq KR] {M : HL ΛR k L → HSt KR ΛR σR W k L}
    {src dst : HK KR W k} {self next : HL ΛR k L} (hne : dst ≠ src)
    (hM : M self = loopS src (fun c => .push dst bitS c) self next) (xs : List Bool)
    (st : HS σR W k) (S : HK KR W k → List Bool) (hS : S src = xs) :
    Run M (xs.length + 1) ⟨some self, st, S⟩
      ⟨some next, {st with f := none}, update (update S src []) dst (xs.reverse ++ S dst)⟩ := by
  have h := loopS_run hM (fun b S => update S dst (b :: S dst))
    (fun st b S hb => by simp [TM2.stepAux, bitS, hb])
    (fun b S l => by rw [update_comm hne.symm, update_of_ne hne]) xs st S hS
  rwa [foldl_push, update_of_ne hne] at h

private theorem foldl_push2 [DecidableEq KR] (d₁ d₂ : HK KR W k)
    (hne : d₁ ≠ d₂) (xs : List Bool) :
    ∀ S : HK KR W k → List Bool,
      xs.foldl (fun S b => update (update S d₁ (b :: S d₁)) d₂ (true :: S d₂)) S =
        update (update S d₁ (xs.reverse ++ S d₁)) d₂ (List.replicate xs.length true ++ S d₂) := by
  induction xs with
  | nil => intro S; simp
  | cons b xs ih =>
    intro S
    rw [List.foldl_cons, ih]
    funext h
    by_cases h₂ : h = d₂
    · subst h₂
      simp [List.replicate_succ']
    · by_cases h₁ : h = d₁
      · subst h₁
        simp [update_of_ne h₂]
      · simp [update_of_ne h₂, update_of_ne h₁]

/- The stacks with only the input loaded. -/
private def in0 [DecidableEq KR] (x : List Bool) : HK KR W k → List Bool :=
  update (fun _ => []) .inp x

/- The stacks during the evaluation of the witness bound: the reversed input, its length and the
current Horner value. -/
private def stkH (x : List Bool) (h : ℕ) : HK KR W k → List Bool
  | .xr => x.reverse
  | .n => List.replicate x.length true
  | .a => List.replicate h true
  | _ => []

/- The stacks during the enumeration of witnesses. -/
private def lay (x : List Bool) (ws : Fin k → List Bool) (ds : Fin k → ℕ) (o : List Bool) :
    HK KR W k → List Bool
  | .out => o
  | .xr => x.reverse
  | .n => List.replicate x.length true
  | .d j => List.replicate (ds j) true
  | .w j => (ws j).reverse
  | _ => []

/-! #### The value of a quantifier level -/

private theorem lay_w [DecidableEq KR] (x : List Bool) (ws : Fin k → List Bool) (ds : Fin k → ℕ)
    (o : List Bool) (j : Fin k) (l : List Bool) :
    update (lay (KR := KR) (W := W) x ws ds o) (.w j) l.reverse =
      lay x (update ws j l) ds o := by
  funext h
  cases h with
  | w i =>
    by_cases hi : i = j
    · subst hi; simp [lay]
    · simp [lay, hi]
  | _ => simp [lay]

private theorem lay_d [DecidableEq KR] (x : List Bool) (ws : Fin k → List Bool) (ds : Fin k → ℕ)
    (o : List Bool) (j : Fin k) (r : ℕ) :
    update (lay (KR := KR) (W := W) x ws ds o) (.d j) (List.replicate r true) =
      lay x ws (update ds j r) o := by
  funext h
  cases h with
  | d i =>
    by_cases hi : i = j
    · subst hi; simp [lay]
    · simp [lay, hi]
  | _ => simp [lay]

private theorem lay_bnd (x : List Bool) (ws : Fin k → List Bool) (ds : Fin k → ℕ) (b H : ℕ)
    (hws : ∀ i, (ws i).length ≤ b) (hds : ∀ i, ds i ≤ b) (hH : x.length + b + 1 ≤ H)
    (o : List Bool) (ho : o.length ≤ 1) :
    ∀ q, (lay (KR := KR) (W := W) x ws ds o q).length ≤ H := by
  intro q
  cases q with
  | d i => have := hds i; simp [lay]; omega
  | w i => have := hws i; simp [lay]; omega
  | out => simp [lay]; omega
  | xr => simp [lay]; omega
  | n => simp [lay]; omega
  | _ => simp [lay]

/- The fixed witnesses of the levels above `j`. -/
private def pre (j : ℕ) (ws : Fin k → List Bool) : List (List Bool) := (List.ofFn ws).take j

private theorem pre_update (j : Fin k) (ws : Fin k → List Bool) (w : List Bool) :
    pre j.val (update ws j w) = pre j.val ws := by
  apply List.ext_getElem
  · simp [pre]
  · intro i h₁ h₂
    simp only [pre, List.length_take, List.length_ofFn] at h₁
    simp only [pre, List.getElem_take, List.getElem_ofFn]
    rw [update_of_ne]
    intro h
    rw [Fin.ext_iff] at h
    simp at h
    omega

private theorem pre_succ (j : Fin k) (ws : Fin k → List Bool) (w : List Bool) :
    pre (j.val + 1) (update ws j w) = pre j.val ws ++ [w] := by
  rw [← pre_update j ws w, pre, pre, List.take_add_one]
  simp [j.isLt]

/- The value of level `j` with the witnesses of the levels above it fixed. -/
private def valP (bf : ℕ → ℕ) (Rf : List Bool × List (List Bool) → Bool) (x : List Bool)
    (ws : Fin k → List Bool) (j : ℕ) : Prop :=
  AltQuant bf (k - j) (decide (j % 2 = 0)) (fun p => Rf (p.1, pre j ws ++ p.2)) x

private theorem valP_succ (bf : ℕ → ℕ) (Rf : List Bool × List (List Bool) → Bool)
    (x : List Bool) (ws : Fin k → List Bool) (j : Fin k) :
    valP bf Rf x ws j.val ↔ if isEx j then
      ∃ u : List Bool, u.length ≤ bf x.length ∧ valP bf Rf x (update ws j u) (j.val + 1)
    else ∀ u : List Bool, u.length ≤ bf x.length → valP bf Rf x (update ws j u) (j.val + 1) := by
  have hk : k - j.val = (k - (j.val + 1)) + 1 := by omega
  have hR (u : List Bool) : (fun p : List Bool × List (List Bool) =>
      Rf (p.1, pre j.val ws ++ u :: p.2)) =
      fun p => Rf (p.1, pre (j.val + 1) (update ws j u) ++ p.2) := by
    funext p
    rw [pre_succ]
    simp
  unfold valP isEx
  rw [hk]
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h
  · have h' : (j.val + 1) % 2 ≠ 0 := by omega
    simp only [h, decide_true, h', decide_false, ite_true, AltQuant, hR]
  · have h' : (j.val + 1) % 2 = 0 := by omega
    simp only [h, h', decide_true, one_ne_zero, decide_false, Bool.false_eq_true, ite_false,
      AltQuant, hR]

/- The accumulated value of a level after enumerating the extensions of `w` by at most `r`
bits. -/
private def AggP (j : Fin k) (A : Prop) (r : ℕ) (V : List Bool → Prop) (w : List Bool) : Prop :=
  if isEx j then (A ∨ ∃ u : List Bool, u.length ≤ r ∧ V (w ++ u))
  else (A ∧ ∀ u : List Bool, u.length ≤ r → V (w ++ u))

private theorem comb_true (j : Fin k) (a b : Bool) :
    comb j a b = true ↔ if isEx j then (a = true ∨ b = true) else (a = true ∧ b = true) := by
  unfold comb
  cases isEx j <;> simp

private theorem agg_zero (j : Fin k) (A B : Prop) (V : List Bool → Prop) (w : List Bool)
    (hB : B ↔ V w) : (if isEx j then A ∨ B else A ∧ B) ↔ AggP j A 0 V w := by
  unfold AggP
  rw [exists_zero, forall_zero, hB]

private theorem agg_step (j : Fin k) (A B : Prop) (r : ℕ) (V : List Bool → Prop) (w : List Bool)
    (hB : B ↔ V w) :
    AggP j (AggP j (if isEx j then A ∨ B else A ∧ B) r V (w ++ [false])) r V (w ++ [true]) ↔
      AggP j A (r + 1) V w := by
  unfold AggP
  rw [exists_split, forall_split, hB]
  generalize (∃ u : List Bool, u.length ≤ r ∧ V (w ++ [false] ++ u)) = E₀
  generalize (∃ u : List Bool, u.length ≤ r ∧ V (w ++ [true] ++ u)) = E₁
  generalize (∀ u : List Bool, u.length ≤ r → V (w ++ [false] ++ u)) = F₀
  generalize (∀ u : List Bool, u.length ≤ r → V (w ++ [true] ++ u)) = F₁
  generalize V w = P
  cases isEx j <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> tauto

variable (R : FinTM2) (W k : ℕ) (cs : List ℕ) (ia : R.Γ R.k₀ ≃ Bool) (oa : R.Γ R.k₁ ≃ Bool)
  (code : (Σ q, R.Γ q) → Fin (W + 1) → Bool) (Sym : Set (Σ q, R.Γ q))

/- Push the code of one input symbol of the verifier. -/
private def pushRI (e : HS R.σ W k → Bool) (cont : HSt R.K R.Λ R.σ W k cs.length) :
    HSt R.K R.Λ R.σ W k cs.length :=
  pushChain code R.k₀ (fun st => ia.symm (e st)) (List.finRange (W + 1)) cont

/- Push the six symbols encoding the bit in the scratch slot, in reverse order. -/
private def emitBit (cont : HSt R.K R.Λ R.σ W k cs.length) : HSt R.K R.Λ R.σ W k cs.length :=
  pushRI R W k cs ia code (fun _ => false) <| pushRI R W k cs ia code (fun _ => true) <|
    pushRI R W k cs ia code bitS <| pushRI R W k cs ia code (fun _ => true) <|
      pushRI R W k cs ia code (fun _ => true) <| pushRI R W k cs ia code (fun _ => true) cont

/- The output bit of the verifier, read from the buffer. -/
private noncomputable def outBit (u : Fin (W + 1) → Option Bool) : Bool :=
  match decodeSym code Sym R.k₁ u with
  | some g => oa g
  | none => false

/- The host program. -/
private noncomputable def prog : HL R.Λ k cs.length → HSt R.K R.Λ R.σ W k cs.length
  | .cpIn => loopS .inp (fun c => .push .xr bitS c) .cpIn .cnt
  | .cnt => loopS .xr (fun c => .push .t bitS (.push .n (fun _ => true) c)) .cnt .cntBack
  | .cntBack => loopS .t (fun c => .push .xr bitS c) .cntBack (hNext 0)
  | .mh i => forHead .a .ad true (.mb i) (.mr i)
  | .mb i => xfer .n [⟨.c, true⟩, ⟨.t, true⟩] (.mb i) (.ml i)
  | .ml i => xfer .t [⟨.n, true⟩] (.ml i) (.mh i)
  | .mr i => xfer .ad [⟨.a, true⟩] (.mr i) (.me i)
  | .me i => emit .c (List.replicate (cs.get i) true) (.md i)
  | .md i => xfer .a [] (.md i) (.mv i)
  | .mv i => xfer .c [⟨.a, true⟩] (.mv i) (hNext (i.val + 1))
  | .dist => xfer .a ((List.finRange k).map fun j => ⟨.d j, true⟩) .dist (callL 0)
  | .enter j => .load (fun st => {st with acc := update st.acc j.castSucc (!isEx j)})
      (.goto fun _ => .node j)
  | .node j => .goto fun _ => callL (j.val + 1)
  | .after j => .load (fun st => {st with acc := (update st.acc j.castSucc
        (comb j (st.acc j.castSucc) (st.acc j.succ)))}) <|
      .pop (.d j) (fun st o => {st with f := o}) <|
        .branch (fun st => st.f.isSome) (.push (.w j) (fun _ => false) (.goto fun _ => .node j))
          (.goto fun _ => .ret j)
  | .ret j => .pop (.w j) (fun st o => {st with f := o}) <|
      .branch (fun st => st.f.isSome)
        (.branch bitS (.push (.d j) (fun _ => true) (.goto fun _ => .ret j))
          (.push (.w j) (fun _ => true) (.goto fun _ => .node j)))
        (.goto fun _ => exitL j.val)
  | .lwS j => pushRI R W k cs ia code (fun _ => false) (.goto fun _ => .lwL j)
  | .lwL j => loopS (.w j) (fun c => .push .t bitS (emitBit R W k cs ia code c)) (.lwL j) (.lwB j)
  | .lwB j => loopS .t (fun c => .push (.w j) bitS c) (.lwB j)
      (if h : 0 < j.val then .lwS ⟨j.val - 1, by omega⟩ else .lxS)
  | .lxS => pushRI R W k cs ia code (fun _ => false) (.goto fun _ => .lxL)
  | .lxL => loopS .xr (fun c => .push .t bitS (emitBit R W k cs ia code c)) .lxL .lxB
  | .lxB => loopS .t (fun c => .push .xr bitS c) .lxB (.rl R.main)
  | .rl l => trR code Sym (R.m l)
  | .leafOut => readChain R.k₁ true (List.finRange (W + 1))
      (.load (fun st => {st with acc := (update st.acc (Fin.last k)
          (outBit R W oa code Sym st.u))})
        (.goto fun _ => exitL k))
  | .final => .push .out (fun st => st.acc 0) .halt

section Correct

/- Copying the input and counting its length. -/
private theorem run_count (x : List Bool) (st : HS R.σ W k) :
    Run (prog R W k cs ia oa code Sym) (3 * (x.length + 1)) ⟨some .cpIn, st, in0 x⟩
      ⟨some (hNext 0), {st with f := none}, stkH x 0⟩ := by
  have r₁ := moveLoop_run (M := prog R W k cs ia oa code Sym) (src := .inp) (dst := .xr)
    (self := .cpIn) (next := .cnt) (by simp) rfl x st (in0 x) (by simp [in0])
  set S₁ := update (update (in0 (KR := R.K) (W := W) (k := k) x) HK.inp []) HK.xr
    (x.reverse ++ in0 (KR := R.K) (W := W) (k := k) x HK.xr) with hS₁
  have r₂ := loopS_run (M := prog R W k cs ia oa code Sym) (src := .xr) (self := .cnt)
    (next := .cntBack) (body := fun c => .push .t bitS (.push .n (fun _ => true) c)) rfl
    (fun b S => update (update S .t (b :: S .t)) .n (true :: S .n))
    (fun st b S hb => by simp [TM2.stepAux, bitS, hb])
    (fun b S l => by
      rw [update_comm (show (HK.n : HK R.K W k) ≠ .xr by simp),
        update_comm (show (HK.t : HK R.K W k) ≠ .xr by simp)]
      simp)
    x.reverse {st with f := none} S₁ (by simp [hS₁, in0])
  rw [foldl_push2 _ _ (by simp)] at r₂
  set S₂ := update (update (update S₁ HK.xr []) HK.t (x.reverse.reverse ++ update S₁ HK.xr [] HK.t))
    HK.n (List.replicate x.reverse.length true ++ update S₁ HK.xr [] HK.n) with hS₂
  have r₃ := moveLoop_run (M := prog R W k cs ia oa code Sym) (src := .t) (dst := .xr)
    (self := .cntBack) (next := hNext 0) (by simp) rfl x {st with f := none} S₂
    (by simp [hS₂, hS₁, in0])
  have h := (r₁.trans r₂).trans r₃
  convert h using 2
  · simp only [List.length_reverse]; omega
  · funext h
    cases h <;> simp [stkH, hS₂, hS₁, in0]

/- One Horner step: multiply the counter by the input length and add a coefficient. -/
private theorem run_hstep (x : List Bool) (i : Fin cs.length) (h : ℕ) (st : HS R.σ W k) :
    Run (prog R W k cs ia oa code Sym)
      (h * (3 * x.length + 5) + cs.get i + 5) ⟨some (.mh i), st, stkH x h⟩
      ⟨some (hNext (i.val + 1)), Flag.tag false, stkH x (h * x.length + cs.get i)⟩ := by
  have r₁ := mul_run (M := prog R W k cs ia oa code Sym) (head := .mh i) (body := .mb i)
    (l₂ := .ml i) (rest := .mr i) (next := .me i) (a := .a) (ad := .ad) (b := .n) (c := .c)
    (t := .t) (ua := true) (uad := true) (ub := true) (uc := true) (ut := true) rfl rfl rfl rfl
    (by simp) h x.length 0 st (stkH x h) rfl rfl rfl rfl rfl
  set S₁ := update (stkH (KR := R.K) (W := W) (k := k) x h) HK.c (cnt true (h * x.length + 0))
    with hS₁
  have r₂ := emit_run (M := prog R W k cs ia oa code Sym) (self := .me i) (next := .md i)
    (k := .c) (xs := List.replicate (cs.get i) true) rfl (Flag.tag false) S₁
  set S₂ := update S₁ HK.c ((List.replicate (cs.get i) true).reverse ++ S₁ HK.c) with hS₂
  have r₃ := xfer_run (M := prog R W k cs ia oa code Sym) (self := .md i) (next := .mv i)
    (k := .a) (ps := []) rfl (by simp) (by simp) true h (Flag.tag false) S₂
    (by simp [hS₂, hS₁, stkH])
  set S₃ := MetaMathlibExt.TM2Program.addU [] h (update S₂ HK.a []) with hS₃
  have r₄ := xfer_run (M := prog R W k cs ia oa code Sym) (self := .mv i)
    (next := hNext (i.val + 1)) (k := .c) (ps := [⟨.a, true⟩]) rfl (by simp) (by simp) true
    (h * x.length + cs.get i) (Flag.tag false) S₃
    (by simp [hS₃, hS₂, hS₁, MetaMathlibExt.TM2Program.addU, Nat.add_comm])
  have := ((r₁.trans r₂).trans r₃).trans r₄
  have hS : MetaMathlibExt.TM2Program.addU [⟨HK.a, true⟩] (h * x.length + cs.get i)
      (update S₃ HK.c []) = stkH x (h * x.length + cs.get i) := by
    funext h'
    cases h' <;> simp [hS₃, hS₂, hS₁, stkH, MetaMathlibExt.TM2Program.addU]
  rw [hS] at this
  exact this.of_eq (by ring)

/- The Horner phase, one step per coefficient. -/
private theorem run_horner (x : List Bool) :
    ∀ i ≤ cs.length, ∀ st : HS R.σ W k, ∃ (T : ℕ) (st' : HS R.σ W k),
      T ≤ i * (cs.sum * (x.length + 1) ^ cs.length * (3 * x.length + 5) + cs.sum + 5) ∧
      Run (prog R W k cs ia oa code Sym) T ⟨some (hNext 0), st, stkH x 0⟩
        ⟨some (hNext i), st', stkH x (hornerV x.length (cs.take i))⟩ := by
  intro i
  induction i with
  | zero =>
    intro _ st
    exact ⟨0, st, Nat.zero_le _, by simpa [hornerV] using Run.zero _⟩
  | succ i ih =>
    intro hi st
    obtain ⟨T, st', hT, hr⟩ := ih (by omega) st
    have hlt : i < cs.length := by omega
    have hmh : (hNext i : HL R.Λ k cs.length) = .mh ⟨i, hlt⟩ := by simp [hNext, hlt]
    rw [hmh] at hr
    have r := run_hstep R W k cs ia oa code Sym x ⟨i, hlt⟩ (hornerV x.length (cs.take i)) st'
    rw [show (cs.get ⟨i, hlt⟩) = cs[i] from rfl, ← hornerV_take_succ _ _ _ hlt] at r
    refine ⟨_, _, ?_, hr.trans r⟩
    have h₁ : hornerV x.length (cs.take i) ≤ cs.sum * (x.length + 1) ^ cs.length := by
      refine (hornerV_le _ _).trans (Nat.mul_le_mul ?_ ?_)
      · exact (List.take_sublist i cs).sum_le_sum (fun _ _ => Nat.zero_le _)
      · exact Nat.pow_le_pow_right (by omega) (by simp)
    have h₂ : cs[i] ≤ cs.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (by simp)
    have h₃ := Nat.mul_le_mul_right (3 * x.length + 5) h₁
    have hstep : hornerV x.length (cs.take i) * (3 * x.length + 5) + cs[i] + 5 ≤
        cs.sum * (x.length + 1) ^ cs.length * (3 * x.length + 5) + cs.sum + 5 := by omega
    calc T + (hornerV x.length (cs.take i) * (3 * x.length + 5) + cs[i] + 5)
        ≤ i * (cs.sum * (x.length + 1) ^ cs.length * (3 * x.length + 5) + cs.sum + 5) +
          (cs.sum * (x.length + 1) ^ cs.length * (3 * x.length + 5) + cs.sum + 5) :=
          Nat.add_le_add hT hstep
      _ = _ := by ring

/- Every depth counter receives a copy of the witness bound. -/
private theorem run_dist (x : List Bool) (b : ℕ) (st : HS R.σ W k) :
    Run (prog R W k cs ia oa code Sym) (b + 1) ⟨some .dist, st, stkH x b⟩
      ⟨some (callL 0), Flag.tag false, lay x (fun _ => []) (fun _ => b) []⟩ := by
  have hnd : List.NodupKeys ((List.finRange k).map fun j =>
      (⟨HK.d j, true⟩ : Σ _ : HK R.K W k, Bool)) := by
    unfold List.NodupKeys List.keys
    rw [List.map_map]
    exact (List.nodup_finRange k).map (fun a b h => by simpa using h)
  have r := xfer_run (M := prog R W k cs ia oa code Sym) (self := .dist) (next := callL 0)
    (k := .a) (ps := (List.finRange k).map fun j => ⟨.d j, true⟩) rfl hnd
    (by simp [List.keys]) true b st
    (stkH x b) rfl
  convert r using 2
  funext h
  cases h with
  | d j =>
    have : List.dlookup (HK.d j) ((List.finRange k).map fun j =>
        (⟨HK.d j, true⟩ : Σ _ : HK R.K W k, Bool)) = some true := by
      rw [← Option.mem_def, List.mem_dlookup_iff hnd]
      simp
    simp [lay, MetaMathlibExt.TM2Program.addU, this, stkH]
  | _ => simp [lay, MetaMathlibExt.TM2Program.addU, stkH, List.dlookup_eq_none.2, List.keys]

/- The whole initialization phase. -/
private theorem run_init (x : List Bool) (st : HS R.σ W k) :
    ∃ T, T ≤ 3 * (x.length + 1) +
        cs.length * (cs.sum * (x.length + 1) ^ cs.length * (3 * x.length + 5) + cs.sum + 5) +
        (hornerV x.length cs + 1) ∧
      Run (prog R W k cs ia oa code Sym) T ⟨some .cpIn, st, in0 x⟩
        ⟨some (callL 0), Flag.tag false,
          lay x (fun _ => []) (fun _ => hornerV x.length cs) []⟩ := by
  have r₁ := run_count R W k cs ia oa code Sym x st
  obtain ⟨T, st', hT, r₂⟩ :=
    run_horner R W k cs ia oa code Sym x cs.length le_rfl {st with f := none}
  rw [List.take_length, show (hNext cs.length : HL R.Λ k cs.length) = .dist by simp [hNext]]
    at r₂
  have r₃ := run_dist R W k cs ia oa code Sym x (hornerV x.length cs) st'
  exact ⟨_, by omega, (r₁.trans r₂).trans r₃⟩

/- Host stacks: `base` outside the verifier copies, and the codes of the input symbols `Lr` on
the copies of the verifier's input stack. -/
private def cmb (Lr : List Bool) (base : HK R.K W k → List Bool) : HK R.K W k → List Bool
  | .r q i => if q = R.k₀ then Lr.map (fun b => code ⟨R.k₀, ia.symm b⟩ i) else []
  | h => base h

private theorem pushRIS_cmb (e : Bool) (Lr : List Bool) (base : HK R.K W k → List Bool) :
    pushedS code R.k₀ (ia.symm e) (List.finRange (W + 1)) (cmb R W k ia code Lr base) =
      cmb R W k ia code (e :: Lr) base := by
  funext h
  cases h with
  | r q i =>
    by_cases hq : q = R.k₀
    · subst hq; simp [pushedS, cmb]
    · simp [pushedS, cmb, hq]
  | _ => simp [pushedS, cmb]

private theorem cmb_nonr (Lr : List Bool) (base : HK R.K W k → List Bool) (h : HK R.K W k)
    (hh : ∀ q i, h ≠ .r q i) : cmb R W k ia code Lr base h = base h := by
  cases h with
  | r q i => exact absurd rfl (hh q i)
  | _ => rfl

private theorem update_cmb (Lr : List Bool) (base : HK R.K W k → List Bool) (h₀ : HK R.K W k)
    (hh : ∀ q i, h₀ ≠ .r q i) (l : List Bool) :
    update (cmb R W k ia code Lr base) h₀ l = cmb R W k ia code Lr (update base h₀ l) := by
  funext h
  cases h with
  | r q i => simp [cmb, update_of_ne (Ne.symm (hh q i))]
  | _ => cases h₀ <;> simp_all [cmb, update_apply]

/- Pushing the delimiter that ends a block. -/
private theorem run_pushF {self next : HL R.Λ k cs.length}
    (hM : prog R W k cs ia oa code Sym self =
      pushRI R W k cs ia code (fun _ => false) (.goto fun _ => next))
    (st : HS R.σ W k) (Lr : List Bool) (base : HK R.K W k → List Bool) :
    Run (prog R W k cs ia oa code Sym) 1 ⟨some self, st, cmb R W k ia code Lr base⟩
      ⟨some next, st, cmb R W k ia code (false :: Lr) base⟩ := by
  refine Run.single ?_
  rw [hM, pushRI, stepAux_pushChain _ _ _ _ (List.nodup_finRange _), pushRIS_cmb]
  rfl

/- The effect of one iteration of an emission loop. -/
private def effE (b : Bool) (S : HK R.K W k → List Bool) : HK R.K W k → List Bool :=
  let pR := fun (e : Bool) (S : HK R.K W k → List Bool) =>
    pushedS code R.k₀ (ia.symm e) (List.finRange (W + 1)) S
  pR true (pR true (pR true (pR b (pR true (pR false (update S .t (b :: S .t)))))))

private theorem effE_cmb (b : Bool) (Lr : List Bool) (base : HK R.K W k → List Bool) :
    effE R W k ia code b (cmb R W k ia code Lr base) =
      cmb R W k ia code (blk b ++ Lr) (update base .t (b :: base .t)) := by
  simp only [effE]
  rw [show cmb R W k ia code Lr base .t = base .t from rfl, update_cmb _ _ _ _ _ _ _ _
    (by simp)]
  simp only [pushRIS_cmb]
  rfl

private theorem foldl_effE (xs : List Bool) :
    ∀ (Lr : List Bool) (base : HK R.K W k → List Bool),
      xs.foldl (fun S b => effE R W k ia code b S) (cmb R W k ia code Lr base) =
        cmb R W k ia code ((xs.reverse.map blk).flatten ++ Lr)
          (update base .t (xs.reverse ++ base .t)) := by
  induction xs with
  | nil => intro Lr base; simp
  | cons b xs ih =>
    intro Lr base
    rw [List.foldl_cons, effE_cmb, ih]
    congr 1
    · simp
    · funext h
      by_cases ht : h = .t
      · subst ht; simp
      · simp [update_of_ne ht]

/- An emission loop: pop the bits of `src`, keep them on the scratch stack and push their
encodings onto the verifier's input stack. -/
private theorem run_emitLoop {src : HK R.K W k} {self next : HL R.Λ k cs.length}
    (hsrc : src ≠ .t) (hsr : ∀ q i, src ≠ .r q i)
    (hM : prog R W k cs ia oa code Sym self =
      loopS src (fun c => .push .t bitS (emitBit R W k cs ia code c)) self next)
    (xs : List Bool) (st : HS R.σ W k) (Lr : List Bool) (base : HK R.K W k → List Bool)
    (hb : base src = xs) (ht : base .t = []) :
    Run (prog R W k cs ia oa code Sym) (xs.length + 1) ⟨some self, st, cmb R W k ia code Lr base⟩
      ⟨some next, {st with f := none}, cmb R W k ia code ((xs.reverse.map blk).flatten ++ Lr)
        (update (update base src []) .t xs.reverse)⟩ := by
  have h := loopS_run hM (effE R W k ia code)
    (fun st b S hb' => by
      simp only [TM2.stepAux, emitBit, pushRI]
      simp only [stepAux_pushChain _ _ _ _ (List.nodup_finRange _), bitS, hb', Option.getD_some]
      rfl)
    (fun b S l => by
      simp only [effE]
      rw [update_of_ne (show (HK.t : HK R.K W k) ≠ src from Ne.symm hsrc),
        update_comm hsrc]
      simp only [pushedS_update _ _ _ _ _ src hsr])
    xs st (cmb R W k ia code Lr base) (by rw [cmb_nonr R W k ia code Lr base src hsr]; exact hb)
  rw [update_cmb _ _ _ _ _ _ _ _ hsr, foldl_effE, update_of_ne (Ne.symm hsrc), ht,
    List.append_nil] at h
  exact h

/- Pushing the encoding of one block: a delimiter, an emission loop and a restoring loop. -/
private theorem run_block {src : HK R.K W k} {selfS selfL selfB next : HL R.Λ k cs.length}
    (hsrc : src ≠ .t) (hsr : ∀ q i, src ≠ .r q i)
    (hS : prog R W k cs ia oa code Sym selfS =
      pushRI R W k cs ia code (fun _ => false) (.goto fun _ => selfL))
    (hL : prog R W k cs ia oa code Sym selfL =
      loopS src (fun c => .push .t bitS (emitBit R W k cs ia code c)) selfL selfB)
    (hB : prog R W k cs ia oa code Sym selfB = loopS .t (fun c => .push src bitS c) selfB next)
    (w : List Bool) (st : HS R.σ W k) (Lr : List Bool) (base : HK R.K W k → List Bool)
    (hb : base src = w.reverse) (ht : base .t = []) :
    Run (prog R W k cs ia oa code Sym) (2 * w.length + 3)
      ⟨some selfS, st, cmb R W k ia code Lr base⟩
      ⟨some next, {st with f := none}, cmb R W k ia code (encW w ++ Lr) base⟩ := by
  have r₁ := run_pushF R W k cs ia oa code Sym hS st Lr base
  have r₂ := run_emitLoop R W k cs ia oa code Sym hsrc hsr hL w.reverse st (false :: Lr) base
    hb ht
  set S₂ := cmb R W k ia code ((w.reverse.reverse.map blk).flatten ++ false :: Lr)
    (update (update base src []) .t w.reverse.reverse) with hS₂
  have r₃ := moveLoop_run (M := prog R W k cs ia oa code Sym) (src := .t) (dst := src)
    (self := selfB) (next := next) hsrc hB w {st with f := none} S₂
    (by simp [hS₂, cmb])
  have := (r₁.trans r₂).trans r₃
  have hS : update (update S₂ .t []) src (w.reverse ++ S₂ src) =
      cmb R W k ia code (encW w ++ Lr) base := by
    rw [hS₂, update_cmb _ _ _ _ _ _ _ _ (by simp), cmb_nonr R W k ia code _ _ src hsr,
      update_cmb _ _ _ _ _ _ _ _ hsr]
    congr 1
    · simp [encW]
    · funext h
      by_cases h₁ : h = src
      · subst h₁
        simp [hb, update_of_ne hsrc]
      · by_cases h₂ : h = .t
        · subst h₂; simp [ht, update_of_ne h₁]
        · simp [update_of_ne h₁, update_of_ne h₂]
  rw [hS] at this
  exact this.of_eq (by simp; omega)

/- The first label of the block of witness `m - 1`, or of the input block when `m = 0`. -/
private def wStart (m : ℕ) (hm : m ≤ k) : HL R.Λ k cs.length :=
  if h : 0 < m then .lwS ⟨m - 1, by omega⟩ else .lxS

/- Emitting the blocks of the first `m` witnesses, last one first. -/
private theorem run_wblocks (x : List Bool) (ws : Fin k → List Bool) (ds : Fin k → ℕ) (b : ℕ)
    (hws : ∀ j, (ws j).length ≤ b) :
    ∀ m (hm : m ≤ k) (st : HS R.σ W k) (Lr : List Bool), ∃ (T : ℕ) (st' : HS R.σ W k),
      T ≤ m * (2 * b + 3) ∧ st'.v = st.v ∧ st'.acc = st.acc ∧
      Run (prog R W k cs ia oa code Sym) T
        ⟨some (wStart R k cs m hm), st, cmb R W k ia code Lr (lay x ws ds [])⟩
        ⟨some .lxS, st', cmb R W k ia code ((((List.ofFn ws).take m).map encW).flatten ++ Lr)
          (lay x ws ds [])⟩ := by
  intro m
  induction m with
  | zero =>
    intro hm st Lr
    exact ⟨0, st, Nat.zero_le _, rfl, rfl, by simpa [wStart] using Run.zero _⟩
  | succ m ih =>
    intro hm st Lr
    have hmk : m < k := by omega
    have r₁ := run_block R W k cs ia oa code Sym (src := .w ⟨m, hmk⟩) (selfS := .lwS ⟨m, hmk⟩)
      (selfL := .lwL ⟨m, hmk⟩) (selfB := .lwB ⟨m, hmk⟩) (next := wStart R k cs m (by omega))
      (by simp) (by simp) rfl rfl rfl (ws ⟨m, hmk⟩) st Lr (lay x ws ds []) rfl rfl
    obtain ⟨T, st', hT, hv, hacc, r₂⟩ := ih (by omega) {st with f := none}
      (encW (ws ⟨m, hmk⟩) ++ Lr)
    have hw : wStart R k cs (m + 1) hm = .lwS ⟨m, hmk⟩ := by simp [wStart]
    rw [hw]
    have hstk : (((List.ofFn ws).take m).map encW).flatten ++ (encW (ws ⟨m, hmk⟩) ++ Lr) =
        (((List.ofFn ws).take (m + 1)).map encW).flatten ++ Lr := by
      rw [List.take_add_one, List.getElem?_ofFn]
      simp [hmk]
    rw [hstk] at r₂
    refine ⟨_, st', ?_, hv, hacc, r₁.trans r₂⟩
    have := hws ⟨m, hmk⟩
    have e : (m + 1) * (2 * b + 3) = m * (2 * b + 3) + (2 * b + 3) := by ring
    rw [e]
    omega

private theorem initList_stk (Lr : List Bool) (q : R.K) :
    (initList R (Lr.map ia.symm)).stk q =
      if h : q = R.k₀ then h ▸ (Lr.map ia.symm) else [] := by
  by_cases h : q = R.k₀
  · subst h; simp [initList]
  · simp [initList, h]

private theorem haltList_stk (l : List (R.Γ R.k₁)) (q : R.K) :
    (haltList R l).stk q = if h : q = R.k₁ then h ▸ l else [] := by
  by_cases h : q = R.k₁
  · subst h; simp [haltList]
  · simp [haltList, h]

/- The leaf: encode the verifier input, run the verifier and record its answer. -/
private theorem run_leaf (Rf : List Bool × List (List Bool) → Bool) (time : Polynomial ℕ)
    (hR : ∀ a, TM2OutputsInTime R
      (List.map ia.invFun (MetaMathlibExt.BitstringEncoding.bitEncode a))
      (some (List.map oa.invFun (MetaMathlibExt.BitstringEncoding.bitEncode (Rf a))))
      (time.eval (MetaMathlibExt.BitstringEncoding.bitEncode a).length))
    (hinj : Set.InjOn code Sym) (hS0 : ∀ g : R.Γ R.k₀, (⟨R.k₀, g⟩ : Σ q, R.Γ q) ∈ Sym)
    (hsym : ∀ l p, PushIn p (R.m l) → p ∈ Sym)
    (x : List Bool) (ws : Fin k → List Bool) (ds : Fin k → ℕ) (b : ℕ)
    (hws : ∀ j, (ws j).length ≤ b) (st : HS R.σ W k) (hst : st.v = R.initialState) :
    ∃ (T : ℕ) (st' : HS R.σ W k),
      T ≤ k * (2 * b + 3) + (2 * x.length + 3) +
        time.eval (6 * x.length + 1 + k * (6 * b + 1)) + 1 ∧
      st'.v = R.initialState ∧ st'.acc = update st.acc (Fin.last k) (Rf (x, List.ofFn ws)) ∧
      Run (prog R W k cs ia oa code Sym) T ⟨some (callL k), st, lay x ws ds []⟩
        ⟨some (exitL k), st', lay x ws ds []⟩ := by
  set base : HK R.K W k → List Bool := lay x ws ds [] with hbase
  have hcmb : cmb R W k ia code [] base = base := by
    funext h; cases h <;> simp [cmb, hbase, lay]
  have hcall : (callL k : HL R.Λ k cs.length) = wStart R k cs k le_rfl := by
    simp [callL, wStart]
  obtain ⟨T₁, st₁, hT₁, hv₁, hacc₁, r₁⟩ := run_wblocks R W k cs ia oa code Sym x ws ds b hws k
    le_rfl st []
  rw [List.take_of_length_le (by simp), List.append_nil] at r₁
  rw [← hcall, hcmb] at r₁
  have r₂ := run_block R W k cs ia oa code Sym (src := .xr) (selfS := .lxS) (selfL := .lxL)
    (selfB := .lxB) (next := .rl R.main) (by simp) (by simp) rfl rfl rfl x st₁
    (((List.ofFn ws).map encW).flatten) base rfl rfl
  set a : List Bool × List (List Bool) := (x, List.ofFn ws) with ha
  set Lr := MetaMathlibExt.BitstringEncoding.bitEncode a with hLr
  have hLr' : encW x ++ ((List.ofFn ws).map encW).flatten = Lr := by
    rw [hLr, ha, bitEncode_pair]
  rw [hLr'] at r₂
  let ev := hR a
  have hev : MetaMathlibExt.TM2Program.Run R.m ev.steps (initList R (Lr.map ia.symm))
      (haltList R [oa.symm (Rf a)]) := ev.evals_in_steps
  have henc : EncR code (initList R (Lr.map ia.symm)).stk (cmb R W k ia code Lr base) := by
    intro q i
    rw [initList_stk]
    by_cases hq : q = R.k₀
    · subst hq; simp [cmb]
    · simp [cmb, hq]
  have hin : InSym Sym (initList R (Lr.map ia.symm)).stk := by
    intro q g hg
    rw [initList_stk] at hg
    by_cases hq : q = R.k₀
    · subst hq; exact hS0 g
    · simp [hq] at hg
  obtain ⟨st₂, SH₂, r₃, hv₂, hacc₂, -, henc₂, hin₂, hfr₂⟩ :=
    trR_run (L := cs.length) code Sym hinj R.m hsym (prog R W k cs ia oa code Sym)
      (fun _ => rfl) ev.steps _ _ hev {st₁ with f := none} (cmb R W k ia code Lr base)
      (by simp [initList, hv₁, hst]) henc hin
  -- the verifier's output stack holds the code of its answer
  have hout : ∀ i, SH₂ (.r R.k₁ i) = [code ⟨R.k₁, oa.symm (Rf a)⟩ i] := by
    intro i
    rw [henc₂ R.k₁ i, haltList_stk]
    simp
  have hmem : (⟨R.k₁, oa.symm (Rf a)⟩ : Σ q, R.Γ q) ∈ Sym := by
    apply hin₂ R.k₁
    rw [haltList_stk]
    simp
  have hdec : decodeSym code Sym R.k₁ (fun i => (SH₂ (.r R.k₁ i)).head?) =
      some (oa.symm (Rf a)) := by
    simp only [hout]
    have := decodeSym_eq code Sym hinj R.k₁ [oa.symm (Rf a)] (by simpa using hmem)
    simpa using this
  have hfin : readS R.k₁ true (List.finRange (W + 1)) SH₂ = base := by
    funext h
    by_cases hr : ∃ q i, h = .r q i
    · obtain ⟨q, i, rfl⟩ := hr
      by_cases hq : q = R.k₁
      · subst hq
        simp [readS, hout, hbase, lay]
      · have := henc₂ q i
        rw [haltList_stk] at this
        simp [readS, hq, this, hbase, lay]
    · simp only [not_exists] at hr
      rw [readS_nonr _ _ _ _ _ hr, hfr₂ h hr, cmb_nonr R W k ia code _ _ h hr]
  let st₃ : HS R.σ W k :=
    ⟨st₂.v, fun i => (SH₂ (.r R.k₁ i)).head?, update st₂.acc (Fin.last k) (Rf a), st₂.f⟩
  have r₄ : Run (prog R W k cs ia oa code Sym) 1 ⟨some .leafOut, st₂, SH₂⟩
      ⟨some (exitL k), st₃, base⟩ := by
    refine Run.single ?_
    simp only [prog]
    rw [stepAux_readChain _ _ _ (List.nodup_finRange _)]
    simp only [TM2.stepAux, List.mem_finRange, ite_true, hfin, outBit, hdec,
      Equiv.apply_symm_apply]
    rfl
  refine ⟨_, st₃, ?_, by rw [show st₃.v = st₂.v from rfl, hv₂]; rfl, ?_,
    ((r₁.trans r₂).trans r₃).trans r₄⟩
  · have h1 : ev.steps ≤ time.eval Lr.length := ev.steps_le_m
    have h2 : Lr.length ≤ 6 * x.length + 1 + k * (6 * b + 1) := by
      rw [← hLr', List.length_append, length_encW]
      have := length_flatten_encW b (List.ofFn ws) (by
        intro w hw
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
        exact hws j)
      simp only [List.length_ofFn] at this
      omega
    have h3 := polyEval_mono time h2
    omega
  · change update st₂.acc (Fin.last k) (Rf a) = _
    rw [hacc₂]
    simp [hacc₁]

/-! #### Single steps of the enumeration -/

private theorem step_enter (j : Fin k) (st : HS R.σ W k) (S : HK R.K W k → List Bool) :
    Run (prog R W k cs ia oa code Sym) 1 ⟨some (.enter j), st, S⟩
      ⟨some (.node j), {st with acc := update st.acc j.castSucc (!isEx j)}, S⟩ :=
  Run.single rfl

private theorem step_node (j : Fin k) (st : HS R.σ W k) (S : HK R.K W k → List Bool) :
    Run (prog R W k cs ia oa code Sym) 1 ⟨some (.node j), st, S⟩
      ⟨some (callL (j.val + 1)), st, S⟩ :=
  Run.single rfl

private theorem step_after_zero (j : Fin k) (st : HS R.σ W k) (S : HK R.K W k → List Bool)
    (hd : S (.d j) = []) :
    Run (prog R W k cs ia oa code Sym) 1 ⟨some (.after j), st, S⟩
      ⟨some (.ret j), ⟨st.v, st.u, update st.acc j.castSucc
        (comb j (st.acc j.castSucc) (st.acc j.succ)), none⟩, S⟩ := by
  refine Run.single ?_
  have hS : update S (.d j) [] = S := by rw [← hd, update_eq_self]
  simp [prog, TM2.stepAux, hd, hS]

private theorem step_after_succ (j : Fin k) (st : HS R.σ W k) (S : HK R.K W k → List Bool)
    (l : List Bool) (hd : S (.d j) = true :: l) :
    Run (prog R W k cs ia oa code Sym) 1 ⟨some (.after j), st, S⟩
      ⟨some (.node j), ⟨st.v, st.u, update st.acc j.castSucc
        (comb j (st.acc j.castSucc) (st.acc j.succ)), some true⟩,
        update (update S (.d j) l) (.w j) (false :: S (.w j))⟩ := by
  refine Run.single ?_
  simp [prog, TM2.stepAux, hd]

private theorem step_ret_none (j : Fin k) (st : HS R.σ W k) (S : HK R.K W k → List Bool)
    (hw : S (.w j) = []) :
    Run (prog R W k cs ia oa code Sym) 1 ⟨some (.ret j), st, S⟩
      ⟨some (exitL j.val), {st with f := none}, S⟩ := by
  refine Run.single ?_
  have hS : update S (.w j) [] = S := by rw [← hw, update_eq_self]
  simp [prog, TM2.stepAux, hw, hS]

private theorem step_ret_false (j : Fin k) (st : HS R.σ W k) (S : HK R.K W k → List Bool)
    (l : List Bool) (hw : S (.w j) = false :: l) :
    Run (prog R W k cs ia oa code Sym) 1 ⟨some (.ret j), st, S⟩
      ⟨some (.node j), {st with f := some false}, update S (.w j) (true :: l)⟩ := by
  refine Run.single ?_
  simp [prog, TM2.stepAux, hw, bitS]

private theorem step_ret_true (j : Fin k) (st : HS R.σ W k) (S : HK R.K W k → List Bool)
    (l : List Bool) (hw : S (.w j) = true :: l) :
    Run (prog R W k cs ia oa code Sym) 1 ⟨some (.ret j), st, S⟩
      ⟨some (.ret j), {st with f := some true},
        update (update S (.w j) l) (.d j) (true :: S (.d j))⟩ := by
  refine Run.single ?_
  simp [prog, TM2.stepAux, hw, bitS]

/- The final step: output the accumulator of the outermost level. -/
private theorem step_final (st : HS R.σ W k) (S : HK R.K W k → List Bool) :
    Run (prog R W k cs ia oa code Sym) 1 ⟨some .final, st, S⟩
      ⟨none, st, update S .out (st.acc 0 :: S .out)⟩ :=
  Run.single rfl


/- The enumeration of the extensions of the current witness of level `j` by at most `r` bits,
given the behaviour of level `j + 1`. -/
private theorem run_node (Rf : List Bool × List (List Bool) → Bool) (bf : ℕ → ℕ)
    (x : List Bool) (D H : ℕ) (hD1 : 1 ≤ D) (hH : x.length + bf x.length + 1 ≤ H) (j : ℕ)
    (hjk : j < k) (ws : Fin k → List Bool)
    (ds : Fin k → ℕ) (hws : ∀ i, (ws i).length ≤ bf x.length) (hds : ∀ i, ds i ≤ bf x.length)
    (hrest : ∀ i : Fin k, j ≤ i.val → ws i = [] ∧ ds i = bf x.length)
    (ih : ∀ (ws : Fin k → List Bool) (ds : Fin k → ℕ) (st : HS R.σ W k),
      (∀ i, (ws i).length ≤ bf x.length) → (∀ i, ds i ≤ bf x.length) →
      (∀ i : Fin k, j + 1 ≤ i.val → ws i = [] ∧ ds i = bf x.length) → st.v = R.initialState →
      ∃ st' : HS R.σ W k,
        ChunkRun (prog R W k cs ia oa code Sym) D H ⟨some (callL (j + 1)), st, lay x ws ds []⟩
          ⟨some (exitL (j + 1)), st', lay x ws ds []⟩ ∧ st'.v = R.initialState ∧
        (∀ i : Fin (k + 1), i.val < j + 1 → st'.acc i = st.acc i) ∧
        (st'.acc ⟨j + 1, Nat.succ_lt_succ hjk⟩ = true ↔ valP bf Rf x ws (j + 1))) :
    ∀ r (w : List Bool) (stn : HS R.σ W k), w.length + r = bf x.length →
      stn.v = R.initialState → ∃ stn' : HS R.σ W k,
        ChunkRun (prog R W k cs ia oa code Sym) D H
          ⟨some (.node ⟨j, hjk⟩), stn,
            lay x (update ws ⟨j, hjk⟩ w) (update ds ⟨j, hjk⟩ r) []⟩
          ⟨some (.ret ⟨j, hjk⟩), stn',
            lay x (update ws ⟨j, hjk⟩ w) (update ds ⟨j, hjk⟩ r) []⟩ ∧
        stn'.v = R.initialState ∧ (∀ i : Fin (k + 1), i.val < j → stn'.acc i = stn.acc i) ∧
        (stn'.acc (Fin.castSucc ⟨j, hjk⟩) = true ↔ AggP ⟨j, hjk⟩
          (stn.acc (Fin.castSucc ⟨j, hjk⟩) = true) r
          (fun u => valP bf Rf x (update ws ⟨j, hjk⟩ u) (j + 1)) w) := by
  have bnd : ∀ (ws : Fin k → List Bool) (ds : Fin k → ℕ), (∀ i, (ws i).length ≤ bf x.length) →
      (∀ i, ds i ≤ bf x.length) → ∀ q, (lay (KR := R.K) (W := W) x ws ds [] q).length ≤ H :=
    fun ws ds hws hds => lay_bnd x ws ds (bf x.length) H hws hds hH [] (by simp)
  set jf : Fin k := ⟨j, hjk⟩ with hjf
  set V : List Bool → Prop := fun u => valP bf Rf x (update ws jf u) (j + 1) with hV
  have hws' : ∀ w : List Bool, w.length ≤ bf x.length →
      ∀ i, (update ws jf w i).length ≤ bf x.length := by
    intro w hw i
    by_cases hi : i = jf
    · subst hi; simpa using hw
    · rw [update_of_ne hi]; exact hws i
  have hds' : ∀ r, r ≤ bf x.length → ∀ i, update ds jf r i ≤ bf x.length := by
    intro r hr i
    by_cases hi : i = jf
    · subst hi; simpa using hr
    · rw [update_of_ne hi]; exact hds i
  have hrest' : ∀ (w : List Bool) (r : ℕ), ∀ i : Fin k, j + 1 ≤ i.val →
      update ws jf w i = [] ∧ update ds jf r i = bf x.length := by
    intro w r i hi
    have hne : i ≠ jf := by intro h; rw [h] at hi; simp [hjf] at hi
    rw [update_of_ne hne, update_of_ne hne]
    exact hrest i (by omega)
  have hexit : (exitL (j + 1) : HL R.Λ k cs.length) = .after jf := by
    simp [exitL, hjk, hjf]
  intro r
  induction r with
  | zero =>
    intro w stn hw hstn
    set S := lay (KR := R.K) (W := W) x (update ws jf w) (update ds jf 0) [] with hS
    have hbS := bnd _ _ (hws' w (by omega)) (hds' 0 (by omega))
    have r₁ := step_node R W k cs ia oa code Sym jf stn S
    obtain ⟨st₁, c₁, hv₁, hacc₁, hval₁⟩ := ih (update ws jf w)
      (update ds jf 0) stn (hws' w (by omega)) (hds' 0 (by omega)) (hrest' w 0) hstn
    rw [hexit] at c₁
    have r₂ := step_after_zero R W k cs ia oa code Sym jf st₁ S (by simp [hS, lay])
    refine ⟨_, (ChunkRun.single r₁ hD1 hbS hbS).trans
      (c₁.trans (ChunkRun.single r₂ hD1 hbS hbS)), hv₁, fun i hi => ?_, ?_⟩
    · simp only
      rw [update_of_ne (by intro h; rw [h] at hi; simp [hjf] at hi), hacc₁ i (by omega)]
    · simp only [update_self]
      rw [comb_true, hacc₁ jf.castSucc (by simp [hjf]),
        show jf.succ = (⟨j + 1, Nat.succ_lt_succ hjk⟩ : Fin (k + 1)) from rfl, hval₁]
      exact agg_zero jf _ _ V w Iff.rfl
  | succ r ihr =>
    intro w stn hw hstn
    set S := lay (KR := R.K) (W := W) x (update ws jf w) (update ds jf (r + 1)) [] with hS
    have hbS := bnd _ _ (hws' w (by omega)) (hds' (r + 1) (by omega))
    have r₁ := step_node R W k cs ia oa code Sym jf stn S
    obtain ⟨st₁, c₁, hv₁, hacc₁, hval₁⟩ := ih (update ws jf w)
      (update ds jf (r + 1)) stn (hws' w (by omega)) (hds' (r + 1) (by omega))
      (hrest' w (r + 1)) hstn
    rw [hexit] at c₁
    have r₂ := step_after_succ R W k cs ia oa code Sym jf st₁ S (List.replicate r true)
      (by simp [hS, lay, List.replicate_succ])
    set S₁ := lay (KR := R.K) (W := W) x (update ws jf (w ++ [false])) (update ds jf r) []
      with hS₁
    have hS₁' : update (update S (.d jf) (List.replicate r true)) (.w jf)
        (false :: S (.w jf)) = S₁ := by
      rw [hS, lay_d, show lay (KR := R.K) (W := W) x (update ws jf w) (update ds jf (r + 1))
        [] (.w jf) = w.reverse by simp [lay], update_idem,
        show false :: w.reverse = (w ++ [false]).reverse by simp, lay_w, update_idem]
    rw [hS₁'] at r₂
    have hbS₁ := bnd _ _ (hws' (w ++ [false]) (by simp; omega)) (hds' r (by omega))
    obtain ⟨st₃, c₃, hv₃, hacc₃, hval₃⟩ := ihr (w ++ [false])
      ⟨st₁.v, st₁.u, update st₁.acc jf.castSucc
        (comb jf (st₁.acc jf.castSucc) (st₁.acc jf.succ)), some true⟩ (by simp; omega) hv₁
    have r₄ := step_ret_false R W k cs ia oa code Sym jf st₃ S₁ w.reverse
      (by simp [hS₁, lay])
    set S₂ := lay (KR := R.K) (W := W) x (update ws jf (w ++ [true])) (update ds jf r) []
      with hS₂
    have hS₂' : update S₁ (.w jf) (true :: w.reverse) = S₂ := by
      rw [hS₁, show true :: w.reverse = (w ++ [true]).reverse by simp, lay_w, update_idem]
    rw [hS₂'] at r₄
    have hbS₂ := bnd _ _ (hws' (w ++ [true]) (by simp; omega)) (hds' r (by omega))
    obtain ⟨st₅, c₅, hv₅, hacc₅, hval₅⟩ := ihr (w ++ [true]) {st₃ with f := some false}
      (by simp; omega) hv₃
    have r₆ := step_ret_true R W k cs ia oa code Sym jf st₅ S₂ w.reverse
      (by simp [hS₂, lay])
    have hS₃ : update (update S₂ (.w jf) w.reverse) (.d jf) (true :: S₂ (.d jf)) = S := by
      rw [hS₂, lay_w, update_idem, show lay (KR := R.K) (W := W) x (update ws jf (w ++ [true]))
        (update ds jf r) [] (.d jf) = List.replicate r true by simp [lay],
        show true :: List.replicate r true = List.replicate (r + 1) true from rfl, lay_d,
        update_idem, hS]
    rw [hS₃] at r₆
    refine ⟨_, (ChunkRun.single r₁ hD1 hbS hbS).trans (c₁.trans
      ((ChunkRun.single r₂ hD1 hbS hbS₁).trans (c₃.trans
      ((ChunkRun.single r₄ hD1 hbS₁ hbS₂).trans (c₅.trans
      (ChunkRun.single r₆ hD1 hbS₂ hbS)))))), hv₅, fun i hi => ?_, ?_⟩
    · rw [hacc₅ i hi]
      change st₃.acc i = _
      rw [hacc₃ i hi]
      change update st₁.acc jf.castSucc _ i = _
      rw [update_of_ne (by intro h; rw [h] at hi; simp [hjf] at hi), hacc₁ i (by omega)]
    · change st₅.acc jf.castSucc = true ↔ _
      rw [hval₅]
      change AggP jf (st₃.acc jf.castSucc = true) r V (w ++ [true]) ↔ _
      rw [hval₃]
      change AggP jf (AggP jf (update st₁.acc jf.castSucc
        (comb jf (st₁.acc jf.castSucc) (st₁.acc jf.succ)) jf.castSucc = true) r V
          (w ++ [false])) r V (w ++ [true]) ↔ _
      rw [update_self, comb_true, hacc₁ jf.castSucc (by simp [hjf]),
        show jf.succ = (⟨j + 1, Nat.succ_lt_succ hjk⟩ : Fin (k + 1)) from rfl, hval₁]
      exact agg_step jf _ _ r V w Iff.rfl

/-! #### The enumeration of one quantifier level -/

/- Every quantifier level, by downward induction from the leaf: started at its entry label with
the witnesses of the levels above it fixed, it returns to its exit label with its value in its
accumulator, leaving the stacks and the accumulators of the levels above unchanged. -/
private theorem run_level (Rf : List Bool × List (List Bool) → Bool) (time : Polynomial ℕ)
    (hR : ∀ a, TM2OutputsInTime R
      (List.map ia.invFun (MetaMathlibExt.BitstringEncoding.bitEncode a))
      (some (List.map oa.invFun (MetaMathlibExt.BitstringEncoding.bitEncode (Rf a))))
      (time.eval (MetaMathlibExt.BitstringEncoding.bitEncode a).length))
    (hinj : Set.InjOn code Sym) (hS0 : ∀ g : R.Γ R.k₀, (⟨R.k₀, g⟩ : Σ q, R.Γ q) ∈ Sym)
    (hsym : ∀ l p, PushIn p (R.m l) → p ∈ Sym) (bf : ℕ → ℕ) (x : List Bool) (D H : ℕ)
    (hD : k * (2 * bf x.length + 3) + (2 * x.length + 3) +
      time.eval (6 * x.length + 1 + k * (6 * bf x.length + 1)) + 1 ≤ D) (hD1 : 1 ≤ D)
    (hH : x.length + bf x.length + 1 ≤ H) :
    ∀ m j (hj : j + m = k) (ws : Fin k → List Bool) (ds : Fin k → ℕ) (st : HS R.σ W k),
      (∀ i, (ws i).length ≤ bf x.length) → (∀ i, ds i ≤ bf x.length) →
      (∀ i : Fin k, j ≤ i.val → ws i = [] ∧ ds i = bf x.length) → st.v = R.initialState →
      ∃ st' : HS R.σ W k,
        ChunkRun (prog R W k cs ia oa code Sym) D H ⟨some (callL j), st, lay x ws ds []⟩
          ⟨some (exitL j), st', lay x ws ds []⟩ ∧ st'.v = R.initialState ∧
        (∀ i : Fin (k + 1), i.val < j → st'.acc i = st.acc i) ∧
        (st'.acc ⟨j, Nat.lt_succ_of_le (Nat.le.intro hj)⟩ = true ↔ valP bf Rf x ws j) := by
  have bnd : ∀ (ws : Fin k → List Bool) (ds : Fin k → ℕ), (∀ i, (ws i).length ≤ bf x.length) →
      (∀ i, ds i ≤ bf x.length) → ∀ q, (lay (KR := R.K) (W := W) x ws ds [] q).length ≤ H :=
    fun ws ds hws hds => lay_bnd x ws ds (bf x.length) H hws hds hH [] (by simp)
  intro m
  induction m with
  | zero =>
    intro j hj ws ds st hws hds _ hst
    obtain rfl : k = j := by omega
    obtain ⟨T, st', hT, hv, hacc, hr⟩ := run_leaf R W k cs ia oa code Sym Rf time hR hinj hS0
      hsym x ws ds (bf x.length) hws st hst
    refine ⟨st', ChunkRun.single hr (hT.trans hD) (bnd ws ds hws hds) (bnd ws ds hws hds), hv,
      fun i hi => ?_, ?_⟩
    · rw [hacc, update_of_ne]
      intro h
      rw [h] at hi
      simp at hi
    · rw [hacc]
      simp [Fin.last, valP, AltQuant, pre, List.take_of_length_le]
  | succ m ih =>
    intro j hj ws ds st hws hds hrest hst
    have hjk : j < k := by omega
    set jf : Fin k := ⟨j, hjk⟩ with hjf
    have node := run_node R W k cs ia oa code Sym Rf bf x D H hD1 hH j hjk ws ds hws hds hrest
      (ih (j + 1) (by omega))
    -- the level itself
    have hcall : (callL j : HL R.Λ k cs.length) = .enter jf := by simp [callL, hjk, hjf]
    rw [hcall]
    obtain ⟨hwj, hdj⟩ := hrest jf le_rfl
    have hlay : lay (KR := R.K) (W := W) x ws ds [] =
        lay x (update ws jf []) (update ds jf (bf x.length)) [] := by
      rw [← hwj, ← hdj, update_eq_self, update_eq_self]
    have hb₀ := bnd ws ds hws hds
    have r₁ := step_enter R W k cs ia oa code Sym jf st (lay x ws ds [])
    obtain ⟨st₂, c₂, hv₂, hacc₂, hval₂⟩ := node (bf x.length) []
      ⟨st.v, st.u, update st.acc jf.castSucc (!isEx jf), st.f⟩ (by simp) hst
    rw [← hlay] at c₂
    have r₃ := step_ret_none R W k cs ia oa code Sym jf st₂ (lay x ws ds []) (by simp [lay, hwj])
    refine ⟨_, (ChunkRun.single r₁ hD1 hb₀ hb₀).trans (c₂.trans (ChunkRun.single r₃ hD1 hb₀ hb₀)),
      hv₂, fun i hi => ?_, ?_⟩
    · change st₂.acc i = _
      rw [hacc₂ i hi]
      change update st.acc jf.castSucc _ i = _
      rw [update_of_ne (by intro h; rw [h] at hi; simp [hjf] at hi)]
    · change st₂.acc jf.castSucc = true ↔ _
      rw [hval₂]
      dsimp only
      rw [update_self]
      refine Iff.trans ?_ (valP_succ bf Rf x ws jf).symm
      unfold AggP
      cases isEx jf <;> simp [hjf]

/- The whole run of the host program: initialization, the outermost level and the output. -/
private theorem run_main (Rf : List Bool × List (List Bool) → Bool) (time : Polynomial ℕ)
    (hR : ∀ a, TM2OutputsInTime R
      (List.map ia.invFun (MetaMathlibExt.BitstringEncoding.bitEncode a))
      (some (List.map oa.invFun (MetaMathlibExt.BitstringEncoding.bitEncode (Rf a))))
      (time.eval (MetaMathlibExt.BitstringEncoding.bitEncode a).length))
    (hinj : Set.InjOn code Sym) (hS0 : ∀ g : R.Γ R.k₀, (⟨R.k₀, g⟩ : Σ q, R.Γ q) ∈ Sym)
    (hsym : ∀ l p, PushIn p (R.m l) → p ∈ Sym) (x : List Bool) (D H : ℕ)
    (hD : k * (2 * hornerV x.length cs + 3) + (2 * x.length + 3) +
      time.eval (6 * x.length + 1 + k * (6 * hornerV x.length cs + 1)) + 1 ≤ D)
    (hDi : 3 * (x.length + 1) +
        cs.length * (cs.sum * (x.length + 1) ^ cs.length * (3 * x.length + 5) + cs.sum + 5) +
        (hornerV x.length cs + 1) ≤ D) (hD1 : 1 ≤ D)
    (hH : x.length + hornerV x.length cs + 1 ≤ H) (st₀ : HS R.σ W k) :
    ∃ (st : HS R.σ W k) (o : Bool),
      ChunkRun (prog R W k cs ia oa code Sym) D H ⟨some .cpIn, st₀, in0 x⟩
        ⟨none, st, lay x (fun _ => []) (fun _ => hornerV x.length cs) [o]⟩ ∧
      (o = true ↔ AltQuant (fun n => hornerV n cs) k true Rf x) := by
  set b := hornerV x.length cs with hb
  obtain ⟨T, hT, r₁⟩ := run_init R W k cs ia oa code Sym x st₀
  have hb₀ : ∀ q, (in0 (KR := R.K) (W := W) (k := k) x q).length ≤ H := by
    intro q
    by_cases hq : q = .inp
    · subst hq; simp [in0]; omega
    · simp [in0, update_of_ne hq]
  have hb₁ := lay_bnd (KR := R.K) (W := W) (k := k) x (fun _ => []) (fun _ => b) b H (by simp)
    (fun _ => le_rfl) hH [] (by simp)
  obtain ⟨st₂, c₂, hv₂, -, hval₂⟩ := run_level R W k cs ia oa code Sym Rf time hR hinj hS0 hsym
    (fun n => hornerV n cs) x D H hD hD1 hH k 0 (by simp) (fun _ => []) (fun _ => b)
    (Flag.tag false) (by simp) (fun _ => le_rfl) (fun _ _ => ⟨rfl, rfl⟩) rfl
  rw [show (exitL 0 : HL R.Λ k cs.length) = .final by simp [exitL]] at c₂
  have r₃ := step_final R W k cs ia oa code Sym st₂ (lay x (fun _ => []) (fun _ => b) [])
  have hfin : update (lay (KR := R.K) (W := W) (k := k) x (fun _ => []) (fun _ => b) []) .out
      (st₂.acc 0 :: lay (KR := R.K) (W := W) (k := k) x (fun _ => []) (fun _ => b) [] .out) =
      lay (KR := R.K) (W := W) (k := k) x (fun _ => []) (fun _ => b) [st₂.acc 0] := by
    funext h; cases h <;> simp [lay]
  rw [hfin] at r₃
  have hb₂ := lay_bnd (KR := R.K) (W := W) (k := k) x (fun _ => []) (fun _ => b) b H (by simp)
    (fun _ => le_rfl) hH [st₂.acc 0] (by simp)
  refine ⟨st₂, st₂.acc 0, (ChunkRun.single r₁ (hT.trans hDi) hb₀ hb₁).trans
    (c₂.trans (ChunkRun.single r₃ hD1 hb₁ hb₂)), ?_⟩
  have h0 : (0 : Fin (k + 1)) = ⟨0, Nat.succ_pos k⟩ := rfl
  rw [h0, hval₂]
  simp [valP, pre]

end Correct

end Program

/-! ### Assembling the polynomial-space decider -/

section Assembly

open _root_.Turing Function Cslib.Complexity.TM2ToMultiTape

private instance {σR : Type} [Finite σR] {W k : ℕ} : Finite (HS σR W k) :=
  Finite.of_injective (fun st : HS σR W k => (st.v, st.u, st.acc, st.f))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; simpa using h)

/- A polynomial with natural coefficients is bounded by `c * n ^ d + c`. -/
private theorem poly_bound (Q : Polynomial ℕ) (n : ℕ) :
    Q.eval n ≤ Q.eval 1 * n ^ Q.natDegree + Q.eval 1 := by
  have h₁ : Q.eval 1 = ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i := by
    simp [Polynomial.eval_eq_sum_range]
  rw [h₁, Polynomial.eval_eq_sum_range, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · simp [Nat.zero_pow hi0]
  · calc Q.coeff i * n ^ i ≤ Q.coeff i * n ^ Q.natDegree :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hi')
      _ ≤ Q.coeff i * n ^ Q.natDegree + Q.coeff i := Nat.le_add_right _ _

private theorem indicator_eq {L : Set (List Bool)} {w : List Bool} {o : Bool}
    (h : o = true ↔ w ∈ L) : _root_.Turing.MultiTapeTM.indicator L w = o := by
  unfold _root_.Turing.MultiTapeTM.indicator
  by_cases hw : w ∈ L
  · simp only [hw, ite_true]; exact (h.mpr hw).symm
  · simp only [hw, ite_false]
    cases o
    · rfl
    · exact absurd (h.mp rfl) hw

/- Every language of a level of the polynomial hierarchy is in multi-tape PSPACE. -/
private theorem sigmaK_mem_pspace (k : ℕ) (L : DecisionProblem) (hL : L ∈ SigmaK k) :
    langOf L ∈ Cslib.Turing.MultiTapeTM.Classes.PSPACE := by
  classical
  obtain ⟨p, Rf, ⟨Mc⟩, hLq⟩ := hL
  let R := Mc.tm
  have : Fintype R.Λ := R.ΛFin
  have : Fintype R.σ := R.σFin
  have : Fintype (R.Γ R.k₀) := R.Γk₀Fin
  have : Fintype R.K := R.kFin
  let ia := Mc.inputAlphabet
  let oa := Mc.outputAlphabet
  let time := Mc.time
  have hR : ∀ a, TM2OutputsInTime R
      (List.map ia.invFun (MetaMathlibExt.BitstringEncoding.bitEncode a))
      (some (List.map oa.invFun (MetaMathlibExt.BitstringEncoding.bitEncode (Rf a))))
      (time.eval (MetaMathlibExt.BitstringEncoding.bitEncode a).length) := Mc.outputsFun
  -- the symbols that can appear on the stacks of the verifier
  let Sym : Set (Σ q, R.Γ q) := {g | g.1 = R.k₀ ∨ ∃ l, PushIn g (R.m l)}
  have hfin : Sym.Finite := by
    have h₁ : {g : Σ q, R.Γ q | g.1 = R.k₀}.Finite :=
      (Set.finite_range (Sigma.mk R.k₀ : R.Γ R.k₀ → Σ q, R.Γ q)).subset (by
        rintro ⟨q, g⟩ hq
        change q = R.k₀ at hq
        subst hq
        exact ⟨g, rfl⟩)
    have h₂ : {g : Σ q, R.Γ q | ∃ l, PushIn g (R.m l)}.Finite :=
      (Set.finite_iUnion fun l => pushIn_finite (R.m l)).subset (fun g ⟨l, hl⟩ =>
        Set.mem_iUnion.mpr ⟨l, hl⟩)
    exact h₁.union h₂
  have := hfin.fintype
  let W := Fintype.card Sym
  let eS := Fintype.equivFin Sym
  let code : (Σ q, R.Γ q) → Fin (W + 1) → Bool := fun g i =>
    if h : g ∈ Sym then decide ((eS ⟨g, h⟩ : ℕ) = (i : ℕ)) else false
  have hinj : Set.InjOn code Sym := by
    intro g hg g' hg' hc
    have := congrFun hc ⟨eS ⟨g, hg⟩, by omega⟩
    simp only [code, hg, hg', dite_true, decide_true] at this
    have h' : eS ⟨g, hg⟩ = eS ⟨g', hg'⟩ := Fin.ext (of_decide_eq_true this.symm).symm
    exact congrArg Subtype.val (eS.injective h')
  have hS0 : ∀ g : R.Γ R.k₀, (⟨R.k₀, g⟩ : Σ q, R.Γ q) ∈ Sym := fun _ => Or.inl rfl
  have hsym : ∀ l g, PushIn g (R.m l) → g ∈ Sym := fun l _ h => Or.inr ⟨l, h⟩
  -- the coefficients of the witness bound, highest degree first
  let cs := (List.range (p.natDegree + 1)).reverse.map p.coeff
  have hcs : ∀ n, hornerV n cs = p.eval n := hornerV_eval p
  -- the host program on stacks numbered by `Fin k'`
  let eK := Fintype.equivFin (HK R.K W k)
  let k' := Fintype.card (HK R.K W k)
  let M' : HL R.Λ k cs.length → Stmt k' (HL R.Λ k cs.length) (HS R.σ W k) :=
    fun l => renS eK (prog R W k cs ia oa code Sym l)
  let st₀ : HS R.σ W k := ⟨R.initialState, fun _ => none, fun _ => false, none⟩
  obtain ⟨N, tm, htm⟩ := spaceDecider M' .cpIn st₀ (eK .inp) (eK .out)
  -- resources, as polynomials in the input length
  let S := cs.sum
  let Lc := cs.length
  let QD : Polynomial ℕ :=
    ((k : Polynomial ℕ) * (2 * p + 3) + (2 * Polynomial.X + 3) +
      time.comp (6 * Polynomial.X + 1 + (k : Polynomial ℕ) * (6 * p + 1)) + 1) +
    (3 * (Polynomial.X + 1) + (Lc : Polynomial ℕ) * ((S : Polynomial ℕ) *
      (Polynomial.X + 1) ^ Lc * (3 * Polynomial.X + 5) + (S : Polynomial ℕ) + 5) + (p + 1)) + 1
  let C := cycleBound M'
  let QS : Polynomial ℕ := (k' : Polynomial ℕ) * (2 * (Polynomial.X + p + 1 + 3 * Polynomial.X +
    6 + (C : Polynomial ℕ) * QD) + 1)
  have hrun : ∀ x : List Bool, ∃ o : Bool, (o = true ↔ x ∈ langOf L) ∧ tm.Computes x [o] ∧
      (∃ T, tm.RunsInTime x T) ∧ tm.RunsInSpace x (QS.eval x.length) := by
    intro x
    let D := QD.eval x.length
    let H := x.length + p.eval x.length + 1
    have hD : k * (2 * hornerV x.length cs + 3) + (2 * x.length + 3) +
        time.eval (6 * x.length + 1 + k * (6 * hornerV x.length cs + 1)) + 1 ≤ D := by
      simp only [D, QD, Lc, S, hcs, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one,
        Polynomial.eval_pow, Nat.cast_id]
      omega
    have hDi : 3 * (x.length + 1) +
        cs.length * (cs.sum * (x.length + 1) ^ cs.length * (3 * x.length + 5) + cs.sum + 5) +
        (hornerV x.length cs + 1) ≤ D := by
      simp only [D, QD, Lc, S, hcs, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one,
        Polynomial.eval_pow, Nat.cast_id]
      omega
    have hD1 : 1 ≤ D := by
      simp only [D, QD, Polynomial.eval_add, Polynomial.eval_one]
      omega
    have hH : x.length + hornerV x.length cs + 1 ≤ H := by rw [hcs]
    obtain ⟨st, o, hc, ho⟩ := run_main R W k cs ia oa code Sym Rf time hR hinj hS0 hsym x D H
      hD hDi hD1 hH st₀
    have hc' := hc.ren eK
    have hin : renC eK (⟨some HL.cpIn, st₀, in0 x⟩ :
          TM2.Cfg (fun _ : HK R.K W k => Bool) (HL R.Λ k cs.length) (HS R.σ W k)) =
        (⟨some HL.cpIn, st₀, loaded (eK .inp) x⟩ :
          TM2.Cfg (fun _ : Fin k' => Bool) (HL R.Λ k cs.length) (HS R.σ W k)) := by
      simp only [renC, in0, loaded]
      congr 1
      rw [← update_comp_symm]
      rfl
    rw [hin] at hc'
    obtain ⟨hcomp, htime, hspace⟩ := htm x D H _ o hc' rfl (by simp [renC, lay])
    refine ⟨o, ?_, hcomp, htime, hspace.mono (le_of_eq ?_)⟩
    · rw [ho, show (fun n => hornerV n cs) = fun n => p.eval n from funext hcs, ← hLq]
      rfl
    · simp only [QS, H, D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast,
        Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.cast_id]
      ring
  choose o ho hcomp htime hspace using hrun
  choose T hT using htime
  let t : ℕ → ℕ := fun n =>
    ((Finset.univ : Finset (Fin n → Bool)).image List.ofFn).sup fun w => T w
  refine Set.mem_iUnion.mpr ⟨QS.natDegree, Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mpr
    ⟨QS.eval 1, QS.eval 1, k', Fin N, inferInstance, tm, fun w => ?_, fun w => ?_, t,
      fun w => ?_⟩⟩
  · rw [indicator_eq (ho w)]
    exact hcomp w
  · exact (hspace w).mono (poly_bound QS w.length)
  · refine (hT w).mono (Finset.le_sup (f := fun w => T w) ?_)
    exact Finset.mem_image.mpr ⟨fun i => w[i], Finset.mem_univ _, List.ofFn_getElem⟩

end Assembly

/-- **The polynomial hierarchy is contained in PSPACE.** Every decision problem in the polynomial
hierarchy PH belongs to PSPACE.

Source: L. J. Stockmeyer, "The
polynomial-time hierarchy", Theoretical Computer Science 3 (1977), 1-22; S. Arora and B.
Barak, Computational Complexity: A Modern Approach, 2009, Theorem 5.4. -/
public theorem ph_subset_pspace :
    PH ⊆ PSPACE
    := by
  intro L hL
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hL
  exact sigmaK_mem_pspace k L hk

end MetaMathlibExt.Complexity.KeyTheorems.PHSubsetPSPACE

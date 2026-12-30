/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Eval.Prog
public import MathlibExt.Computability.TuringMachine.Program
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import CSLibExt.Computability.Complexity.Host

/-!
# Compiling structured stack programs to multi-stack machines

A structured stack program `p` (`StackProg.Program`) is compiled to statements of a `TM2` machine
whose stacks are the registers below a bound `m` (plus one stack collecting the larger registers)
and two private stacks for each label, all over the alphabet `Bool`, with a `Bool` internal state.
From the entry label, with the registers holding a state `s`, the compiled machine reaches its
continuation in exactly `steps p s` steps with the registers holding `exec p s`. A loop at its head
label counts its rounds in unary on a private stack, filled by moving the loop register away and
back.

The only public result is `isPolyTime_of_prog`: a program that starts with its input bits on one
register and ends with the single bit `L x` on another, within a polynomial number of steps,
yields a polynomial-time decider for `L` (through `Host.isPolyTime_decider`). Everything else in
this file is the compiler and its correctness proof.
-/


namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.StackProg

open Turing Function MetaMathlibExt.TM2Program Cslib.Complexity

/-- **Loop labels.** The three labels of a loop of a structured stack program: the label that
moves the loop register onto a private stack, the label that moves it back while counting its
length on a second private stack, and the loop head. -/
inductive LoopLabel | mv | cnt | hd
  deriving DecidableEq

/-- Loop labels are finite. -/
instance LoopLabel.instFintypeEnumFix : Fintype LoopLabel where
  elems := ⟨↑[LoopLabel.mv, .cnt, .hd], by decide⟩
  complete := fun x => by cases x <;> decide

/-- **Labels of a structured stack program.** One label for the empty program, a push or a pop;
for a branch, one label for the test and the labels of its three programs; for a sequence, the
labels of its two parts; and for a loop, the three loop labels and the labels of its body. -/
def Label : Program → Type
  | .skip => Unit
  | .push _ _ => Unit
  | .pop _ => Unit
  | .branch _ p₀ p₁ p₂ => Unit ⊕ Label p₀ ⊕ Label p₁ ⊕ Label p₂
  | .seq p q => Label p ⊕ Label q
  | .loop _ p => LoopLabel ⊕ Label p

/-- Labels of a program have decidable equality. -/
instance instDecidableEqLabel : (p : Program) → DecidableEq (Label p)
  | .skip => inferInstanceAs (DecidableEq Unit)
  | .push _ _ => inferInstanceAs (DecidableEq Unit)
  | .pop _ => inferInstanceAs (DecidableEq Unit)
  | .branch _ p₀ p₁ p₂ =>
      letI := instDecidableEqLabel p₀
      letI := instDecidableEqLabel p₁
      letI := instDecidableEqLabel p₂
      inferInstanceAs (DecidableEq (Unit ⊕ Label p₀ ⊕ Label p₁ ⊕ Label p₂))
  | .seq p q =>
      letI := instDecidableEqLabel p
      letI := instDecidableEqLabel q
      inferInstanceAs (DecidableEq (Label p ⊕ Label q))
  | .loop _ p =>
      letI := instDecidableEqLabel p
      inferInstanceAs (DecidableEq (LoopLabel ⊕ Label p))

/-- Labels of a program are finite. -/
instance instFintypeLabel : (p : Program) → Fintype (Label p)
  | .skip => inferInstanceAs (Fintype Unit)
  | .push _ _ => inferInstanceAs (Fintype Unit)
  | .pop _ => inferInstanceAs (Fintype Unit)
  | .branch _ p₀ p₁ p₂ =>
      letI := instFintypeLabel p₀
      letI := instFintypeLabel p₁
      letI := instFintypeLabel p₂
      inferInstanceAs (Fintype (Unit ⊕ Label p₀ ⊕ Label p₁ ⊕ Label p₂))
  | .seq p q =>
      letI := instFintypeLabel p
      letI := instFintypeLabel q
      inferInstanceAs (Fintype (Label p ⊕ Label q))
  | .loop _ p =>
      letI := instFintypeLabel p
      inferInstanceAs (Fintype (LoopLabel ⊕ Label p))

/-- **Entry label of a structured stack program.** The label where a run of the program starts:
the only label of a primitive, the test of a branch, the entry of the first part of a sequence,
and the first set-up label of a loop. -/
def entry : (p : Program) → Label p
  | .skip => ()
  | .push _ _ => ()
  | .pop _ => ()
  | .branch _ _ _ _ => .inl ()
  | .seq p _ => .inl (entry p)
  | .loop _ _ => .inl .mv

/-- **Stacks of a compiled program.** For a label type $\Lambda$ and a register bound $m$, the
stacks are the registers $0, \dots, m$ (the last one collecting all registers $\ge m$) and two
private stacks $(\lambda, b)$ for each label $\lambda \in \Lambda$ and bit $b$. -/
abbrev Stk (Λ : Type) (m : ℕ) : Type := Fin (m + 1) ⊕ (Λ × Bool)

/-- **Stack of a register.** Register $r$ is kept on stack $\min(r, m)$. -/
def reg (m r : ℕ) : Fin (m + 1) := ⟨min r m, by omega⟩

/-- **Alphabets of a compiled program.** Every stack holds booleans. -/
abbrev GB (Λ : Type) (m : ℕ) : Stk Λ m → Type := fun _ => Bool

/-- **Statements of a compiled program.** Multi-stack machine statements over the stacks of a
compiled program, with boolean alphabets, labels $\Lambda$ and a boolean internal state. -/
abbrev Stm (Λ : Type) (m : ℕ) : Type := TM2.Stmt (GB Λ m) Λ Bool

variable {Λ : Type} [DecidableEq Λ] {m : ℕ}

/-- **Moving a stack.** At label $\ell$: if stack $a$ is nonempty, pop its top bit, push it on
$b$ and go to $\ell$; otherwise go to $\ell'$. Run at $\ell$, it moves $a$ onto $b$, reversed. -/
def mvS (a b : Stk Λ m) (self next : Λ) : Stm Λ m :=
  .peek a (fun _ o => o.isSome) (.branch id
    (.pop a (fun _ o => o.getD false) (.push b id (.goto fun _ => self)))
    (.goto fun _ => next))

/-- **Moving a stack while counting.** At label $\ell$: if stack $a$ is nonempty, pop its top bit,
push it on $b$, push a unit (true) on $c$ and go to $\ell$; otherwise go to $\ell'$. -/
def cntS (a b c : Stk Λ m) (self next : Λ) : Stm Λ m :=
  .peek a (fun _ o => o.isSome) (.branch id
    (.pop a (fun _ o => o.getD false)
      (.push b id (.push c (fun _ => true) (.goto fun _ => self))))
    (.goto fun _ => next))

/-- **Three-way test.** Go to $\ell_0$ if stack $a$ is empty, to $\ell_1$ if its top bit is false
and to $\ell_2$ if its top bit is true. -/
def testS (a : Stk Λ m) (l₀ l₁ l₂ : Λ) : Stm Λ m :=
  .peek a (fun _ o => o.isSome) (.branch id
    (.peek a (fun _ o => o.getD false) (.branch id (.goto fun _ => l₂) (.goto fun _ => l₁)))
    (.goto fun _ => l₀))

/-- **Loop head.** Pop the counter stack $c$; go to $\ell$ (the body) if something was popped and
to $\ell'$ (the exit) otherwise. -/
def hdS (c : Stk Λ m) (body next : Λ) : Stm Λ m :=
  .pop c (fun _ o => o.isSome) (.branch id (.goto fun _ => body) (.goto fun _ => next))

/-- **Compiled statements of a structured stack program.** For a placement $\iota$ of the labels
of a program into $\Lambda$ and a continuation label $k$: the empty program goes to $k$; a push or
a pop acts on the stack of its register and goes to $k$; a branch tests its register and goes to
the entry of the program chosen; a sequence runs its first part with the entry of the second part
as continuation; a loop with head $h$ moves its register onto the private stack $(h, 1)$, moves it
back while pushing one unit per bit on $(h, 0)$, and then at $h$ pops $(h, 0)$, running the body
(with continuation $h$) while units remain and going to $k$ afterwards. -/
def code (m : ℕ) : (p : Program) → (Label p → Λ) → Λ → Label p → Stm Λ m
  | .skip, _, k, _ => .goto fun _ => k
  | .push b r, _, k, _ => .push (.inl (reg m r)) (fun _ => b) (.goto fun _ => k)
  | .pop r, _, k, _ => .pop (.inl (reg m r)) (fun v _ => v) (.goto fun _ => k)
  | .branch r p₀ p₁ p₂, ι, _, .inl _ =>
      testS (.inl (reg m r)) (ι (.inr (.inl (entry p₀)))) (ι (.inr (.inr (.inl (entry p₁)))))
        (ι (.inr (.inr (.inr (entry p₂)))))
  | .branch _ p₀ _ _, ι, k, .inr (.inl l) => code m p₀ (fun l => ι (.inr (.inl l))) k l
  | .branch _ _ p₁ _, ι, k, .inr (.inr (.inl l)) =>
      code m p₁ (fun l => ι (.inr (.inr (.inl l)))) k l
  | .branch _ _ _ p₂, ι, k, .inr (.inr (.inr l)) =>
      code m p₂ (fun l => ι (.inr (.inr (.inr l)))) k l
  | .seq p q, ι, _, .inl l => code m p (fun l => ι (.inl l)) (ι (.inr (entry q))) l
  | .seq _ q, ι, k, .inr l => code m q (fun l => ι (.inr l)) k l
  | .loop r _, ι, _, .inl .mv =>
      mvS (.inl (reg m r)) (.inr (ι (.inl .hd), true)) (ι (.inl .mv)) (ι (.inl .cnt))
  | .loop r _, ι, _, .inl .cnt =>
      cntS (.inr (ι (.inl .hd), true)) (.inl (reg m r)) (.inr (ι (.inl .hd), false))
        (ι (.inl .cnt)) (ι (.inl .hd))
  | .loop _ p, ι, k, .inl .hd => hdS (.inr (ι (.inl .hd), false)) (ι (.inr (entry p))) k
  | .loop _ p, ι, _, .inr l => code m p (fun l => ι (.inr l)) (ι (.inl .hd)) l

/-- **Registers held on the stacks.** Stack contents $S$ represent a state $s$ below $m$ when the
stack of every register $r < m$ holds $s(r)$. -/
def Rep (m : ℕ) (s : State) (S : Stk Λ m → List Bool) : Prop :=
  ∀ r, r < m → S (.inl (reg m r)) = s r

theorem reg_val {r : ℕ} (h : r < m) : (reg m r).val = r := by simp [reg]; omega

theorem reg_ne {r r' : ℕ} (h : r < m) (h' : r' < m) (hne : r' ≠ r) : reg m r' ≠ reg m r := by
  intro e
  have := congrArg Fin.val e
  rw [reg_val h, reg_val h'] at this
  exact hne this

theorem Rep.upd {s : State} {S : Stk Λ m → List Bool} (hS : Rep m s S) {r : ℕ} (hr : r < m)
    (l : List Bool) : Rep m (update s r l) (update S (.inl (reg m r)) l) := by
  intro r' hr'
  by_cases e : r' = r
  · subst e; simp
  · rw [update_of_ne (fun h => reg_ne hr hr' e (Sum.inl_injective h)), update_of_ne e, hS r' hr']

theorem Rep.updR {s : State} {S : Stk Λ m → List Bool} (hS : Rep m s S) (x : Λ × Bool)
    (l : List Bool) : Rep m s (update S (.inr x) l) := by
  intro r hr
  rw [update_of_ne (by simp), hS r hr]

/-- **Private stacks of a program are empty.** For a placement $\iota$ of the labels of a program,
every private stack of a placed label is empty. -/
def Emp {L : Type} (ι : L → Λ) (S : Stk Λ m → List Bool) : Prop :=
  ∀ l b, S (.inr (ι l, b)) = []

/-- **Private stacks outside a program are unchanged.** For a placement $\iota$ of the labels of
a program, $S'$ agrees with $S$ on every private stack of a label outside the image of $\iota$. -/
def Fr {L : Type} (ι : L → Λ) (S S' : Stk Λ m → List Bool) : Prop :=
  ∀ x b, (∀ l, ι l ≠ x) → S' (.inr (x, b)) = S (.inr (x, b))

variable {M : Λ → Stm Λ m}

theorem Run.stk_eq {n : ℕ} {c : TM2.Cfg (GB Λ m) Λ Bool} {l : Option Λ} {v : Bool}
    {S S' : Stk Λ m → List Bool} (h : Run M n c ⟨l, v, S⟩) (e : S = S') :
    Run M n c ⟨l, v, S'⟩ := e ▸ h

theorem upd_eq_ite (S : Stk Λ m → List Bool) (a : Stk Λ m) (l : List Bool) (q : Stk Λ m) :
    update S a l q = if q = a then l else S q := by
  by_cases h : q = a
  · subst h; simp
  · simp [h]

theorem upd_inr_ne {S : Stk Λ m → List Bool} {x y : Λ × Bool} (h : y ≠ x) (l : List Bool) :
    update S (.inr x) l (.inr y) = S (.inr y) :=
  update_of_ne (fun e => h (Sum.inr_injective e)) _ _

theorem mv_run {a b : Stk Λ m} {self next : Λ} (hp : M self = mvS a b self next) (hab : a ≠ b) :
    ∀ (xs : List Bool) (v : Bool) (S : Stk Λ m → List Bool), S a = xs →
      Run M (xs.length + 1) ⟨some self, v, S⟩
        ⟨some next, false, update (update S a []) b (xs.reverse ++ S b)⟩ := by
  intro xs
  induction xs with
  | nil =>
      intro v S hS
      have h : Run M 1 ⟨some self, v, S⟩ ⟨some next, false, S⟩ :=
        Run.single (by simp [hp, mvS, TM2.stepAux, hS])
      refine Run.stk_eq h ?_
      funext q
      simp only [upd_eq_ite]
      split_ifs <;> simp_all
  | cons x xs ih =>
      intro v S hS
      have hstep : TM2.step M ⟨some self, v, S⟩ =
          some ⟨some self, x, update (update S a xs) b (x :: S b)⟩ := by
        simp [TM2.step, hp, mvS, TM2.stepAux, hS, update_of_ne hab.symm]
      refine Run.stk_eq (Run.head hstep (ih x (update (update S a xs) b (x :: S b))
        (by simp [update_of_ne hab]))) ?_
      funext q
      simp only [upd_eq_ite]
      split_ifs <;> simp_all

theorem cnt_run {a b c : Stk Λ m} {self next : Λ} (hp : M self = cntS a b c self next)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ (xs : List Bool) (v : Bool) (S : Stk Λ m → List Bool), S a = xs →
      Run M (xs.length + 1) ⟨some self, v, S⟩
        ⟨some next, false, update (update (update S a []) b (xs.reverse ++ S b)) c
          (List.replicate xs.length true ++ S c)⟩ := by
  intro xs
  induction xs with
  | nil =>
      intro v S hS
      have h : Run M 1 ⟨some self, v, S⟩ ⟨some next, false, S⟩ :=
        Run.single (by simp [hp, cntS, TM2.stepAux, hS])
      refine Run.stk_eq h ?_
      funext q
      simp only [upd_eq_ite]
      split_ifs <;> simp_all
  | cons x xs ih =>
      intro v S hS
      have hstep : TM2.step M ⟨some self, v, S⟩ =
          some ⟨some self, x, update (update (update S a xs) b (x :: S b)) c (true :: S c)⟩ := by
        simp [TM2.step, hp, cntS, TM2.stepAux, hS, update_of_ne hab.symm,
          update_of_ne hac.symm, update_of_ne hbc.symm]
      refine Run.stk_eq (Run.head hstep (ih x
        (update (update (update S a xs) b (x :: S b)) c (true :: S c))
        (by simp [update_of_ne hab, update_of_ne hac]))) ?_
      funext q
      simp only [upd_eq_ite]
      split_ifs <;> simp_all [List.replicate_succ']

theorem setup_run {a w c : Stk Λ m} {l₁ l₂ l₃ : Λ} (h₁ : M l₁ = mvS a w l₁ l₂)
    (h₂ : M l₂ = cntS w a c l₂ l₃) (haw : a ≠ w) (hac : a ≠ c) (hwc : w ≠ c) (xs : List Bool)
    (v : Bool) (S : Stk Λ m → List Bool) (ha : S a = xs) (hw : S w = []) (hc : S c = []) :
    Run M (2 * xs.length + 2) ⟨some l₁, v, S⟩
      ⟨some l₃, false, update S c (List.replicate xs.length true)⟩ := by
  have r₁ := mv_run h₁ haw xs v S ha
  have r₂ := cnt_run h₂ haw.symm hwc hac xs.reverse false
    (update (update S a []) w (xs.reverse ++ S w)) (by simp [hw])
  refine (Run.stk_eq (r₁.trans r₂) ?_).of_eq (by simp; omega)
  funext q
  simp only [upd_eq_ite]
  split_ifs <;> simp_all

theorem test_run {a : Stk Λ m} {l l₀ l₁ l₂ : Λ} (hp : M l = testS a l₀ l₁ l₂) (v : Bool)
    (S : Stk Λ m → List Bool) :
    ∃ v', Run M 1 ⟨some l, v, S⟩
      ⟨some (match (S a).head? with
        | none => l₀
        | some false => l₁
        | some true => l₂), v', S⟩ := by
  rcases h : (S a).head? with _ | _ | _
  · exact ⟨false, Run.single (by simp [hp, testS, TM2.stepAux, h])⟩
  · exact ⟨false, Run.single (by simp [hp, testS, TM2.stepAux, h])⟩
  · exact ⟨true, Run.single (by simp [hp, testS, TM2.stepAux, h])⟩

theorem hd_run_cons {c : Stk Λ m} {l body next : Λ} (hp : M l = hdS c body next) (v : Bool)
    {S : Stk Λ m → List Bool} {x : Bool} {xs : List Bool} (hS : S c = x :: xs) :
    Run M 1 ⟨some l, v, S⟩ ⟨some body, true, update S c xs⟩ :=
  Run.single (by simp [hp, hdS, TM2.stepAux, hS])

theorem hd_run_nil {c : Stk Λ m} {l body next : Λ} (hp : M l = hdS c body next) (v : Bool)
    {S : Stk Λ m → List Bool} (hS : S c = []) :
    Run M 1 ⟨some l, v, S⟩ ⟨some next, false, S⟩ := by
  refine Run.single ?_
  have hu : update S c [] = S := by rw [← hS, update_eq_self]
  simp [hp, hdS, TM2.stepAux, hS, hu]

theorem code_run : ∀ (p : Program), RegsBelow m p → ∀ (ι : Label p → Λ), Injective ι → ∀ (k : Λ),
    (∀ l, M (ι l) = code m p ι k l) → ∀ (s : State) (S : Stk Λ m → List Bool) (v : Bool),
    Rep m s S → Emp ι S →
    ∃ v' S', Run M (steps p s) ⟨some (ι (entry p)), v, S⟩ ⟨some k, v', S'⟩ ∧
      Rep m (exec p s) S' ∧ Emp ι S' ∧ Fr ι S S' := by
  intro p
  induction p with
  | skip =>
      intro _ ι _ k hM s S v hS hE
      exact ⟨v, S, Run.single (by rw [hM]; rfl), hS, hE, fun _ _ _ => rfl⟩
  | push b r =>
      intro hr ι _ k hM s S v hS hE
      refine ⟨v, update S (.inl (reg m r)) (b :: S (.inl (reg m r))),
        Run.single (by rw [hM]; rfl), ?_, fun l b' => ?_, fun x b' _ => ?_⟩
      · rw [hS r hr]; exact hS.upd hr _
      · rw [update_of_ne (by simp), hE]
      · rw [update_of_ne (by simp)]
  | pop r =>
      intro hr ι _ k hM s S v hS hE
      refine ⟨v, update S (.inl (reg m r)) (S (.inl (reg m r))).tail,
        Run.single (by rw [hM]; rfl), ?_, fun l b' => ?_, fun x b' _ => ?_⟩
      · rw [hS r hr]; exact hS.upd hr _
      · rw [update_of_ne (by simp), hE]
      · rw [update_of_ne (by simp)]
  | branch r p₀ p₁ p₂ ih₀ ih₁ ih₂ =>
      intro hr ι hι k hM s S v hS hE
      obtain ⟨v₁, r₁⟩ := test_run (M := M) (hM (.inl ())) v S
      rw [hS r hr.1] at r₁
      rcases h : (s r).head? with _ | _ | _ <;> rw [h] at r₁ <;> dsimp only at r₁
      · obtain ⟨v', S', r₂, hS', hE', hF'⟩ := ih₀ hr.2.1 (fun l => ι (.inr (.inl l)))
          (fun a b e => Sum.inl_injective (Sum.inr_injective (hι e))) k (fun l => hM _) s S v₁
          hS (fun l b => hE _ b)
        refine ⟨v', S', (r₁.trans r₂).of_eq ?_, ?_, ?_, ?_⟩
        · simp [steps, h]
        · simpa [exec, h] using hS'
        · rintro (l | l | l | l) b
          · exact (hF' _ b (fun l' e => Sum.inr_ne_inl (hι e))).trans (hE _ b)
          · exact hE' l b
          · exact (hF' _ b (fun l' e => Sum.inl_ne_inr (Sum.inr_injective (hι e)))).trans
              (hE _ b)
          · exact (hF' _ b (fun l' e => Sum.inl_ne_inr (Sum.inr_injective (hι e)))).trans
              (hE _ b)
        · exact fun x b hx => hF' x b (fun l => hx _)
      · obtain ⟨v', S', r₂, hS', hE', hF'⟩ := ih₁ hr.2.2.1 (fun l => ι (.inr (.inr (.inl l))))
          (fun a b e => Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (hι e)))) k
          (fun l => hM _) s S v₁ hS (fun l b => hE _ b)
        refine ⟨v', S', (r₁.trans r₂).of_eq ?_, ?_, ?_, ?_⟩
        · simp [steps, h]
        · simpa [exec, h] using hS'
        · rintro (l | l | l | l) b
          · exact (hF' _ b (fun l' e => Sum.inr_ne_inl (hι e))).trans (hE _ b)
          · exact (hF' _ b (fun l' e => Sum.inr_ne_inl (Sum.inr_injective (hι e)))).trans
              (hE _ b)
          · exact hE' l b
          · exact (hF' _ b (fun l' e =>
              Sum.inl_ne_inr (Sum.inr_injective (Sum.inr_injective (hι e))))).trans (hE _ b)
        · exact fun x b hx => hF' x b (fun l => hx _)
      · obtain ⟨v', S', r₂, hS', hE', hF'⟩ := ih₂ hr.2.2.2 (fun l => ι (.inr (.inr (.inr l))))
          (fun a b e => Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (hι e)))) k
          (fun l => hM _) s S v₁ hS (fun l b => hE _ b)
        refine ⟨v', S', (r₁.trans r₂).of_eq ?_, ?_, ?_, ?_⟩
        · simp [steps, h]
        · simpa [exec, h] using hS'
        · rintro (l | l | l | l) b
          · exact (hF' _ b (fun l' e => Sum.inr_ne_inl (hι e))).trans (hE _ b)
          · exact (hF' _ b (fun l' e => Sum.inr_ne_inl (Sum.inr_injective (hι e)))).trans
              (hE _ b)
          · exact (hF' _ b (fun l' e =>
              Sum.inr_ne_inl (Sum.inr_injective (Sum.inr_injective (hι e))))).trans (hE _ b)
          · exact hE' l b
        · exact fun x b hx => hF' x b (fun l => hx _)
  | seq p q ihp ihq =>
      intro hr ι hι k hM s S v hS hE
      obtain ⟨v₁, S₁, r₁, hS₁, hE₁, hF₁⟩ := ihp hr.1 (fun l => ι (.inl l))
        (fun a b e => Sum.inl_injective (hι e)) (ι (.inr (entry q))) (fun l => hM _) s S v hS
        (fun l b => hE _ b)
      obtain ⟨v₂, S₂, r₂, hS₂, hE₂, hF₂⟩ := ihq hr.2 (fun l => ι (.inr l))
        (fun a b e => Sum.inr_injective (hι e)) k (fun l => hM _) (exec p s) S₁ v₁ hS₁
        (fun l b => (hF₁ _ b (fun l' e => Sum.inl_ne_inr (hι e))).trans (hE _ b))
      refine ⟨v₂, S₂, r₁.trans r₂, hS₂, ?_, ?_⟩
      · rintro (l | l) b
        · exact (hF₂ _ b (fun l' e => Sum.inr_ne_inl (hι e))).trans (hE₁ l b)
        · exact hE₂ l b
      · exact fun x b hx => (hF₂ x b (fun l => hx _)).trans (hF₁ x b (fun l => hx _))
  | loop r p ih =>
      intro hr ι hι k hM s S v hS hE
      have hιp : Injective fun l => ι (.inr l) := fun a b e => Sum.inr_injective (hι e)
      have hnot : ∀ l, ι (.inr l) ≠ ι (.inl .hd) := fun l e => Sum.inr_ne_inl (hι e)
      have r₁ := setup_run (M := M) (hM (.inl .mv)) (hM (.inl .cnt)) (by simp) (by simp)
        (by simp) (s r) v S (hS r hr.1) (hE _ _) (hE _ _)
      have rounds : ∀ (j : ℕ) (s' : State) (T : Stk Λ m → List Bool) (v' : Bool),
          Rep m s' T → T (.inr (ι (.inl .hd), false)) = List.replicate j true →
          T (.inr (ι (.inl .hd), true)) = [] → Emp (fun l => ι (.inr l)) T →
          ∃ v'' T', Run M (iterSteps (steps p) (exec p) j s' + 1)
              ⟨some (ι (.inl .hd)), v', T⟩ ⟨some k, v'', T'⟩ ∧
            Rep m ((exec p)^[j] s') T' ∧ T' (.inr (ι (.inl .hd), false)) = [] ∧
            T' (.inr (ι (.inl .hd), true)) = [] ∧ Emp (fun l => ι (.inr l)) T' ∧
            ∀ x b, (∀ l, ι (.inr l) ≠ x) → x ≠ ι (.inl .hd) →
              T' (.inr (x, b)) = T (.inr (x, b)) := by
        intro j
        induction j with
        | zero =>
            intro s' T v' hT hTC hTW hTE
            exact ⟨false, T, (hd_run_nil (hM (.inl .hd)) v' hTC).of_eq (by simp [iterSteps]), hT,
              hTC, hTW, hTE, fun _ _ _ _ => rfl⟩
        | succ j ihj =>
            intro s' T v' hT hTC hTW hTE
            have rh := hd_run_cons (hM (.inl .hd)) v' (show _ = true :: List.replicate j true
              from hTC)
            obtain ⟨v₁, T₂, rb, hT₂, hE₂, hF₂⟩ := ih hr.2 (fun l => ι (.inr l)) hιp
              (ι (.inl .hd)) (fun l => hM _) s'
              (update T (.inr (ι (.inl .hd), false)) (List.replicate j true)) true
              (hT.updR _ _)
              (fun l b => (upd_inr_ne (fun e => hnot l (congrArg Prod.fst e)) _).trans
                (hTE l b))
            obtain ⟨v₃, T₃, rr, hT₃, hC₃, hW₃, hE₃, hF₃⟩ := ihj (exec p s') T₂ v₁ hT₂
              ((hF₂ _ false (fun l => hnot l)).trans (by simp))
              ((hF₂ _ true (fun l => hnot l)).trans ((upd_inr_ne (by simp) _).trans hTW)) hE₂
            refine ⟨v₃, T₃, ((rh.trans rb).trans rr).of_eq ?_, ?_, hC₃, hW₃, hE₃, ?_⟩
            · simp only [iterSteps]; omega
            · rwa [iterate_succ_apply]
            · intro x b hx hx₀
              rw [hF₃ x b hx hx₀, hF₂ x b hx]
              exact upd_inr_ne (fun e => hx₀ (congrArg Prod.fst e)) _
      obtain ⟨v₃, S₃, r₃, hS₃, hC₃, hW₃, hE₃, hF₃⟩ := rounds (s r).length s
        (update S (.inr (ι (.inl .hd), false)) (List.replicate (s r).length true)) false
        (hS.updR _ _) (by simp) ((upd_inr_ne (by simp) _).trans (hE (.inl .hd) true))
        (fun l b => (upd_inr_ne (fun e => hnot l (congrArg Prod.fst e)) _).trans
          (hE (.inr l) b))
      refine ⟨v₃, S₃, (r₁.trans r₃).of_eq ?_, hS₃, ?_, ?_⟩
      · simp only [steps]; omega
      · rintro (l | l) b
        · by_cases hl : l = .hd
          · subst hl
            cases b
            · exact hC₃
            · exact hW₃
          · have hne : ι (.inl l) ≠ ι (.inl .hd) := fun e => hl (Sum.inl_injective (hι e))
            rw [hF₃ _ b (fun l' e => Sum.inr_ne_inl (hι e)) hne]
            exact (upd_inr_ne (fun e => hne (congrArg Prod.fst e)) _).trans (hE (.inl l) b)
        · exact hE₃ l b
      · intro x b hx
        have hx₀ : x ≠ ι (.inl .hd) := fun e => hx _ e.symm
        rw [hF₃ x b (fun l => hx _) hx₀]
        exact upd_inr_ne (fun e => hx₀ (congrArg Prod.fst e)) _


/-- **Labels of a whole program.** The labels of a program together with one extra label, where
the run halts. -/
abbrev GL (P : Program) : Type := Label P ⊕ Unit

/-- **The machine of a whole program.** The compiled statements of a program, placed by the left
injection, with the extra label as continuation; at the extra label the machine halts. -/
def gprog (m : ℕ) (P : Program) : GL P → Stm (GL P) m
  | .inl l => code m P Sum.inl (Sum.inr ()) l
  | .inr _ => .halt

/-- **The component of a program.** The compiled machine of a program with register bound $m$,
as a component machine: its stacks are the register and private stacks, all with boolean
alphabets, and its labels those of the whole program. -/
noncomputable def comp (m : ℕ) (P : Program) : Host.Comp where
  K := Stk (GL P) m
  Γ := GB (GL P) m
  finΓ := fun _ => inferInstanceAs (Fintype Bool)
  L := GL P
  prog := gprog m P
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := fun k => Finset.mem_toList.mpr (Finset.mem_univ k)

public theorem isPolyTime_of_prog (P : Program) (m : ℕ) (hP : RegsBelow m P) (rX rO : ℕ)
    (hX : rX < m)
    (hO : rO < m) (L : List Bool → Bool) (p : Polynomial ℕ)
    (hsem : ∀ x, exec P (update (fun _ => []) rX x) rO = [L x])
    (hcost : ∀ x, steps P (update (fun _ => []) rX x) ≤ p.eval x.length) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime L := by
  refine Host.isPolyTime_decider (c := comp m P) (cX := (.inl (reg m rX) : Stk (GL P) m))
    (cO := (.inl (reg m rO) : Stk (GL P) m)) (gX := id) (start := (.inl (entry P) : GL P))
    (done := (.inr () : GL P)) (Equiv.refl Bool) L p rfl fun x => ?_
  have hS : Rep m (update (fun _ => []) rX x)
      (update (fun _ => []) (.inl (reg m rX) : Stk (GL P) m) x) := by
    intro r hr
    by_cases e : r = rX
    · subst e; simp
    · rw [update_of_ne (fun h => reg_ne hX hr e (Sum.inl_injective h)), update_of_ne e]
  obtain ⟨v', S', run, hS', -, -⟩ := code_run (M := gprog m P) P hP Sum.inl Sum.inl_injective
    (.inr ()) (fun _ => rfl) _ _ false hS (fun l b => by simp)
  refine ⟨v', S', ?_, ?_⟩
  · change RunLe (gprog m P) _ ⟨some (.inl (entry P)), false,
      update (fun _ => []) (.inl (reg m rX) : Stk (GL P) m) (x.map id)⟩ ⟨some (.inr ()), v', S'⟩
    rw [List.map_id]
    exact run.le (hcost x)
  · change S' (.inl (reg m rO)) = [L x]
    rw [hS' rO hO, hsem]

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.StackProg

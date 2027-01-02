/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.ToTM2
public import CSLibExt.Computability.Complexity.NisanWigderson.Bits
public import MathlibExt.Computability.TuringMachine.Cleanup

/-!
# A multi-stack machine writing the truth table of a multi-tape decider

For a deterministic multi-tape machine `tm` deciding a function $f$ on bitstrings and constants
$K$, $K_0$, the multi-stack program `prog tm K K₀` turns an input of length $n$ into the truth
table of $f$ at the length $\ell = K (\lfloor \log_2 n \rfloor + 1) + K_0$:

1. it computes $\lfloor \log_2 \max(n, 1) \rfloor + 1$ in unary by halving a unary counter until
   it is empty (labels `lgInit`, `lg`, `hv`, `back`), then $\ell$ in unary (`mul`), then a binary
   counter of $\ell$ zeros (`zinit`);
2. for each $i < 2^\ell$, with the low bits of $i$ on the counter, it writes these bits as the
   input of `tm` (`cpy1`, `mk`, `cpy2`, `mk2`), runs `tm` step for step with the simulator of
   `Cslib.Turing.MultiTapeTM.ToTM2` until it halts, moves the answer bit onto the answer stack
   (`ex`), empties the simulation stacks (`cln`) and increments the counter (`inc`, `bk`);
3. when the counter overflows it moves the answers onto the output stack (`fin`) and stops at
   `done`.

`run_machine` states the run: within an explicit number of steps the program reaches `done` with
the truth table on the output stack.

## References

- [S. Vadhan, *Pseudorandomness* (§7.4.2, Theorem 7.19)][vadhan2012pseudorandomness]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ETruthTable

open _root_.Turing Function MetaMathlibExt.TM2Program Cslib.Turing.MultiTapeTM.ToTM2
  Cslib.Complexity.NisanWigderson

/-- **Work stacks of the truth-table machine.** Unary counters $a$, $b$, $m$ and $\ell$
(`lc`), the binary counter $c$, a scratch stack $t$, the answers and the output. -/
inductive TE
  | a | b | m | lc | c | t | ans | o
  deriving DecidableEq

instance instFintypeTE : Fintype TE :=
  ⟨{.a, .b, .m, .lc, .c, .t, .ans, .o}, fun x => by cases x <;> decide⟩

/-- **Control labels of the truth-table machine.** -/
inductive TL
  | ex | lgInit | lg | hv | back | mul | zinit | cpy1 | mk | cpy2 | mk2 | cln | inc | bk | fin
  | done
  deriving DecidableEq

instance instFintypeTL : Fintype TL :=
  ⟨{.ex, .lgInit, .lg, .hv, .back, .mul, .zinit, .cpy1, .mk, .cpy2, .mk2, .cln, .inc, .bk, .fin,
    .done}, fun x => by cases x <;> decide⟩

variable {k : ℕ} {State : Type}

/-- **Alphabets of the truth-table machine**: those of the simulation, with bits on the work
stacks. -/
abbrev ΓT (k : ℕ) : SK k TE → Type := SΓ (k := k) fun _ : TE => Bool

/-- **Stacks of the truth-table machine**, as functions. -/
abbrev TStk (k : ℕ) : Type := ∀ s : SK k TE, List (ΓT k s)

/-- **Statements of the truth-table machine.** -/
abbrev TSt (k : ℕ) (State : Type) : Type := TM2.Stmt (ΓT k) (State ⊕ TL) Bool

/-! ### The statements -/

/-- **Statement `lgInit`.** Make the unary counter $a$ positive. -/
noncomputable def stLgInit : TSt k State :=
  caseTop (.ext .a) fun o => match o with
    | none => pushS (.ext .a) true (jump (.inr .lg))
    | some _ => jump (.inr .lg)

/-- **Statement `lg`.** Count one more halving, unless $a$ is empty. -/
noncomputable def stLg : TSt k State :=
  caseTop (.ext .a) fun o => match o with
    | none => jump (.inr .mul)
    | some _ => pushS (.ext .m) true (jump (.inr .hv))

/-- **Statement `hv`.** Halve $a$ onto $b$: pop two units of $a$, push one onto $b$. -/
noncomputable def stHv : TSt k State :=
  caseTop (.ext .a) fun o => match o with
    | none => jump (.inr .back)
    | some _ => popS (.ext .a) (caseTop (.ext .a) fun o' => match o' with
      | none => jump (.inr .back)
      | some _ => popS (.ext .a) (pushS (.ext .b) true (jump (.inr .hv))))

/-- **Statement `back`.** Move $b$ back onto $a$. -/
noncomputable def stBack : TSt k State :=
  drain (.ext .b) (fun _ q => pushS (.ext .a) true q) (.inr .back) (.inr .lg)

/-- **Statement `mul`.** Multiply $m$ by $K$ onto $\ell$ and add $K_0$. -/
noncomputable def stMul (K K₀ : ℕ) : TSt k State :=
  caseTop (.ext .m) fun o => match o with
    | none => pushN (.ext .lc) true K₀ (jump (.inr .zinit))
    | some _ => popS (.ext .m) (pushN (.ext .lc) true K (jump (.inr .mul)))

/-- **Statement `zinit`.** Turn $\ell$ into a binary counter of zeros. -/
noncomputable def stZinit : TSt k State :=
  drain (.ext .lc) (fun _ q => pushS (.ext .c) false q) (.inr .zinit) (.inr .cpy1)

/-- **Statement `cpy1`.** Move the counter onto $t$. -/
noncomputable def stCpy1 : TSt k State :=
  drain (.ext .c) (fun x q => pushS (.ext .t) x q) (.inr .cpy1) (.inr .mk)

/-- **Statement `mk`.** Push the end marker of the simulated input. -/
noncomputable def stMk : TSt k State :=
  pushS .ir none (jump (.inr .cpy2))

/-- **Statement `cpy2`.** Move $t$ back onto the counter and onto the simulated input. -/
noncomputable def stCpy2 : TSt k State :=
  drain (.ext .t) (fun x q => pushS (.ext .c) x (pushS .ir (some (some x)) q)) (.inr .cpy2)
    (.inr .mk2)

/-- **Statement `mk2`.** Push the blank cell before the simulated input and start the
simulation. -/
noncomputable def stMk2 (q₀ : State) : TSt k State :=
  pushS .il (some none) (jump (.inl q₀))

/-- **Statement `ex`.** Move the answer bit onto the answer stack. -/
noncomputable def stEx : TSt k State :=
  caseTop .out fun o => popS .out (pushS (.ext .ans) (o.getD false) (jump (.inr .cln)))

/-- **Statement `cln`.** Empty the simulation stacks. -/
noncomputable def stCln : TSt k State :=
  cleanS (simKs k TE) (.inr .cln) (.inr .inc)

/-- **Statement `inc`.** Binary increment of the counter, least significant bit first. -/
noncomputable def stInc : TSt k State :=
  caseTop (.ext .c) fun o => match o with
    | none => jump (.inr .fin)
    | some true => popS (.ext .c) (pushS (.ext .t) false (jump (.inr .inc)))
    | some false => popS (.ext .c) (pushS (.ext .c) true (jump (.inr .bk)))

/-- **Statement `bk`.** Move the zeros of the increment back onto the counter. -/
noncomputable def stBk : TSt k State :=
  drain (.ext .t) (fun x q => pushS (.ext .c) x q) (.inr .bk) (.inr .cpy1)

/-- **Statement `fin`.** Move the answers onto the output stack. -/
noncomputable def stFin : TSt k State :=
  drain (.ext .ans) (fun x q => pushS (.ext .o) x q) (.inr .fin) (.inr .done)

/-- **The truth-table machine.** For a multi-tape machine `tm` and constants $K$, $K_0$: at a
state $q$ of `tm` the simulation of one step of `tm`, and at the control labels the statements
above. -/
noncomputable def prog (tm : MultiTapeTM k Bool State) (K K₀ : ℕ) :
    State ⊕ TL → TSt k State
  | .inl q => simStmt (ΓE := fun _ : TE => Bool) Sum.inl (Sum.inr TL.ex) tm q
  | .inr .ex => stEx
  | .inr .lgInit => stLgInit
  | .inr .lg => stLg
  | .inr .hv => stHv
  | .inr .back => stBack
  | .inr .mul => stMul K K₀
  | .inr .zinit => stZinit
  | .inr .cpy1 => stCpy1
  | .inr .mk => stMk
  | .inr .cpy2 => stCpy2
  | .inr .mk2 => stMk2 tm.q₀
  | .inr .cln => stCln
  | .inr .inc => stInc
  | .inr .bk => stBk
  | .inr .fin => stFin
  | .inr .done => .halt

/-! ### Runs of the phases -/

section Runs

variable (tm : MultiTapeTM k Bool State) (K K₀ : ℕ)

local notation "𝔐" => prog tm K K₀

private theorem run_lgInit (n : ℕ) (S : TStk k) (hS : S (.ext .a) = List.replicate n true)
    (v : Bool) :
    ∃ S' : TStk k, Run 𝔐 1 ⟨some (.inr .lgInit), v, S⟩ ⟨some (.inr .lg), false, S'⟩ ∧
      S' (.ext .a) = List.replicate (max n 1) true ∧ ∀ s, s ≠ .ext .a → S' s = S s := by
  cases n with
  | zero =>
    refine ⟨update S (.ext .a) (true :: S (.ext .a)), Ind.run ?_ v, ?_,
      fun s hs => update_of_ne hs _ _⟩
    · exact Ind.caseTop_of (o := none) (by rw [hS]; rfl) (Ind.push (ind_jump _ _))
    · rw [update_self, hS]; rfl
  | succ n =>
    refine ⟨S, Ind.run ?_ v, by rw [hS, Nat.max_eq_left (by omega)], fun _ _ => rfl⟩
    exact Ind.caseTop_of (o := some true) (by rw [hS]; rfl) (ind_jump _ _)

private theorem run_hv : ∀ (n mb : ℕ) (S : TStk k), S (.ext .a) = List.replicate n true →
    S (.ext .b) = List.replicate mb true →
    ∃ S' : TStk k, Run 𝔐 (n / 2 + 1) ⟨some (.inr .hv), false, S⟩ ⟨some (.inr .back), false, S'⟩ ∧
      S' (.ext .a) = [] ∧ S' (.ext .b) = List.replicate (mb + n / 2) true ∧
      ∀ s, s ≠ .ext .a → s ≠ .ext .b → S' s = S s
  | 0, mb, S, ha, hb => by
    refine ⟨S, (Ind.run ?_ false).of_eq (by omega), by simpa using ha, by simpa using hb,
      fun _ _ _ => rfl⟩
    exact Ind.caseTop_of (o := none) (by rw [ha]; rfl) (ind_jump _ _)
  | 1, mb, S, ha, hb => by
    refine ⟨update S (.ext .a) (S (.ext .a)).tail, (Ind.run ?_ false).of_eq (by omega), ?_, ?_,
      fun s hs _ => update_of_ne hs _ _⟩
    · refine Ind.caseTop_of (o := some true) (by rw [ha]; rfl) (Ind.pop ?_)
      exact Ind.caseTop_of (o := none) (by rw [update_self, ha]; rfl) (ind_jump _ _)
    · rw [update_self, ha]; rfl
    · rw [update_of_ne (by simp), hb]; simp
  | n + 2, mb, S, ha, hb => by
    let A : TStk k := update S (.ext .a) (S (.ext .a)).tail
    let B : TStk k := update A (.ext .a) (A (.ext .a)).tail
    let S₁ : TStk k := update B (.ext .b) (true :: B (.ext .b))
    have h₁ : Ind (𝔐 (.inr .hv)) S ⟨some (.inr .hv), false, S₁⟩ := by
      refine Ind.caseTop_of (o := some true) ?_ (Ind.pop ?_)
      · rw [ha]; rfl
      refine Ind.caseTop_of (o := some true) ?_ (Ind.pop (Ind.push (ind_jump _ _)))
      rw [update_self, ha]; rfl
    have h₁a : S₁ (.ext .a) = List.replicate n true := by
      simp only [S₁, B, A]
      rw [update_of_ne (by simp), update_self, update_self, ha]; rfl
    have h₁b : S₁ (.ext .b) = List.replicate (mb + 1) true := by
      simp only [S₁, B, A]
      rw [update_self, update_of_ne (by simp), update_of_ne (by simp), hb]; rfl
    have h₁f : ∀ s, s ≠ .ext .a → s ≠ .ext .b → S₁ s = S s := by
      intro s h1 h2
      simp only [S₁, B, A]
      rw [update_of_ne h2, update_of_ne h1, update_of_ne h1]
    obtain ⟨S', r, h'a, h'b, h'f⟩ := run_hv n (mb + 1) S₁ h₁a h₁b
    refine ⟨S', ((Ind.run h₁ false).trans r).of_eq (by omega), h'a, ?_, fun s h1 h2 => ?_⟩
    · rw [h'b]; congr 1; omega
    · rw [h'f s h1 h2, h₁f s h1 h2]

private theorem run_back (S : TStk k) (j : ℕ) (hb : S (.ext .b) = List.replicate j true) :
    ∃ S' : TStk k, Run 𝔐 (j + 1) ⟨some (.inr .back), false, S⟩ ⟨some (.inr .lg), false, S'⟩ ∧
      S' (.ext .b) = [] ∧ S' (.ext .a) = List.replicate j true ++ S (.ext .a) ∧
      ∀ s, s ≠ .ext .b → s ≠ .ext .a → S' s = S s := by
  obtain ⟨S', r, h1, h2, h3⟩ := drain1_run (M := 𝔐) (a := .ext .b) (b := .ext .a)
    (self := .inr .back) (next := .inr .lg) (by simp)
    (fun _ => true) rfl S false
  refine ⟨S', r.of_eq (by rw [hb, List.length_replicate]), h1, ?_, h3⟩
  rw [h2, hb]
  simp

private theorem run_lg : ∀ (x : ℕ), 1 ≤ x → ∀ (j : ℕ) (S : TStk k),
    S (.ext .a) = List.replicate x true → S (.ext .b) = [] → S (.ext .m) = List.replicate j true →
    ∃ S' : TStk k, RunLe 𝔐 (x * (x + 3) + 1) ⟨some (.inr .lg), false, S⟩
        ⟨some (.inr .mul), false, S'⟩ ∧
      S' (.ext .m) = List.replicate (j + Nat.log 2 x + 1) true ∧
      ∀ s, s ≠ .ext .a → s ≠ .ext .b → s ≠ .ext .m → S' s = S s := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro hx j S ha hb hm
  -- one round: count, halve, move back
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  have r₁ : Run 𝔐 1 ⟨some (.inr .lg), false, S⟩ ⟨some (.inr .hv), false,
      update S (.ext .m) (true :: S (.ext .m))⟩ := by
    refine Ind.run ?_ false
    exact Ind.caseTop_of (o := some true) (by rw [ha]; rfl)
      (Ind.push (ind_jump _ _))
  obtain ⟨S₂, r₂, h₂a, h₂b, h₂f⟩ := run_hv tm K K₀ (x' + 1) 0
    (update S (.ext .m) (true :: S (.ext .m))) (by rw [update_of_ne (by simp), ha])
    (by rw [update_of_ne (by simp), hb]; rfl)
  obtain ⟨S₃, r₃, h₃b, h₃a, h₃f⟩ := run_back tm K K₀ S₂ ((x' + 1) / 2) (by rw [h₂b]; simp)
  have h₃m : S₃ (.ext .m) = List.replicate (j + 1) true := by
    rw [h₃f _ (by simp) (by simp), h₂f _ (by simp) (by simp), update_self, hm]; rfl
  have h₃a' : S₃ (.ext .a) = List.replicate ((x' + 1) / 2) true := by rw [h₃a, h₂a]; simp
  have hfr : ∀ s, s ≠ .ext .a → s ≠ .ext .b → s ≠ .ext .m → S₃ s = S s := fun s h1 h2 h3 => by
    rw [h₃f s h2 h1, h₂f s h1 h2, update_of_ne h3]
  have r := (r₁.trans r₂).trans r₃
  by_cases hx2 : (x' + 1) / 2 = 0
  · -- the counter is now empty: one more test and the loop exits
    have r₄ : Run 𝔐 1 ⟨some (.inr .lg), false, S₃⟩ ⟨some (.inr .mul), false, S₃⟩ := by
      refine Ind.run ?_ false
      exact Ind.caseTop_of (o := none) (by rw [h₃a', hx2]; rfl) (ind_jump _ _)
    have hx' : x' = 0 := by omega
    subst hx'
    refine ⟨S₃, (r.trans r₄).le (by simp), ?_, hfr⟩
    rw [h₃m]
    simp
  · obtain ⟨S', r', h'm, h'f⟩ := ih ((x' + 1) / 2) (by omega) (by omega) (j + 1) S₃ h₃a'
      (by rw [h₃b]) h₃m
    refine ⟨S', (r.le le_rfl).trans r' |>.mono ?_, ?_, fun s h1 h2 h3 => ?_⟩
    · have h2 : 2 * ((x' + 1) / 2) ≤ x' + 1 := Nat.mul_div_le _ _
      have hy : 1 ≤ (x' + 1) / 2 := by omega
      nlinarith
    · rw [h'm, Nat.log_of_one_lt_of_le (by norm_num) (by omega : 2 ≤ x' + 1)]
      congr 1
      omega
    · rw [h'f s h1 h2 h3, hfr s h1 h2 h3]

private theorem run_mul : ∀ (j : ℕ) (S : TStk k), S (.ext .m) = List.replicate j true →
    ∃ S' : TStk k, Run 𝔐 (j + 1) ⟨some (.inr .mul), false, S⟩ ⟨some (.inr .zinit), false, S'⟩ ∧
      S' (.ext .lc) = List.replicate (K * j + K₀) true ++ S (.ext .lc) ∧
      ∀ s, s ≠ .ext .m → s ≠ .ext .lc → S' s = S s
  | 0, S, hm => by
    refine ⟨update S (.ext .lc) (List.replicate K₀ true ++ S (.ext .lc)), Ind.run ?_ false, ?_,
      fun s _ h2 => update_of_ne h2 _ _⟩
    · exact Ind.caseTop_of (o := none) (by rw [hm]; rfl) (Ind.pushN _ _ (ind_jump _ _))
    · rw [update_self]; simp
  | j + 1, S, hm => by
    set S₁ : TStk k := update (update S (.ext .m) (S (.ext .m)).tail) (.ext .lc)
      (List.replicate K true ++ update S (.ext .m) (S (.ext .m)).tail (.ext .lc)) with hS₁
    have r₁ : Run 𝔐 1 ⟨some (.inr .mul), false, S⟩ ⟨some (.inr .mul), false, S₁⟩ := by
      refine Ind.run ?_ false
      exact Ind.caseTop_of (o := some true) (by rw [hm]; rfl)
        (Ind.pop (Ind.pushN _ _ (ind_jump _ _)))
    have h₁m : S₁ (.ext .m) = List.replicate j true := by
      rw [hS₁, update_of_ne (by simp), update_self, hm]; rfl
    obtain ⟨S', r, h'lc, h'f⟩ := run_mul j S₁ h₁m
    refine ⟨S', (r₁.trans r).of_eq (by omega), ?_, fun s h1 h2 => ?_⟩
    · rw [h'lc, hS₁, update_self, update_of_ne (by simp), ← List.append_assoc,
        List.replicate_append_replicate]
      congr 2
      ring
    · rw [h'f s h1 h2, hS₁, update_of_ne h2, update_of_ne h1]

private theorem run_zinit (S : TStk k) (L : ℕ) (hlc : S (.ext .lc) = List.replicate L true) :
    ∃ S' : TStk k, Run 𝔐 (L + 1) ⟨some (.inr .zinit), false, S⟩ ⟨some (.inr .cpy1), false, S'⟩ ∧
      S' (.ext .c) = List.replicate L false ++ S (.ext .c) ∧
      ∀ s, s ≠ .ext .lc → s ≠ .ext .c → S' s = S s := by
  obtain ⟨S', r, -, h2, h3⟩ := drain1_run (M := 𝔐) (a := .ext .lc) (b := .ext .c)
    (self := .inr .zinit) (next := .inr .cpy1) (by simp)
    (fun _ => false) rfl S false
  refine ⟨S', r.of_eq (by rw [hlc, List.length_replicate]), ?_, h3⟩
  rw [h2, hlc]
  simp

private theorem run_cpy1 (S : TStk k) :
    ∃ S' : TStk k, Run 𝔐 ((S (.ext .c)).length + 1) ⟨some (.inr .cpy1), false, S⟩
        ⟨some (.inr .mk), false, S'⟩ ∧
      S' (.ext .c) = [] ∧ S' (.ext .t) = (S (.ext .c)).reverse ++ S (.ext .t) ∧
      ∀ s, s ≠ .ext .c → s ≠ .ext .t → S' s = S s := by
  obtain ⟨S', r, h1, h2, h3⟩ := drain1_run (M := 𝔐) (a := .ext .c) (b := .ext .t)
    (self := .inr .cpy1) (next := .inr .mk) (by simp)
    (fun x => x) rfl S false
  exact ⟨S', r, h1, by rw [h2, List.map_id'], h3⟩

private theorem run_cpy2 (S : TStk k) :
    ∃ S' : TStk k, Run 𝔐 ((S (.ext .t)).length + 1) ⟨some (.inr .cpy2), false, S⟩
        ⟨some (.inr .mk2), false, S'⟩ ∧
      S' (.ext .t) = [] ∧ S' (.ext .c) = (S (.ext .t)).reverse ++ S (.ext .c) ∧
      S' .ir = ((S (.ext .t)).map fun x => some (some x)).reverse ++ S .ir ∧
      ∀ s, s ≠ .ext .t → s ≠ .ext .c → s ≠ .ir → S' s = S s := by
  obtain ⟨S', r, h1, h2, h3, h4⟩ := drain2_run (M := 𝔐) (a := .ext .t) (b := .ext .c) (b' := .ir)
    (self := .inr .cpy2) (next := .inr .mk2)
    (by simp) (by simp) (by simp) (fun x => x) (fun x => some (some x)) rfl S false
  exact ⟨S', r, h1, by rw [h2, List.map_id'], h3, h4⟩

private theorem run_bk (S : TStk k) :
    ∃ S' : TStk k, Run 𝔐 ((S (.ext .t)).length + 1) ⟨some (.inr .bk), false, S⟩
        ⟨some (.inr .cpy1), false, S'⟩ ∧
      S' (.ext .t) = [] ∧ S' (.ext .c) = (S (.ext .t)).reverse ++ S (.ext .c) ∧
      ∀ s, s ≠ .ext .t → s ≠ .ext .c → S' s = S s := by
  obtain ⟨S', r, h1, h2, h3⟩ := drain1_run (M := 𝔐) (a := .ext .t) (b := .ext .c)
    (self := .inr .bk) (next := .inr .cpy1) (by simp)
    (fun x => x) rfl S false
  exact ⟨S', r, h1, by rw [h2, List.map_id'], h3⟩

private theorem run_fin (S : TStk k) :
    ∃ S' : TStk k, Run 𝔐 ((S (.ext .ans)).length + 1) ⟨some (.inr .fin), false, S⟩
        ⟨some (.inr .done), false, S'⟩ ∧
      S' (.ext .o) = (S (.ext .ans)).reverse ++ S (.ext .o) := by
  obtain ⟨S', r, -, h2, -⟩ := drain1_run (M := 𝔐) (a := .ext .ans) (b := .ext .o)
    (self := .inr .fin) (next := .inr .done) (by simp)
    (fun x => x) rfl S false
  exact ⟨S', r, by rw [h2, List.map_id']⟩

private theorem run_inc_carry : ∀ (j tt : ℕ) (rest : List Bool) (S : TStk k),
    S (.ext .c) = List.replicate j true ++ false :: rest →
    S (.ext .t) = List.replicate tt false →
    ∃ S' : TStk k, Run 𝔐 (j + 1) ⟨some (.inr .inc), false, S⟩ ⟨some (.inr .bk), false, S'⟩ ∧
      S' (.ext .c) = true :: rest ∧ S' (.ext .t) = List.replicate (tt + j) false ∧
      ∀ s, s ≠ .ext .c → s ≠ .ext .t → S' s = S s
  | 0, tt, rest, S, hc, ht => by
    refine ⟨update (update S (.ext .c) (S (.ext .c)).tail) (.ext .c)
      (true :: update S (.ext .c) (S (.ext .c)).tail (.ext .c)), Ind.run ?_ false, ?_, ?_,
      fun s h1 _ => by rw [update_of_ne h1, update_of_ne h1]⟩
    · exact Ind.caseTop_of (o := some false) (by rw [hc]; rfl) (Ind.pop (Ind.push (ind_jump _ _)))
    · rw [update_self, update_self, hc]; rfl
    · rw [update_of_ne (by simp), update_of_ne (by simp), ht]; rfl
  | j + 1, tt, rest, S, hc, ht => by
    set S₁ : TStk k := update (update S (.ext .c) (S (.ext .c)).tail) (.ext .t)
      (false :: update S (.ext .c) (S (.ext .c)).tail (.ext .t)) with hS₁
    have r₁ : Run 𝔐 1 ⟨some (.inr .inc), false, S⟩ ⟨some (.inr .inc), false, S₁⟩ := by
      refine Ind.run ?_ false
      exact Ind.caseTop_of (o := some true) (by rw [hc]; rfl)
        (Ind.pop (Ind.push (ind_jump _ _)))
    obtain ⟨S', r, h'c, h't, h'f⟩ := run_inc_carry j (tt + 1) rest S₁
      (by rw [hS₁, update_of_ne (by simp), update_self, hc]; rfl)
      (by rw [hS₁, update_self, update_of_ne (by simp), ht]; rfl)
    refine ⟨S', (r₁.trans r).of_eq (by omega), h'c, by rw [h't]; congr 1; omega,
      fun s h1 h2 => ?_⟩
    rw [h'f s h1 h2, hS₁, update_of_ne h2, update_of_ne h1]

private theorem run_inc_overflow : ∀ (j tt : ℕ) (S : TStk k),
    S (.ext .c) = List.replicate j true → S (.ext .t) = List.replicate tt false →
    ∃ S' : TStk k, Run 𝔐 (j + 1) ⟨some (.inr .inc), false, S⟩ ⟨some (.inr .fin), false, S'⟩ ∧
      ∀ s, s ≠ .ext .c → s ≠ .ext .t → S' s = S s
  | 0, tt, S, hc, _ => by
    refine ⟨S, Ind.run ?_ false, fun _ _ _ => rfl⟩
    exact Ind.caseTop_of (o := none) (by rw [hc]; rfl) (ind_jump _ _)
  | j + 1, tt, S, hc, ht => by
    set S₁ : TStk k := update (update S (.ext .c) (S (.ext .c)).tail) (.ext .t)
      (false :: update S (.ext .c) (S (.ext .c)).tail (.ext .t)) with hS₁
    have r₁ : Run 𝔐 1 ⟨some (.inr .inc), false, S⟩ ⟨some (.inr .inc), false, S₁⟩ := by
      refine Ind.run ?_ false
      exact Ind.caseTop_of (o := some true) (by rw [hc]; rfl)
        (Ind.pop (Ind.push (ind_jump _ _)))
    obtain ⟨S', r, h'f⟩ := run_inc_overflow j (tt + 1) S₁
      (by rw [hS₁, update_of_ne (by simp), update_self, hc]; rfl)
      (by rw [hS₁, update_self, update_of_ne (by simp), ht]; rfl)
    refine ⟨S', (r₁.trans r).of_eq (by omega), fun s h1 h2 => ?_⟩
    rw [h'f s h1 h2, hS₁, update_of_ne h2, update_of_ne h1]

private theorem run_ex (S : TStk k) (b : Bool) (hout : S .out = [b]) :
    ∃ S' : TStk k, Run 𝔐 1 ⟨some (.inr .ex), false, S⟩ ⟨some (.inr .cln), false, S'⟩ ∧
      S' .out = [] ∧ S' (.ext .ans) = b :: S (.ext .ans) ∧
      ∀ s, s ≠ .out → s ≠ .ext .ans → S' s = S s := by
  refine ⟨update (update S .out (S .out).tail) (.ext .ans)
    (b :: update S .out (S .out).tail (.ext .ans)), Ind.run ?_ false, ?_, ?_,
    fun s h1 h2 => by rw [update_of_ne h2, update_of_ne h1]⟩
  · exact Ind.caseTop_of (o := some b) (by rw [hout]; rfl) (Ind.pop (Ind.push (ind_jump _ _)))
  · rw [update_of_ne (by simp), update_self, hout]; rfl
  · rw [update_self, update_of_ne (by simp)]

end Runs

/-! ### One entry of the table -/

section Table

variable (tm : MultiTapeTM k Bool State) (K K₀ : ℕ) (f : List Bool → Bool)
  (Tm : ℕ → ℕ)

local notation "𝔐" => prog tm K K₀

/-- **The answers so far.** The values of $f$ on the low bits of $0, \dots, i - 1$, last first. -/
def ansList (ℓ i : ℕ) : List Bool :=
  (List.ofFn fun j : Fin i => f (natBits ℓ j)).reverse

/-- **Loop invariant.** At the start of the entry for $i$: the counter holds the low bits of $i$,
the scratch stack and the simulation stacks are empty, the answer stack holds the answers for
the numbers below $i$, and the output stack is empty. -/
structure Inv (ℓ i : ℕ) (S : TStk k) : Prop where
  c : S (.ext .c) = natBits ℓ i
  t : S (.ext .t) = []
  sim : ∀ s : SK k TE, s.isSim = true → S s = []
  ans : S (.ext .ans) = ansList f ℓ i
  o : S (.ext .o) = []

private theorem ansList_succ (ℓ i : ℕ) :
    ansList f ℓ (i + 1) = f (natBits ℓ i) :: ansList f ℓ i := by
  unfold ansList
  rw [List.ofFn_succ_last, List.reverse_append]
  rfl

private theorem isSim_ext (e : TE) : (SK.ext e : SK k TE).isSim = false := rfl

/-- **One entry of the table.** If the machine decides $f$ within $T_m(|w|)$ steps on every input
$w$, then from the loop invariant for $i < 2^\ell$ the program computes the entry for $i$ within
$5\ell + 3 T_m(\ell) + 9$ steps: it reaches the loop start with the invariant for $i + 1$ when
$i + 1 < 2^\ell$, and the final phase with all the answers and an empty output stack when
$i + 1 = 2^\ell$. -/
theorem run_entry (hdec : ∀ w : List Bool, (tm.runFrom (tm.initCfg w) (Tm w.length)).Halted ∧
      (tm.runFrom (tm.initCfg w) (Tm w.length)).output = [f w])
    (ℓ i : ℕ) (hi : i < 2 ^ ℓ) (S : TStk k) (hS : Inv f ℓ i S) :
    ∃ (l : TL) (S' : TStk k), RunLe 𝔐 (5 * ℓ + 3 * Tm ℓ + 9) ⟨some (.inr .cpy1), false, S⟩
        ⟨some (.inr l), false, S'⟩ ∧
      ((i + 1 < 2 ^ ℓ ∧ l = .cpy1 ∧ Inv f ℓ (i + 1) S') ∨
        (i + 1 = 2 ^ ℓ ∧ l = .fin ∧ S' (.ext .ans) = ansList f ℓ (i + 1) ∧
          S' (.ext .o) = [])) := by
  set w := natBits ℓ i with hw
  have hwl : w.length = ℓ := length_natBits ℓ i
  -- copy the counter to the simulated input
  obtain ⟨S₁, r₁, h₁c, h₁t, h₁f⟩ := run_cpy1 tm K K₀ S
  have r₂ : Run 𝔐 1 ⟨some (.inr .mk), false, S₁⟩
      ⟨some (.inr .cpy2), false, update S₁ .ir (none :: S₁ .ir)⟩ :=
    Ind.run (Ind.push (ind_jump _ _)) false
  set S₂ : TStk k := update S₁ .ir (none :: S₁ .ir) with hS₂
  obtain ⟨S₃, r₃, h₃t, h₃c, h₃ir, h₃f⟩ := run_cpy2 tm K K₀ S₂
  have r₄ : Run 𝔐 1 ⟨some (.inr .mk2), false, S₃⟩
      ⟨some (.inl tm.q₀), false, update S₃ .il (some none :: S₃ .il)⟩ :=
    Ind.run (Ind.push (ind_jump _ _)) false
  set S₄ : TStk k := update S₃ .il (some none :: S₃ .il) with hS₄
  -- the stacks before the simulation
  have h₂t : S₂ (.ext .t) = w.reverse := by
    rw [hS₂, update_of_ne (by simp), h₁t, hS.c, hS.t, List.append_nil]
  have h₄c : S₄ (.ext .c) = w := by
    rw [hS₄, update_of_ne (by simp), h₃c, h₂t, List.reverse_reverse, hS₂, update_of_ne (by simp),
      h₁c, List.append_nil]
  have h₄t : S₄ (.ext .t) = [] := by rw [hS₄, update_of_ne (by simp), h₃t]
  have h₄il : S₄ .il = [some none] := by
    rw [hS₄, update_self, h₃f _ (by simp) (by simp) (by simp), hS₂, update_of_ne (by simp),
      h₁f _ (by simp) (by simp), hS.sim _ rfl]
  have h₄ir : S₄ .ir = (w.map fun b => some (some b)) ++ [none] := by
    rw [hS₄, update_of_ne (by simp), h₃ir, h₂t, List.map_reverse, List.reverse_reverse, hS₂,
      update_self, h₁f _ (by simp) (by simp), hS.sim _ rfl]
  have h₄other : ∀ s, s ≠ .ext .c → s ≠ .ext .t → s ≠ .ir → s ≠ .il → S₄ s = S s :=
    fun s h1 h2 h3 h4 => by
      rw [hS₄, update_of_ne h4, h₃f s h2 h1 h3, hS₂, update_of_ne h3, h₁f s h1 h2]
  have h₄w : ∀ j, S₄ (.wl j) = [] ∧ S₄ (.wr j) = [] := fun j =>
    ⟨by rw [h₄other _ (by simp) (by simp) (by simp) (by simp), hS.sim _ rfl],
      by rw [h₄other _ (by simp) (by simp) (by simp) (by simp), hS.sim _ rfl]⟩
  have h₄out : S₄ .out = [] := by
    rw [h₄other _ (by simp) (by simp) (by simp) (by simp), hS.sim _ rfl]
  have h₄len : ∀ s, s.isSim = true → (S₄ s).length ≤ ℓ + 1 := by
    intro s hs
    cases s with
    | il => rw [h₄il]; simp
    | ir => rw [h₄ir]; simp [hwl]
    | wl j => rw [(h₄w j).1]; simp
    | wr j => rw [(h₄w j).2]; simp
    | out => rw [h₄out]; simp
    | ext e => simp [isSim_ext] at hs
  -- the simulation
  obtain ⟨m₅, hm₅, S₅, h₅out, h₅e, h₅l, r₅⟩ := sim_decide (M := 𝔐) (ι := Sum.inl)
    (exit := Sum.inr TL.ex) tm (fun _ => rfl) (hdec w).1 (hdec w).2 S₄ h₄il h₄ir h₄w h₄out
  rw [hwl] at hm₅ h₅l
  -- the answer and the cleanup
  obtain ⟨S₆, r₆, h₆out, h₆ans, h₆f⟩ := run_ex tm K K₀ S₅ (f w) h₅out
  have hcl := clean_run (M := 𝔐) (ks := simKs k TE) (self := .inr .cln) (next := .inr .inc) rfl
    (simKs_nodup k TE) (ℓ + 1 + 2 * Tm ℓ) false S₆ (fun s hs => by
      have hs' := mem_simKs.1 hs
      rcases eq_or_ne s .out with rfl | hso
      · rw [h₆out]; simp
      · have hsa : s ≠ .ext .ans := by rintro rfl; simp [isSim_ext] at hs'
        rw [h₆f s hso hsa]
        exact (h₅l s).trans (by have := h₄len s hs'; omega))
  set S₇ : TStk k := fun s => if s ∈ simKs k TE then [] else S₆ s with hS₇
  have h₇e : ∀ e, S₇ (.ext e) = S₆ (.ext e) := fun e => by
    simp [hS₇, mem_simKs, isSim_ext]
  have h₇sim : ∀ s : SK k TE, s.isSim = true → S₇ s = [] := fun s hs => by
    simp [hS₇, mem_simKs.2 hs]
  have h₆e : ∀ e, e ≠ .ans → S₆ (.ext e) = S₄ (.ext e) := fun e he => by
    rw [h₆f _ (by simp) (by simpa using he), h₅e]
  have h₇c : S₇ (.ext .c) = w := by rw [h₇e, h₆e _ (by simp), h₄c]
  have h₇t : S₇ (.ext .t) = [] := by rw [h₇e, h₆e _ (by simp), h₄t]
  have h₇ans : S₇ (.ext .ans) = ansList f ℓ (i + 1) := by
    rw [h₇e, h₆ans, h₅e, h₄other _ (by simp) (by simp) (by simp) (by simp), hS.ans,
      ansList_succ]
  have h₇o : S₇ (.ext .o) = [] := by
    rw [h₇e, h₆e _ (by simp), h₄other _ (by simp) (by simp) (by simp) (by simp), hS.o]
  have rA : RunLe 𝔐 ((ℓ + 1) + 1 + (ℓ + 1) + 1 + Tm ℓ + 1 + (ℓ + 1 + 2 * Tm ℓ + 1))
      ⟨some (.inr .cpy1), false, S⟩ ⟨some (.inr .inc), false, S₇⟩ := by
    have e1 : (S (.ext .c)).length = ℓ := by rw [hS.c, hwl]
    have e3 : (S₂ (.ext .t)).length = ℓ := by rw [h₂t, List.length_reverse, hwl]
    rw [e1] at r₁
    rw [e3] at r₃
    exact (((((r₁.trans r₂).trans r₃).trans r₄).le le_rfl).trans (r₅.le hm₅)).trans
      ((r₆.le le_rfl).trans hcl) |>.mono (by omega)
  -- the increment
  by_cases hlast : i + 1 < 2 ^ ℓ
  · obtain ⟨j, rest, hw1, hw2⟩ := natBits_succ_eq hlast
    have hjl : j + 1 ≤ ℓ := by
      have := congrArg List.length hw1
      simp [length_natBits] at this
      omega
    obtain ⟨S₈, r₈, h₈c, h₈t, h₈f⟩ := run_inc_carry tm K K₀ j 0 rest S₇ (by rw [h₇c, hw, hw1])
      (by rw [h₇t]; rfl)
    obtain ⟨S₉, r₉, h₉t, h₉c, h₉f⟩ := run_bk tm K K₀ S₈
    refine ⟨.cpy1, S₉, (rA.trans ((r₈.le le_rfl).trans (r₉.le le_rfl))).mono ?_,
      Or.inl ⟨hlast, rfl, ?_⟩⟩
    · rw [h₈t, List.length_replicate]; omega
    · have hfr : ∀ s, s ≠ .ext .c → s ≠ .ext .t → S₉ s = S₇ s := fun s h1 h2 => by
        rw [h₉f s h2 h1, h₈f s h1 h2]
      refine ⟨?_, h₉t, fun s hs => ?_, ?_, ?_⟩
      · rw [h₉c, h₈t, h₈c, hw2]; simp
      · rw [hfr s (by rintro rfl; simp [isSim_ext] at hs) (by rintro rfl; simp [isSim_ext] at hs),
          h₇sim s hs]
      · rw [hfr _ (by simp) (by simp), h₇ans]
      · rw [hfr _ (by simp) (by simp), h₇o]
  · have hi1 : i + 1 = 2 ^ ℓ := by omega
    have hw3 : w = List.replicate ℓ true := by
      rw [hw, show i = 2 ^ ℓ - 1 by omega, natBits_two_pow_sub_one]
    obtain ⟨S₈, r₈, h₈f⟩ := run_inc_overflow tm K K₀ ℓ 0 S₇ (by rw [h₇c, hw3])
      (by rw [h₇t]; rfl)
    refine ⟨.fin, S₈, (rA.trans (r₈.le le_rfl)).mono (by omega), Or.inr ⟨hi1, rfl, ?_, ?_⟩⟩
    · rw [h₈f _ (by simp) (by simp), h₇ans]
    · rw [h₈f _ (by simp) (by simp), h₇o]

/-- **The table loop.** From the loop invariant for $i$ with $i + r = 2^\ell$ and $r \ge 1$, the
program reaches the final phase within $r (5\ell + 3 T_m(\ell) + 9)$ steps, with all the answers
on the answer stack and an empty output stack. -/
theorem run_loop (hdec : ∀ w : List Bool, (tm.runFrom (tm.initCfg w) (Tm w.length)).Halted ∧
      (tm.runFrom (tm.initCfg w) (Tm w.length)).output = [f w]) (ℓ : ℕ) :
    ∀ (r i : ℕ) (S : TStk k), i + r = 2 ^ ℓ → 0 < r → Inv f ℓ i S →
      ∃ S' : TStk k, RunLe 𝔐 (r * (5 * ℓ + 3 * Tm ℓ + 9)) ⟨some (.inr .cpy1), false, S⟩
          ⟨some (.inr .fin), false, S'⟩ ∧
        S' (.ext .ans) = ansList f ℓ (2 ^ ℓ) ∧ S' (.ext .o) = []
  | 0, _, _, _, hr, _ => absurd hr (lt_irrefl 0)
  | r + 1, i, S, hir, _, hS => by
    obtain ⟨l, S₁, r₁, h⟩ := run_entry tm K K₀ f Tm hdec ℓ i (by omega) S hS
    rcases h with ⟨hlast, rfl, hinv⟩ | ⟨hi1, rfl, hans, ho⟩
    · obtain ⟨S', r', h'⟩ := run_loop hdec ℓ r (i + 1) S₁ (by omega) (by omega) hinv
      exact ⟨S', (r₁.trans r').mono (by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]), h'⟩
    · refine ⟨S₁, r₁.mono (by nlinarith), by rw [hans, hi1], ho⟩

end Table

/-! ### The whole run -/

/-- **The table length.** $\ell(n) = K (\lfloor \log_2 n \rfloor + 1) + K_0$. -/
def tableLen (K K₀ n : ℕ) : ℕ := K * (Nat.log 2 n + 1) + K₀

/-- **Step bound of the truth-table machine.** For an input length $n$, with $\ell = \ell(n)$
and a step bound $T_m$ of the simulated machine: $1 + (x (x + 3) + 1) + (\lfloor \log_2 n \rfloor
+ 2) + (\ell + 1) + 2^\ell (5 \ell + 3 T_m(\ell) + 9) + (2^\ell + 1)$, where $x = \max(n, 1)$. -/
def machineTime (K K₀ : ℕ) (Tm : ℕ → ℕ) (n : ℕ) : ℕ :=
  1 + (max n 1 * (max n 1 + 3) + 1) + (Nat.log 2 n + 2) + (tableLen K K₀ n + 1) +
    2 ^ tableLen K K₀ n * (5 * tableLen K K₀ n + 3 * Tm (tableLen K K₀ n) + 9) +
    (2 ^ tableLen K K₀ n + 1)

private theorem log_max_one (n : ℕ) : Nat.log 2 (max n 1) = Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.max_eq_left hn]

/-- **The run of the truth-table machine.** Let `tm` decide $f$ within $T_m(|w|)$ steps on every
input $w$. Started at `lgInit` with the state false, the bits of an input $x$ of length $n$ as
units on the counter $a$ and every other stack empty, the program reaches `done` within the step
bound `machineTime K K₀ Tm n` with the truth table of $f$ at the length $\ell(n)$ on the output
stack. -/
theorem run_machine (tm : MultiTapeTM k Bool State) (K K₀ : ℕ)
    (f : List Bool → Bool) (Tm : ℕ → ℕ)
    (hdec : ∀ w : List Bool, (tm.runFrom (tm.initCfg w) (Tm w.length)).Halted ∧
      (tm.runFrom (tm.initCfg w) (Tm w.length)).output = [f w]) (x : List Bool) :
    ∃ (v : Bool) (S' : TStk k), RunLe (prog tm K K₀) (machineTime K K₀ Tm x.length)
      ⟨some (.inr .lgInit), false, update (fun _ => []) (.ext .a) (x.map fun _ => true)⟩
      ⟨some (.inr .done), v, S'⟩ ∧
      S' (.ext .o) = truthTable f (tableLen K K₀ x.length) := by
  set n := x.length with hn
  set ℓ := tableLen K K₀ n with hℓ
  set S₀ : TStk k := update (fun _ => []) (.ext .a) (x.map fun _ => true) with hS₀
  have h₀ : ∀ s, s ≠ .ext .a → S₀ s = [] := fun s hs => by rw [hS₀, update_of_ne hs]
  obtain ⟨S₁, r₁, h₁a, h₁f⟩ := run_lgInit tm K K₀ n S₀ (by simp [hS₀, hn]) false
  obtain ⟨S₂, r₂, h₂m, h₂f⟩ := run_lg tm K K₀ (max n 1) (by omega) 0 S₁ h₁a
    (by rw [h₁f _ (by simp), h₀ _ (by simp)]) (by rw [h₁f _ (by simp), h₀ _ (by simp)]; rfl)
  rw [log_max_one, Nat.zero_add] at h₂m
  obtain ⟨S₃, r₃, h₃lc, h₃f⟩ := run_mul tm K K₀ _ S₂ h₂m
  have h₃lc' : S₃ (.ext .lc) = List.replicate ℓ true := by
    rw [h₃lc, h₂f _ (by simp) (by simp) (by simp), h₁f _ (by simp), h₀ _ (by simp),
      List.append_nil]
    rfl
  obtain ⟨S₄, r₄, h₄c, h₄f⟩ := run_zinit tm K K₀ S₃ ℓ h₃lc'
  have hfr : ∀ s, s ≠ .ext .a → s ≠ .ext .b → s ≠ .ext .m → s ≠ .ext .lc → s ≠ .ext .c →
      S₄ s = [] := fun s ha hb hm hlc hc => by
    rw [h₄f s hlc hc, h₃f s hm hlc, h₂f s ha hb hm, h₁f s ha, h₀ s ha]
  have hinv : Inv f ℓ 0 S₄ := by
    refine ⟨?_, ?_, fun s hs => ?_, ?_, ?_⟩
    · rw [h₄c, h₃f _ (by simp) (by simp), h₂f _ (by simp) (by simp) (by simp), h₁f _ (by simp),
        h₀ _ (by simp), List.append_nil, natBits_zero]
    · exact hfr _ (by simp) (by simp) (by simp) (by simp) (by simp)
    · have hne : ∀ e, s ≠ .ext e := by rintro e rfl; exact absurd hs (by simp [SK.isSim])
      exact hfr s (hne _) (hne _) (hne _) (hne _) (hne _)
    · rw [hfr _ (by simp) (by simp) (by simp) (by simp) (by simp)]; simp [ansList]
    · exact hfr _ (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨S₅, r₅, h₅ans, h₅o⟩ := run_loop tm K K₀ f Tm hdec ℓ (2 ^ ℓ) 0 S₄ (by omega)
    (Nat.two_pow_pos ℓ) hinv
  obtain ⟨S₆, r₆, h₆o⟩ := run_fin tm K K₀ S₅
  refine ⟨false, S₆, ?_, ?_⟩
  · have hlen : (S₅ (.ext .ans)).length = 2 ^ ℓ := by rw [h₅ans]; simp [ansList]
    rw [hlen] at r₆
    have hm : (Nat.log 2 n + 1 : ℕ) + 1 = Nat.log 2 n + 2 := rfl
    refine ((((((r₁.le le_rfl).trans r₂).trans (r₃.le le_rfl)).trans (r₄.le le_rfl)).trans
      r₅).trans (r₆.le le_rfl)).mono ?_
    simp only [machineTime, ← hℓ]
    omega
  · rw [h₆o, h₅ans, h₅o, List.append_nil, ansList, List.reverse_reverse, truthTable]

end Cslib.Complexity.ETruthTable

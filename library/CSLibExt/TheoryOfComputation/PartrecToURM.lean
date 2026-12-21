/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.URMBridge
import Cslib.Computability.URM.Basic

/-!
# Every partial recursive function is URM-computable

For every partial recursive function `f : ℕ →. ℕ`, some URM program with one input register
computes `n ↦ f n`, halting exactly on the domain of `f`.

## Main results

* `Cslib.PartrecToURMWanted.partrec_to_urm`: every partial recursive function `f : ℕ →. ℕ` is
  URM-computable (Soare, *Recursively Enumerable Sets and Degrees*, Ch. I, Theorem 2.3).

## Implementation notes

The proof compiles the basis `Nat.Partrec'` of partial recursive functions on vectors: the
primitive recursive basis `Nat.Primrec'` (zero, successor, projections, composition and primitive
recursion), composition of partial functions, and unbounded minimization. Programs are built
from blocks in standard form (every jump target is at most the length of the block), so that a
run of a block from its first instruction leaves the block, if at all, at its end. Two
combinators suffice: sequencing, with the jumps of the second block shifted, and a `while` loop
that tests two registers at its head. The behaviour of a block placed inside a larger program is
read off from the block alone. Each compiled function reads its arguments from given registers,
writes its value to a given output register, and leaves every other register below a given
scratch bound unchanged, so blocks can be composed without renaming registers.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Ch. I, Theorem 2.3.
* J. C. Shepherdson and H. E. Sturgis, "Computability of recursive functions",
  *Journal of the ACM* 10 (1963), 217–255.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.PartrecToURMWanted

open Cslib.URM

/-! ### Runs of blocks -/

/-- A run of the block `c` from its first instruction with registers `σ` stops at its end with
registers `σ'`. -/
private def Exec (c : Program) (σ σ' : Regs) : Prop :=
  Steps c ⟨0, σ⟩ ⟨c.length, σ'⟩

/-- A block is in standard form when no jump leaves past its end. -/
private def StdForm (c : Program) : Prop :=
  ∀ instr ∈ c, instr.JumpsBoundedBy c.length

/-- The program `P` contains the block `c` at position `L`, with its jumps shifted by `L`. -/
private def Embeds (P : Program) (L : ℕ) (c : Program) : Prop :=
  ∀ i (h : i < c.length), P[L + i]? = some (c[i].shiftJumps L)

private theorem eq_of_steps_halted {P : Program} {s t : State} (h : Steps P s t)
    (hs : P.length ≤ s.pc) : t = s := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hst, _⟩
  · rfl
  · exact absurd hst (Step.no_step_of_halted hs)

private theorem lift_step {P c : Program} {L : ℕ} (hE : Embeds P L c) {s s' : State}
    (h : Step c s s') : Step P ⟨L + s.pc, s.regs⟩ ⟨L + s'.pc, s'.regs⟩ := by
  have key : ∀ instr, c[s.pc]? = some instr → P[L + s.pc]? = some (instr.shiftJumps L) := by
    intro instr hi
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact hE _ hlt
  cases h with
  | zero hi => exact Step.zero (s := ⟨L + s.pc, s.regs⟩) (key _ hi)
  | succ hi => exact Step.succ (s := ⟨L + s.pc, s.regs⟩) (key _ hi)
  | transfer hi => exact Step.transfer (s := ⟨L + s.pc, s.regs⟩) (key _ hi)
  | @jump_eq m n q hi heq =>
    have h' := Step.jump_eq (s := ⟨L + s.pc, s.regs⟩) (key _ hi) heq
    rw [Nat.add_comm q L] at h'
    exact h'
  | jump_ne hi hne => exact Step.jump_ne (s := ⟨L + s.pc, s.regs⟩) (key _ hi) hne

private theorem lift_steps {P c : Program} {L : ℕ} (hE : Embeds P L c) {s s' : State}
    (h : Steps c s s') : Steps P ⟨L + s.pc, s.regs⟩ ⟨L + s'.pc, s'.regs⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact ih.tail (lift_step hE hst)

private theorem step_pc_le {c : Program} (hS : StdForm c) {s t : State} (h : Step c s t) :
    t.pc ≤ c.length := by
  have hlt := pc_lt_of_step h
  cases h with
  | zero _ | succ _ | transfer _ | jump_ne _ _ => exact hlt
  | jump_eq hi _ => exact hS _ (List.mem_iff_getElem?.mpr ⟨_, hi⟩)

private theorem lower_step {P c : Program} {L : ℕ} (hE : Embeds P L c) (hS : StdForm c)
    {i : ℕ} {σ : Regs} {s' : State} (hi : i < c.length) (h : Step P ⟨L + i, σ⟩ s') :
    ∃ t, Step c ⟨i, σ⟩ t ∧ s' = ⟨L + t.pc, t.regs⟩ ∧ t.pc ≤ c.length := by
  obtain ⟨t, ht⟩ : ∃ t, Step c ⟨i, σ⟩ t := by
    by_contra hne
    have hh : c.length ≤ i := (isHalted_iff_normal (p := c) (s := ⟨i, σ⟩)).mpr hne
    omega
  exact ⟨t, ht, Step.deterministic h (lift_step hE ht), step_pc_le hS ht⟩

/-- A run of a program through an embedded block in standard form that ends outside the block
leaves the block at its end, after a run of the block itself. -/
private theorem lower {P c : Program} {L : ℕ} (hE : Embeds P L c) (hS : StdForm c)
    {s t : State} (h : Steps P s t) (ht : t.pc < L ∨ L + c.length ≤ t.pc) :
    ∀ i σ, s = ⟨L + i, σ⟩ → i ≤ c.length →
      ∃ σ', Steps c ⟨i, σ⟩ ⟨c.length, σ'⟩ ∧ Steps P ⟨L + c.length, σ'⟩ t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rintro i σ rfl hi
    obtain rfl : i = c.length := by simp only at ht; omega
    exact ⟨σ, .refl, .refl⟩
  | head hst hrest ih =>
    rintro i σ rfl hi
    rcases hi.lt_or_eq with hi | rfl
    · obtain ⟨u, hu, rfl, hle⟩ := lower_step hE hS hi hst
      obtain ⟨σ', h₁, h₂⟩ := ih u.pc u.regs rfl hle
      exact ⟨σ', .head hu h₁, h₂⟩
    · exact ⟨σ, .refl, .head hst hrest⟩

private theorem shiftJumps_zero (instr : Instr) : instr.shiftJumps 0 = instr := by
  cases instr <;> rfl

private theorem embeds_left (c d : Program) : Embeds (c ++ d) 0 c := by
  intro i hi
  rw [shiftJumps_zero, Nat.zero_add, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

private theorem embeds_mid (pre c post : Program) :
    Embeds (pre ++ Program.shiftJumps c pre.length ++ post) pre.length c := by
  intro i hi
  have hi' : i < (Program.shiftJumps c pre.length).length := by
    simpa [Program.shiftJumps] using hi
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi']
  simp [Program.shiftJumps, hi]

private theorem exec_of_halted {c : Program} (hS : StdForm c) {σ : Regs} {t : State}
    (h : Steps c ⟨0, σ⟩ t) (ht : c.length ≤ t.pc) : Exec c σ t.regs := by
  have hE : Embeds c 0 c := by
    have := embeds_left c []
    rwa [List.append_nil] at this
  obtain ⟨σ', h₁, h₂⟩ := lower hE hS h (Or.inr (by omega)) 0 σ rfl (Nat.zero_le _)
  have := eq_of_steps_halted h₂ (by simp)
  subst this
  exact h₁

/-! ### Single instructions -/

private theorem exec_single {instr : Instr} {σ τ σ' : Regs} (h : Step [instr] ⟨0, σ⟩ ⟨1, τ⟩) :
    Exec [instr] σ σ' ↔ σ' = τ := by
  constructor
  · intro he
    rcases Relation.ReflTransGen.cases_head he with heq | ⟨s₁, hs, hrest⟩
    · simp at heq
    · obtain rfl := Step.deterministic hs h
      exact congrArg State.regs (eq_of_steps_halted hrest le_rfl)
  · rintro rfl
    exact .single h

private theorem std_single {instr : Instr} (h : ¬instr.IsJump) : StdForm [instr] := by
  intro i hi
  rw [List.mem_singleton] at hi
  subst hi
  exact Instr.jumpsBoundedBy_of_nonJump h _

private theorem std_Z (n : ℕ) : StdForm [Instr.Z n] := std_single (Instr.Z_nonJump n)

private theorem std_S (n : ℕ) : StdForm [Instr.S n] := std_single (Instr.S_nonJump n)

private theorem std_T (a b : ℕ) : StdForm [Instr.T a b] := std_single (Instr.T_nonJump a b)

private theorem exec_Z {n : ℕ} {σ σ' : Regs} :
    Exec [Instr.Z n] σ σ' ↔ σ' = Function.update σ n 0 :=
  exec_single (Step.zero (s := ⟨0, σ⟩) rfl)

private theorem exec_S {n : ℕ} {σ σ' : Regs} :
    Exec [Instr.S n] σ σ' ↔ σ' = Function.update σ n (σ n + 1) :=
  exec_single (Step.succ (s := ⟨0, σ⟩) rfl)

private theorem exec_T {a b : ℕ} {σ σ' : Regs} :
    Exec [Instr.T a b] σ σ' ↔ σ' = Function.update σ b (σ a) :=
  exec_single (Step.transfer (s := ⟨0, σ⟩) rfl)

/-! ### Sequencing -/

/-- Run `c₁`, then `c₂`. -/
private def seqP (c₁ c₂ : Program) : Program := c₁ ++ Program.shiftJumps c₂ c₁.length

private theorem length_seqP (c₁ c₂ : Program) :
    (seqP c₁ c₂).length = c₁.length + c₂.length := by
  simp [seqP, Program.shiftJumps]

private theorem std_seqP {c₁ c₂ : Program} (h₁ : StdForm c₁) (h₂ : StdForm c₂) :
    StdForm (seqP c₁ c₂) := by
  intro instr hmem
  rw [length_seqP]
  simp only [seqP, Program.shiftJumps, List.mem_append, List.mem_map] at hmem
  rcases hmem with h | ⟨j, hj, rfl⟩
  · exact (h₁ _ h).mono (Nat.le_add_right _ _)
  · exact (h₂ _ hj).shiftJumps

private theorem exec_seqP {c₁ c₂ : Program} (h₁ : StdForm c₁) (h₂ : StdForm c₂)
    {σ σ'' : Regs} : Exec (seqP c₁ c₂) σ σ'' ↔ ∃ σ', Exec c₁ σ σ' ∧ Exec c₂ σ' σ'' := by
  have hE₁ : Embeds (seqP c₁ c₂) 0 c₁ := embeds_left c₁ _
  have hE₂ : Embeds (seqP c₁ c₂) c₁.length c₂ := by
    have := embeds_mid c₁ c₂ []
    rwa [List.append_nil] at this
  unfold Exec
  rw [length_seqP]
  constructor
  · intro h
    obtain ⟨σ₁, hs₁, hr₁⟩ := lower hE₁ h₁ h (Or.inr (by simp only; omega)) 0 σ rfl
      (Nat.zero_le _)
    obtain ⟨σ₂, hs₂, hr₂⟩ := lower hE₂ h₂ hr₁ (Or.inr le_rfl) 0 σ₁ (by simp) (Nat.zero_le _)
    have := eq_of_steps_halted hr₂ (length_seqP c₁ c₂).le
    cases this
    exact ⟨σ₁, hs₁, hs₂⟩
  · rintro ⟨σ₁, e₁, e₂⟩
    have l₁ := lift_steps hE₁ e₁
    have l₂ := lift_steps hE₂ e₂
    simp only [Nat.zero_add, Nat.add_zero] at l₁ l₂
    exact l₁.trans l₂

/-! ### Loops -/

/-- `while R m ≠ R n do b`. -/
private def loopP (m n : ℕ) (b : Program) : Program :=
  [Instr.J m n (b.length + 2)] ++ Program.shiftJumps b 1 ++ [Instr.J 0 0 0]

/-- The runs of the loop `while R m ≠ R n do b`, where `R` relates the registers before and
after a run of the body `b`. -/
private inductive LoopRel (m n : ℕ) (R : Regs → Regs → Prop) : Regs → Regs → Prop
  | done {σ : Regs} : σ m = σ n → LoopRel m n R σ σ
  | step {σ σ₁ σ₂ : Regs} : σ m ≠ σ n → R σ σ₁ → LoopRel m n R σ₁ σ₂ → LoopRel m n R σ σ₂

private theorem length_loopP (m n : ℕ) (b : Program) : (loopP m n b).length = b.length + 2 := by
  simp only [loopP, Program.shiftJumps, List.length_append, List.length_singleton,
    List.length_map]
  omega

private theorem std_loopP {m n : ℕ} {b : Program} (hS : StdForm b) : StdForm (loopP m n b) := by
  intro instr hmem
  rw [length_loopP]
  simp only [loopP, Program.shiftJumps, List.mem_append, List.mem_map,
    List.mem_singleton] at hmem
  rcases hmem with (rfl | ⟨j, hj, rfl⟩) | rfl
  · exact Nat.le_refl _
  · exact (hS _ hj).shiftJumps.mono (by omega)
  · exact Nat.zero_le _

private theorem loopP_zero (m n : ℕ) (b : Program) :
    (loopP m n b)[0]? = some (Instr.J m n (b.length + 2)) := by
  simp [loopP]

private theorem loopP_last (m n : ℕ) (b : Program) :
    (loopP m n b)[b.length + 1]? = some (Instr.J 0 0 0) := by
  have h : ([Instr.J m n (b.length + 2)] ++ Program.shiftJumps b 1).length = b.length + 1 := by
    simp only [Program.shiftJumps, List.length_append, List.length_singleton, List.length_map]
    omega
  rw [loopP, List.getElem?_append_right h.le, h, Nat.sub_self]
  rfl

private theorem embeds_loopP (m n : ℕ) (b : Program) : Embeds (loopP m n b) 1 b :=
  embeds_mid [Instr.J m n (b.length + 2)] b [Instr.J 0 0 0]

private theorem step_of_J {P : Program} {s s₁ : State} {m n q : ℕ}
    (hJ : P[s.pc]? = some (Instr.J m n q)) (h : Step P s s₁) :
    (s.regs m = s.regs n ∧ s₁ = ⟨q, s.regs⟩) ∨
      (s.regs m ≠ s.regs n ∧ s₁ = ⟨s.pc + 1, s.regs⟩) := by
  cases h with
  | zero h | succ h | transfer h => rw [hJ] at h; cases h
  | jump_eq h heq => rw [hJ] at h; cases h; exact Or.inl ⟨heq, rfl⟩
  | jump_ne h hne => rw [hJ] at h; cases h; exact Or.inr ⟨hne, rfl⟩

private theorem loopRel_of_steps {m n : ℕ} {b : Program} (hS : StdForm b) {σ' : Regs}
    {s : State} (hs : Steps (loopP m n b) s ⟨b.length + 2, σ'⟩) :
    (s.pc = 0 → LoopRel m n (Exec b) s.regs σ') ∧
      ∀ i, s.pc = i + 1 → i ≤ b.length →
        ∃ σ₁, Steps b ⟨i, s.regs⟩ ⟨b.length, σ₁⟩ ∧ LoopRel m n (Exec b) σ₁ σ' := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨fun h ↦ ?_, fun i h hi ↦ ?_⟩
    · simp at h
    · simp only at h
      omega
  | @head s s₁ hst hrest ih =>
    refine ⟨fun h0 ↦ ?_, fun i hi hle ↦ ?_⟩
    · have hJ : (loopP m n b)[s.pc]? = some (Instr.J m n (b.length + 2)) := by
        rw [h0]
        exact loopP_zero m n b
      rcases step_of_J hJ hst with ⟨heq, rfl⟩ | ⟨hne, rfl⟩
      · have := eq_of_steps_halted hrest (length_loopP m n b).le
        cases this
        exact LoopRel.done heq
      · obtain ⟨σ₁, h₁, h₂⟩ := ih.2 0 (by simp [h0]) (Nat.zero_le _)
        exact LoopRel.step hne h₁ h₂
    · rcases hle.lt_or_eq with hlt | rfl
      · have hst' : Step (loopP m n b) ⟨1 + i, s.regs⟩ s₁ := by
          rw [show 1 + i = s.pc by omega]
          exact hst
        obtain ⟨u, hu, rfl, hule⟩ := lower_step (embeds_loopP m n b) hS hlt hst'
        obtain ⟨σ₁, h₁, h₂⟩ := ih.2 u.pc (Nat.add_comm 1 u.pc) hule
        exact ⟨σ₁, .head hu h₁, h₂⟩
      · have hJ : (loopP m n b)[s.pc]? = some (Instr.J 0 0 0) := by
          rw [hi]
          exact loopP_last m n b
        rcases step_of_J hJ hst with ⟨-, rfl⟩ | ⟨hne, -⟩
        · exact ⟨s.regs, .refl, ih.1 rfl⟩
        · exact absurd rfl hne

private theorem exec_loopP {m n : ℕ} {b : Program} (hS : StdForm b) {σ σ' : Regs} :
    Exec (loopP m n b) σ σ' ↔ LoopRel m n (Exec b) σ σ' := by
  rw [Exec, length_loopP]
  constructor
  · intro h
    exact (loopRel_of_steps hS h).1 rfl
  · intro h
    induction h with
    | done heq => exact .single (Step.jump_eq (s := ⟨0, _⟩) (loopP_zero m n b) heq)
    | @step σ σ₁ σ₂ hne hb _ ih =>
      have hb' : Steps b ⟨0, σ⟩ ⟨b.length, σ₁⟩ := hb
      have l := lift_steps (embeds_loopP m n b) hb'
      simp only [Nat.add_zero] at l
      rw [Nat.add_comm 1 b.length] at l
      exact .head (Step.jump_ne (s := ⟨0, σ⟩) (loopP_zero m n b) hne)
        (l.trans (.head (Step.jump_eq (s := ⟨b.length + 1, σ₁⟩) (loopP_last m n b) rfl) ih))

/-! ### Compiled functions -/

/-- The block `c` computes `f` on the arguments in the registers `ins`: it writes the value to
`out`, leaves every other register below `s` unchanged, and halts exactly when `f` is defined. -/
private def Computes {k : ℕ} (c : Program) (f : List.Vector ℕ k →. ℕ) (ins : Fin k → ℕ)
    (out s : ℕ) : Prop :=
  StdForm c ∧
    (∀ σ σ', Exec c σ σ' →
      σ' out ∈ f (List.Vector.ofFn fun i ↦ σ (ins i)) ∧ ∀ r < s, r ≠ out → σ' r = σ r) ∧
    ∀ σ, (f (List.Vector.ofFn fun i ↦ σ (ins i))).Dom → ∃ σ', Exec c σ σ'

/-- `f` is computed by a block for all argument registers, output register and scratch bound
with the argument and output registers below the scratch bound. -/
private def Compilable {k : ℕ} (f : List.Vector ℕ k →. ℕ) : Prop :=
  ∀ (ins : Fin k → ℕ) (out s : ℕ), (∀ i, ins i < s) → out < s → ∃ c, Computes c f ins out s

private theorem computes_total {k : ℕ} {c : Program} {f : List.Vector ℕ k → ℕ}
    {ins : Fin k → ℕ} {out s : ℕ} (hS : StdForm c)
    (hsound : ∀ σ σ', Exec c σ σ' →
      σ' out = f (List.Vector.ofFn fun i ↦ σ (ins i)) ∧ ∀ r < s, r ≠ out → σ' r = σ r)
    (hterm : ∀ σ, ∃ σ', Exec c σ σ') : Computes c (f : List.Vector ℕ k →. ℕ) ins out s := by
  refine ⟨hS, fun σ σ' h ↦ ⟨?_, (hsound σ σ' h).2⟩, fun σ _ ↦ hterm σ⟩
  rw [PFun.coe_val, (hsound σ σ' h).1]
  exact Part.mem_some _

private theorem total_of_computes {k : ℕ} {c : Program} {f : List.Vector ℕ k → ℕ}
    {ins : Fin k → ℕ} {out s : ℕ} (h : Computes c (f : List.Vector ℕ k →. ℕ) ins out s) :
    StdForm c ∧ (∀ σ σ', Exec c σ σ' →
      σ' out = f (List.Vector.ofFn fun i ↦ σ (ins i)) ∧ ∀ r < s, r ≠ out → σ' r = σ r) ∧
    ∀ σ, ∃ σ', Exec c σ σ' := by
  refine ⟨h.1, fun σ σ' he ↦ ⟨?_, (h.2.1 σ σ' he).2⟩, fun σ ↦ h.2.2 σ (by simp)⟩
  have := (h.2.1 σ σ' he).1
  rwa [PFun.coe_val, Part.mem_some_iff] at this

private theorem ofFn_cons {k : ℕ} (σ : Regs) (a : ℕ) (h : Fin k → ℕ) :
    (List.Vector.ofFn fun i ↦ σ ((Fin.cons a h : Fin (k + 1) → ℕ) i)) =
      σ a ::ᵥ List.Vector.ofFn fun i ↦ σ (h i) := by
  ext i
  induction i using Fin.cases <;>
    simp [List.Vector.get_ofFn, List.Vector.get_cons_succ]

private theorem mem_mOfFn_succ_iff {k : ℕ} {f : Fin (k + 1) → Part ℕ}
    {x : List.Vector ℕ (k + 1)} :
    x ∈ List.Vector.mOfFn f ↔ ∃ a ∈ f 0, ∃ w ∈ List.Vector.mOfFn (fun i ↦ f i.succ),
      x = a ::ᵥ w := by
  simp only [List.Vector.mOfFn, Part.bind_eq_bind, Part.mem_bind_iff, Part.pure_eq_some,
    Part.mem_some_iff]

/-! ### Composition -/

private theorem compilable_vec {m : ℕ} : ∀ {k : ℕ} (g : Fin k → List.Vector ℕ m →. ℕ),
    (∀ i, Compilable (g i)) → ∀ (ins : Fin m → ℕ) (t s : ℕ), (∀ j, ins j < t) → t + k ≤ s →
    ∃ c, StdForm c ∧
      (∀ σ σ', Exec c σ σ' →
        ∃ w ∈ List.Vector.mOfFn (fun i ↦ g i (List.Vector.ofFn fun j ↦ σ (ins j))),
          (∀ i : Fin k, σ' (t + i) = w.get i) ∧ ∀ r < t, σ' r = σ r) ∧
      ∀ σ, (List.Vector.mOfFn fun i ↦ g i (List.Vector.ofFn fun j ↦ σ (ins j))).Dom →
        ∃ σ', Exec c σ σ'
  | 0, _, _, _, _, _, _, _ => by
    refine ⟨[], fun _ h ↦ by simp at h, fun σ σ' h ↦ ⟨List.Vector.nil, Part.mem_some _,
      fun i ↦ i.elim0, fun r _ ↦ ?_⟩, fun σ _ ↦ ⟨σ, .refl⟩⟩
    exact congrFun (congrArg State.regs (eq_of_steps_halted h le_rfl)) r
  | k + 1, g, hg, ins, t, s, hins, hts => by
    obtain ⟨c₀, hS₀, h₀s, h₀t⟩ := hg 0 ins t s (fun j ↦ by have := hins j; omega) (by omega)
    obtain ⟨c₁, hS₁, h₁s, h₁t⟩ := compilable_vec (fun i ↦ g i.succ) (fun i ↦ hg i.succ) ins
      (t + 1) s (fun j ↦ by have := hins j; omega) (by omega)
    have hvec : ∀ σ σ₁ : Regs, (∀ r < s, r ≠ t → σ₁ r = σ r) →
        (List.Vector.ofFn fun j ↦ σ₁ (ins j)) = List.Vector.ofFn fun j ↦ σ (ins j) := by
      intro σ σ₁ hp
      congr 1
      funext j
      exact hp _ (by have := hins j; omega) (by have := hins j; omega)
    refine ⟨seqP c₀ c₁, std_seqP hS₀ hS₁, fun σ σ'' h ↦ ?_, fun σ hd ↦ ?_⟩
    · obtain ⟨σ₁, e₀, e₁⟩ := (exec_seqP hS₀ hS₁).1 h
      obtain ⟨hv₀, hp₀⟩ := h₀s σ σ₁ e₀
      obtain ⟨w, hw, hwv, hwp⟩ := h₁s σ₁ σ'' e₁
      rw [hvec σ σ₁ hp₀] at hw
      refine ⟨σ₁ t ::ᵥ w, mem_mOfFn_succ_iff.mpr ⟨σ₁ t, hv₀, w, hw, rfl⟩, fun i ↦ ?_,
        fun r hr ↦ ?_⟩
      · induction i using Fin.cases with
        | zero => simp [hwp t (by omega)]
        | succ j =>
          rw [List.Vector.get_cons_succ, ← hwv j, Fin.val_succ]
          congr 1
          omega
      · rw [hwp r (by omega), hp₀ r (by omega) (by omega)]
    · obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hd
      obtain ⟨a, ha, w, hw, -⟩ := mem_mOfFn_succ_iff.mp hx
      obtain ⟨σ₁, e₀⟩ := h₀t σ (Part.dom_iff_mem.mpr ⟨a, ha⟩)
      obtain ⟨σ₂, e₁⟩ := h₁t σ₁ (by
        rw [hvec σ σ₁ (h₀s σ σ₁ e₀).2]
        exact Part.dom_iff_mem.mpr ⟨w, hw⟩)
      exact ⟨σ₂, (exec_seqP hS₀ hS₁).2 ⟨σ₁, e₀, e₁⟩⟩

private theorem compilable_comp {m k : ℕ} {f : List.Vector ℕ k →. ℕ}
    {g : Fin k → List.Vector ℕ m →. ℕ} (hf : Compilable f) (hg : ∀ i, Compilable (g i)) :
    Compilable fun v ↦ (List.Vector.mOfFn fun i ↦ g i v) >>= f := by
  intro ins out s hins hout
  obtain ⟨c₁, hS₁, h₁s, h₁t⟩ := compilable_vec g hg ins s (s + k) hins le_rfl
  obtain ⟨c₂, hS₂, h₂s, h₂t⟩ := hf (fun i ↦ s + i) out (s + k)
    (fun i ↦ by have := i.isLt; omega) (by omega)
  have hw : ∀ σ₁ : Regs, ∀ w : List.Vector ℕ k, (∀ i : Fin k, σ₁ (s + i) = w.get i) →
      (List.Vector.ofFn fun i : Fin k ↦ σ₁ (s + i)) = w := by
    intro σ₁ w hwv
    ext i
    simp [List.Vector.get_ofFn, hwv i]
  refine ⟨seqP c₁ c₂, std_seqP hS₁ hS₂, fun σ σ'' h ↦ ?_, fun σ hd ↦ ?_⟩
  · obtain ⟨σ₁, e₁, e₂⟩ := (exec_seqP hS₁ hS₂).1 h
    obtain ⟨w, hwm, hwv, hwp⟩ := h₁s σ σ₁ e₁
    obtain ⟨hv, hp⟩ := h₂s σ₁ σ'' e₂
    rw [hw σ₁ w hwv] at hv
    refine ⟨?_, fun r hr hne ↦ ?_⟩
    · exact Part.mem_bind_iff.mpr ⟨w, hwm, hv⟩
    · rw [hp r (by omega) hne, hwp r hr]
  · obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨w, hwm, hx⟩ := Part.mem_bind_iff.mp hx
    obtain ⟨σ₁, e₁⟩ := h₁t σ (Part.dom_iff_mem.mpr ⟨w, hwm⟩)
    obtain ⟨w', hw', hwv, -⟩ := h₁s σ σ₁ e₁
    obtain rfl := Part.mem_unique hwm hw'
    obtain ⟨σ₂, e₂⟩ := h₂t σ₁ (by
      rw [hw σ₁ w hwv]
      exact Part.dom_iff_mem.mpr ⟨x, hx⟩)
    exact ⟨σ₂, (exec_seqP hS₁ hS₂).2 ⟨σ₁, e₁, e₂⟩⟩

/-! ### Primitive recursion -/

/-- The function defined by primitive recursion from `f` and `g`, at the parameters `tv`. -/
private def precFn {n : ℕ} (f : List.Vector ℕ n → ℕ) (g : List.Vector ℕ (n + 2) → ℕ)
    (tv : List.Vector ℕ n) (k : ℕ) : ℕ :=
  k.rec (f tv) fun y IH ↦ g (y ::ᵥ IH ::ᵥ tv)

private theorem compilable_prec {n : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ (n + 2) → ℕ} (hf : Compilable (f : List.Vector ℕ n →. ℕ))
    (hg : Compilable (g : List.Vector ℕ (n + 2) →. ℕ)) :
    Compilable ((fun v : List.Vector ℕ (n + 1) ↦
      v.head.rec (f v.tail) fun y IH ↦ g (y ::ᵥ IH ::ᵥ v.tail) : List.Vector ℕ (n + 1) → ℕ) :
        List.Vector ℕ (n + 1) →. ℕ) := by
  intro ins out s hins hout
  obtain ⟨cf, hcf⟩ := hf (fun i ↦ ins i.succ) (s + 1) (s + 3)
    (fun i ↦ by have := hins i.succ; omega) (by omega)
  have hgin : ∀ i, (Fin.cons s (Fin.cons (s + 1) fun i ↦ ins i.succ) : Fin (n + 2) → ℕ) i <
      s + 3 := by
    intro i
    induction i using Fin.cases with
    | zero => simp
    | succ j =>
      induction j using Fin.cases with
      | zero => simp
      | succ l =>
        have := hins l.succ
        simp only [Fin.cons_succ]
        omega
  obtain ⟨cg, hcg⟩ := hg _ (s + 2) (s + 3) hgin (by omega)
  obtain ⟨hSf, hf₁, hf₂⟩ := total_of_computes hcf
  obtain ⟨hSg, hg₁, hg₂⟩ := total_of_computes hcg
  have hSi : StdForm (seqP [Instr.T (s + 2) (s + 1)] [Instr.S s]) := std_seqP (std_T _ _) (std_S _)
  have hSb : StdForm (seqP cg (seqP [Instr.T (s + 2) (s + 1)] [Instr.S s])) := std_seqP hSg hSi
  have hbody : ∀ τ τ', Exec (seqP cg (seqP [Instr.T (s + 2) (s + 1)] [Instr.S s])) τ τ' →
      τ' s = τ s + 1 ∧
        τ' (s + 1) = g (τ s ::ᵥ τ (s + 1) ::ᵥ List.Vector.ofFn fun i ↦ τ (ins i.succ)) ∧
        ∀ r < s, τ' r = τ r := by
    intro τ τ' h
    obtain ⟨τ₁, h₁, h₂⟩ := (exec_seqP hSg hSi).1 h
    obtain ⟨τ₂, h₂, h₃⟩ := (exec_seqP (std_T _ _) (std_S _)).1 h₂
    rw [exec_T] at h₂
    rw [exec_S] at h₃
    subst h₂ h₃
    obtain ⟨hv, hp⟩ := hg₁ τ τ₁ h₁
    rw [ofFn_cons, ofFn_cons] at hv
    refine ⟨?_, ?_, fun r hr ↦ ?_⟩
    · simp [hp s (by omega) (by omega)]
    · simp [hv]
    · simp [show r ≠ s by omega, show r ≠ s + 1 by omega, hp r (by omega) (by omega)]
  have hbterm : ∀ τ, ∃ τ', Exec (seqP cg (seqP [Instr.T (s + 2) (s + 1)] [Instr.S s])) τ τ' := by
    intro τ
    obtain ⟨τ₁, h₁⟩ := hg₂ τ
    exact ⟨_, (exec_seqP hSg hSi).2 ⟨τ₁, h₁,
      (exec_seqP (std_T _ _) (std_S _)).2 ⟨_, exec_T.2 rfl, exec_S.2 rfl⟩⟩⟩
  have hloop : ∀ σ τ τ' : Regs, LoopRel s (ins 0)
      (Exec (seqP cg (seqP [Instr.T (s + 2) (s + 1)] [Instr.S s]))) τ τ' →
      (∀ r < s, τ r = σ r) →
      τ (s + 1) = precFn f g (List.Vector.ofFn fun i ↦ σ (ins i.succ)) (τ s) →
      (∀ r < s, τ' r = σ r) ∧
        τ' (s + 1) = precFn f g (List.Vector.ofFn fun i ↦ σ (ins i.succ)) (τ' s) ∧
        τ' s = τ' (ins 0) := by
    intro σ τ τ' hl
    induction hl with
    | done heq => exact fun h1 h2 ↦ ⟨h1, h2, heq⟩
    | @step τ τ₁ τ₂ _ hb _ ih =>
      intro h1 h2
      obtain ⟨e1, e2, e3⟩ := hbody _ _ hb
      refine ih (fun r hr ↦ (e3 r hr).trans (h1 r hr)) ?_
      have htv : (List.Vector.ofFn fun i ↦ τ (ins i.succ)) =
          List.Vector.ofFn fun i ↦ σ (ins i.succ) := by
        congr 1
        funext i
        exact h1 _ (hins _)
      rw [e2, e1, h2, htv]
      rfl
  have hterm : ∀ (σ : Regs) d τ, (∀ r < s, τ r = σ r) → τ s + d = σ (ins 0) →
      ∃ τ', LoopRel s (ins 0)
        (Exec (seqP cg (seqP [Instr.T (s + 2) (s + 1)] [Instr.S s]))) τ τ' := by
    intro σ d
    induction d with
    | zero =>
      intro τ h1 h2
      exact ⟨τ, .done (by rw [h1 _ (hins 0)]; omega)⟩
    | succ d ih =>
      intro τ h1 h2
      obtain ⟨τ₁, hb⟩ := hbterm τ
      obtain ⟨e1, -, e3⟩ := hbody _ _ hb
      obtain ⟨τ', hl⟩ := ih τ₁ (fun r hr ↦ (e3 r hr).trans (h1 r hr)) (by omega)
      exact ⟨τ', .step (by rw [h1 _ (hins 0)]; omega) hb hl⟩
  have hSl := std_loopP (m := s) (n := ins 0) hSb
  have hS₃ := std_seqP hSl (std_T (s + 1) out)
  have hS₂ := std_seqP (std_Z s) hS₃
  refine ⟨seqP cf (seqP [Instr.Z s] (seqP (loopP s (ins 0)
    (seqP cg (seqP [Instr.T (s + 2) (s + 1)] [Instr.S s]))) [Instr.T (s + 1) out])),
    computes_total (std_seqP hSf hS₂) (fun σ σ'' h ↦ ?_) (fun σ ↦ ?_)⟩
  · obtain ⟨σ₁, h₁, h'⟩ := (exec_seqP hSf hS₂).1 h
    obtain ⟨σ₂, h₂, h''⟩ := (exec_seqP (std_Z s) hS₃).1 h'
    obtain ⟨τ', hl, h₃⟩ := (exec_seqP hSl (std_T (s + 1) out)).1 h''
    rw [exec_Z] at h₂
    rw [exec_T] at h₃
    rw [exec_loopP hSb] at hl
    subst h₂ h₃
    obtain ⟨v1, p1⟩ := hf₁ σ σ₁ h₁
    obtain ⟨F1, F2, F3⟩ := hloop σ _ _ hl
      (fun r hr ↦ by
        rw [Function.update_of_ne (by omega), p1 r (by omega) (by omega)])
      (by simp [v1, precFn])
    refine ⟨?_, fun r hr hne ↦ ?_⟩
    · rw [Function.update_self, F2, F3, F1 _ (hins 0)]
      simp only [List.Vector.head_ofFn, List.Vector.tail_ofFn]
      rfl
    · rw [Function.update_of_ne hne, F1 r hr]
  · obtain ⟨σ₁, h₁⟩ := hf₂ σ
    obtain ⟨-, p1⟩ := hf₁ σ σ₁ h₁
    obtain ⟨τ', hl⟩ := hterm σ (σ (ins 0)) (Function.update σ₁ s 0)
      (fun r hr ↦ by
        rw [Function.update_of_ne (by omega), p1 r (by omega) (by omega)])
      (by simp)
    exact ⟨_, (exec_seqP hSf hS₂).2 ⟨σ₁, h₁, (exec_seqP (std_Z s) hS₃).2 ⟨_, exec_Z.2 rfl,
      (exec_seqP hSl (std_T (s + 1) out)).2 ⟨τ', (exec_loopP hSb).2 hl, exec_T.2 rfl⟩⟩⟩⟩

/-! ### Minimization -/

private theorem compilable_rfind {n : ℕ} {f : List.Vector ℕ (n + 1) → ℕ}
    (hf : Compilable (f : List.Vector ℕ (n + 1) →. ℕ)) :
    Compilable fun v : List.Vector ℕ n ↦
      Nat.rfind fun k ↦ Part.some (decide (f (k ::ᵥ v) = 0)) := by
  intro ins out s hins hout
  have hfin : ∀ i, (Fin.cons s ins : Fin (n + 1) → ℕ) i < s + 3 := by
    intro i
    induction i using Fin.cases with
    | zero => simp
    | succ j =>
      have := hins j
      simp only [Fin.cons_succ]
      omega
  obtain ⟨cf, hcf⟩ := hf _ (s + 1) (s + 3) hfin (by omega)
  obtain ⟨hSf, hf₁, hf₂⟩ := total_of_computes hcf
  have hSb : StdForm (seqP [Instr.S s] cf) := std_seqP (std_S s) hSf
  have hbody : ∀ τ τ', Exec (seqP [Instr.S s] cf) τ τ' →
      τ' s = τ s + 1 ∧
        τ' (s + 1) = f ((τ s + 1) ::ᵥ List.Vector.ofFn fun i ↦ τ (ins i)) ∧
        τ' (s + 2) = τ (s + 2) ∧ ∀ r < s, τ' r = τ r := by
    intro τ τ' h
    obtain ⟨τ₁, h₁, h₂⟩ := (exec_seqP (std_S s) hSf).1 h
    rw [exec_S] at h₁
    subst h₁
    obtain ⟨hv, hp⟩ := hf₁ _ τ' h₂
    rw [ofFn_cons] at hv
    have hins' : (List.Vector.ofFn fun i ↦ Function.update τ s (τ s + 1) (ins i)) =
        List.Vector.ofFn fun i ↦ τ (ins i) := by
      congr 1
      funext i
      exact Function.update_of_ne (by have := hins i; omega) _ _
    rw [hins', Function.update_self] at hv
    refine ⟨?_, hv, ?_, fun r hr ↦ ?_⟩
    · rw [hp s (by omega) (by omega), Function.update_self]
    · rw [hp (s + 2) (by omega) (by omega), Function.update_of_ne (by omega)]
    · rw [hp r (by omega) (by omega), Function.update_of_ne (by omega)]
  have hbterm : ∀ τ, ∃ τ', Exec (seqP [Instr.S s] cf) τ τ' := by
    intro τ
    obtain ⟨τ₁, h₁⟩ := hf₂ (Function.update τ s (τ s + 1))
    exact ⟨τ₁, (exec_seqP (std_S s) hSf).2 ⟨_, exec_S.2 rfl, h₁⟩⟩
  have hstep : ∀ σ τ τ₁ : Regs, Exec (seqP [Instr.S s] cf) τ τ₁ → (∀ r < s, τ r = σ r) →
      τ (s + 2) = 0 → τ (s + 1) = f (τ s ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) →
      (∀ j < τ s, f (j ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) ≠ 0) →
      τ (s + 1) ≠ τ (s + 2) →
      (∀ r < s, τ₁ r = σ r) ∧ τ₁ (s + 2) = 0 ∧
        τ₁ (s + 1) = f (τ₁ s ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) ∧
        (∀ j < τ₁ s, f (j ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) ≠ 0) ∧ τ₁ s = τ s + 1 := by
    intro σ τ τ₁ hb h1 h2 h3 h4 hne
    obtain ⟨e1, e2, e3, e4⟩ := hbody _ _ hb
    have htv : (List.Vector.ofFn fun i ↦ τ (ins i)) = List.Vector.ofFn fun i ↦ σ (ins i) := by
      congr 1
      funext i
      exact h1 _ (hins i)
    refine ⟨fun r hr ↦ (e4 r hr).trans (h1 r hr), by rw [e3, h2], by rw [e2, e1, htv], ?_, e1⟩
    intro j hj
    rw [e1] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h4 j hj
    · rw [← h3]
      rw [h2] at hne
      exact hne
  have hloop : ∀ σ τ τ' : Regs, LoopRel (s + 1) (s + 2) (Exec (seqP [Instr.S s] cf)) τ τ' →
      (∀ r < s, τ r = σ r) → τ (s + 2) = 0 →
      τ (s + 1) = f (τ s ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) →
      (∀ j < τ s, f (j ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) ≠ 0) →
      (∀ r < s, τ' r = σ r) ∧ τ' s ∈ Nat.rfind fun k ↦
        Part.some (decide (f (k ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) = 0)) := by
    intro σ τ τ' hl
    induction hl with
    | @done τ heq =>
      intro h1 h2 h3 h4
      refine ⟨h1, Nat.mem_rfind.mpr ⟨?_, fun hm ↦ ?_⟩⟩
      · rw [Part.mem_some_iff, eq_comm, decide_eq_true_iff, ← h3, heq, h2]
      · rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]
        exact h4 _ hm
    | @step τ τ₁ τ₂ hne hb _ ih =>
      intro h1 h2 h3 h4
      obtain ⟨g1, g2, g3, g4, -⟩ := hstep σ τ τ₁ hb h1 h2 h3 h4 hne
      exact ih g1 g2 g3 g4
  have hterm : ∀ (σ : Regs) a, f (a ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) = 0 → ∀ d τ,
      (∀ r < s, τ r = σ r) → τ (s + 2) = 0 →
      τ (s + 1) = f (τ s ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) →
      (∀ j < τ s, f (j ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) ≠ 0) → τ s + d = a →
      ∃ τ', LoopRel (s + 1) (s + 2) (Exec (seqP [Instr.S s] cf)) τ τ' := by
    intro σ a ha d
    induction d with
    | zero =>
      intro τ _ h2 h3 _ h5
      refine ⟨τ, .done ?_⟩
      rw [h3, h2, show τ s = a by omega, ha]
    | succ d ih =>
      intro τ h1 h2 h3 h4 h5
      by_cases heq : τ (s + 1) = τ (s + 2)
      · exact ⟨τ, .done heq⟩
      · obtain ⟨τ₁, hb⟩ := hbterm τ
        obtain ⟨g1, g2, g3, g4, g5⟩ := hstep σ τ τ₁ hb h1 h2 h3 h4 heq
        obtain ⟨τ', hl⟩ := ih τ₁ g1 g2 g3 g4 (by omega)
        exact ⟨τ', .step heq hb hl⟩
  have hinit : ∀ σ σ₂, Exec cf (Function.update σ s 0) σ₂ →
      (∀ r < s, Function.update σ₂ (s + 2) 0 r = σ r) ∧ Function.update σ₂ (s + 2) 0 (s + 2) = 0 ∧
      Function.update σ₂ (s + 2) 0 (s + 1) =
        f (Function.update σ₂ (s + 2) 0 s ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) ∧
      (∀ j < Function.update σ₂ (s + 2) 0 s,
        f (j ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) ≠ 0) ∧
      Function.update σ₂ (s + 2) 0 s = 0 := by
    intro σ σ₂ h₂
    obtain ⟨v2, p2⟩ := hf₁ _ σ₂ h₂
    have hins' : (List.Vector.ofFn fun i ↦ Function.update σ s 0 (ins i)) =
        List.Vector.ofFn fun i ↦ σ (ins i) := by
      congr 1
      funext i
      exact Function.update_of_ne (by have := hins i; omega) _ _
    rw [ofFn_cons, Function.update_self, hins'] at v2
    have hs0 : Function.update σ₂ (s + 2) 0 s = 0 := by
      rw [Function.update_of_ne (by omega), p2 s (by omega) (by omega), Function.update_self]
    refine ⟨fun r hr ↦ ?_, Function.update_self .., ?_, fun j hj ↦ ?_, hs0⟩
    · rw [Function.update_of_ne (by omega), p2 r (by omega) (by omega),
        Function.update_of_ne (by omega)]
    · rw [hs0, Function.update_of_ne (by omega), v2]
    · rw [hs0] at hj
      exact absurd hj (Nat.not_lt_zero _)
  have hSl := std_loopP (m := s + 1) (n := s + 2) hSb
  have hS₄ := std_seqP hSl (std_T s out)
  have hS₃ := std_seqP (std_Z (s + 2)) hS₄
  have hS₂ := std_seqP hSf hS₃
  refine ⟨seqP [Instr.Z s] (seqP cf (seqP [Instr.Z (s + 2)]
    (seqP (loopP (s + 1) (s + 2) (seqP [Instr.S s] cf)) [Instr.T s out]))),
    std_seqP (std_Z s) hS₂, fun σ σ'' h ↦ ?_, fun σ hd ↦ ?_⟩
  · obtain ⟨σ₁, h₁, h'⟩ := (exec_seqP (std_Z s) hS₂).1 h
    obtain ⟨σ₂, h₂, h''⟩ := (exec_seqP hSf hS₃).1 h'
    obtain ⟨σ₃, h₃, h'''⟩ := (exec_seqP (std_Z (s + 2)) hS₄).1 h''
    obtain ⟨τ', hl, h₄⟩ := (exec_seqP hSl (std_T s out)).1 h'''
    rw [exec_Z] at h₁ h₃
    rw [exec_T] at h₄
    rw [exec_loopP hSb] at hl
    subst h₁ h₃ h₄
    obtain ⟨i1, i2, i3, i4, -⟩ := hinit σ σ₂ h₂
    obtain ⟨F1, F2⟩ := hloop σ _ _ hl i1 i2 i3 i4
    refine ⟨?_, fun r hr hne ↦ ?_⟩
    · dsimp only
      rw [Function.update_self]
      exact F2
    · rw [Function.update_of_ne hne, F1 r hr]
  · obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp hd
    have ha' : f (a ::ᵥ List.Vector.ofFn fun i ↦ σ (ins i)) = 0 := by
      have := (Nat.mem_rfind.mp ha).1
      rwa [Part.mem_some_iff, eq_comm, decide_eq_true_iff] at this
    obtain ⟨σ₂, h₂⟩ := hf₂ (Function.update σ s 0)
    obtain ⟨i1, i2, i3, i4, i5⟩ := hinit σ σ₂ h₂
    obtain ⟨τ', hl⟩ := hterm σ a ha' a _ i1 i2 i3 i4 (by rw [i5, Nat.zero_add])
    exact ⟨_, (exec_seqP (std_Z s) hS₂).2 ⟨_, exec_Z.2 rfl, (exec_seqP hSf hS₃).2 ⟨σ₂, h₂,
      (exec_seqP (std_Z (s + 2)) hS₄).2 ⟨_, exec_Z.2 rfl,
        (exec_seqP hSl (std_T s out)).2 ⟨τ', (exec_loopP hSb).2 hl, exec_T.2 rfl⟩⟩⟩⟩⟩

/-! ### The main theorem -/

private theorem compilable_of_primrec' {k : ℕ} {f : List.Vector ℕ k → ℕ} (hf : Nat.Primrec' f) :
    Compilable (f : List.Vector ℕ k →. ℕ) := by
  induction hf with
  | zero =>
    intro _ out s _ _
    refine ⟨[Instr.Z out], computes_total (std_Z out) (fun σ σ' h ↦ ?_)
      (fun σ ↦ ⟨_, exec_Z.2 rfl⟩)⟩
    rw [exec_Z] at h
    subst h
    exact ⟨Function.update_self .., fun r _ hr ↦ Function.update_of_ne hr ..⟩
  | succ =>
    intro ins out s _ _
    refine ⟨seqP [Instr.T (ins 0) out] [Instr.S out],
      computes_total (std_seqP (std_T _ _) (std_S _)) (fun σ σ' h ↦ ?_)
        (fun σ ↦ ⟨_, (exec_seqP (std_T _ _) (std_S _)).2 ⟨_, exec_T.2 rfl, exec_S.2 rfl⟩⟩)⟩
    obtain ⟨σ₁, h₁, h₂⟩ := (exec_seqP (std_T _ _) (std_S _)).1 h
    rw [exec_T] at h₁
    rw [exec_S] at h₂
    subst h₁ h₂
    refine ⟨?_, fun r _ hne ↦ ?_⟩
    · simp [List.Vector.head_ofFn]
    · simp [Function.update_of_ne hne]
  | get i =>
    intro ins out s _ _
    refine ⟨[Instr.T (ins i) out], computes_total (std_T _ _) (fun σ σ' h ↦ ?_)
      (fun σ ↦ ⟨_, exec_T.2 rfl⟩)⟩
    rw [exec_T] at h
    subst h
    exact ⟨by simp [List.Vector.get_ofFn], fun r _ hr ↦ Function.update_of_ne hr ..⟩
  | comp g _ _ hf hg =>
    refine Eq.mp (congrArg Compilable (funext fun v ↦ ?_)) (compilable_comp hf hg)
    simp only [PFun.coe_val, ← Part.pure_eq_some, List.Vector.mOfFn_pure]
    exact Part.eq_some_iff.mpr
      (Part.mem_bind_iff.mpr ⟨_, Part.mem_some _, by rw [PFun.coe_val]; exact Part.mem_some _⟩)
  | prec _ _ hf hg => exact compilable_prec hf hg

private theorem compilable_of_partrec' {k : ℕ} {f : List.Vector ℕ k →. ℕ}
    (hf : Nat.Partrec' f) : Compilable f := by
  induction hf with
  | prim hp => exact compilable_of_primrec' hp
  | comp _ _ _ hf hg => exact compilable_comp hf hg
  | rfind _ hf => exact compilable_rfind hf

/-- **Every partial recursive function is URM-computable**: the converse of
`Cslib.URM.partrec_of_computable`, by compiling `Nat.Partrec.Code` to URM
programs. Source: Soare, *Recursively Enumerable Sets and Degrees*, Ch. I,
Theorem 2.3 (equivalence of URM machines and partial recursive functions);
Shepherdson–Sturgis, "Computability of recursive functions",
*Journal of the ACM* 10 (1963), 217–255. -/
public theorem partrec_to_urm : ∀ {f : ℕ →. ℕ}, Partrec f →
  Cslib.URM.Computable 1 (fun inputs ↦ f (inputs 0))
    := by
  intro f hf
  obtain ⟨c, hS, hsound, hterm⟩ := compilable_of_partrec' (Nat.Partrec'.part_iff₁.mpr hf)
    (fun _ ↦ 0) 0 1 (fun _ ↦ Nat.zero_lt_one) Nat.zero_lt_one
  refine ⟨c, fun inputs ↦ ?_⟩
  have h0 : Regs.ofInputs (List.ofFn inputs) 0 = inputs 0 := by
    simp [Regs.ofInputs]
  have hmem : ∀ v, v ∈ f (inputs 0) ↔ v ∈ (fun w : List.Vector ℕ 1 ↦ f w.head)
      (List.Vector.ofFn fun i ↦ Regs.ofInputs (List.ofFn inputs) ((fun _ ↦ 0) i)) := by
    intro v
    simp only [List.Vector.head_ofFn]
    rw [h0]
  apply Part.ext
  intro v
  rw [← Part.eq_some_iff, ← haltsWithResult_iff_eval]
  constructor
  · rintro ⟨t, hst, hhalt, hout⟩
    have he := exec_of_halted hS hst hhalt
    rw [← hout]
    exact (hmem _).mpr (hsound _ _ he).1
  · intro hv
    obtain ⟨σ', he⟩ := hterm _ (Part.dom_iff_mem.mpr ⟨v, (hmem v).mp hv⟩)
    exact ⟨⟨c.length, σ'⟩, he, le_rfl, Part.mem_unique (hsound _ _ he).1 ((hmem v).mp hv)⟩

end Cslib.PartrecToURMWanted

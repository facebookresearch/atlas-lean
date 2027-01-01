/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Logic.Function.Iterate

/-!
# Structured stack programs

A small structured programming language over registers indexed by natural numbers, each holding a
list of booleans: pushing a constant bit, popping, a three-way branch on the top of a register,
sequencing and bounded loops (the body runs as many times as the loop register is long when the
loop starts). Its semantics `exec` is a total function on states; `steps` is the exact number of
steps that the multi-stack machine compiled from a program takes (see the compiler in
`ImmermanVardi.Eval.Machine`), and `stepBound` bounds it when every loop runs over one register
that the program never writes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.StackProg

open Function

/-- **Structured stack programs.** Programs over registers $r \in \mathbb{N}$, each holding a list
of booleans, are built from: the empty program; pushing a bit $b$ on register $r$; popping
register $r$; a branch on register $r$ that runs one of three programs according to whether $r$
is empty, has top bit false or has top bit true; sequential composition; and the loop that runs a
body $\ell$ times, where $\ell$ is the length of register $r$ when the loop starts. -/
inductive Program where
  | skip : Program
  | push : Bool → ℕ → Program
  | pop : ℕ → Program
  | branch : ℕ → Program → Program → Program → Program
  | seq : Program → Program → Program
  | loop : ℕ → Program → Program

/-- **States of stack programs.** A state assigns to every register $r \in \mathbb{N}$ a finite
list of booleans, its top first. -/
abbrev State := ℕ → List Bool

/-- **Semantics of stack programs.** The state transformer of a program: the empty program is the
identity; pushing $b$ on $r$ replaces $s(r)$ by $b :: s(r)$; popping $r$ removes the first entry of
$s(r)$ (if any); a branch on $r$ runs its first, second or third program according to whether
$s(r)$ is empty, starts with false or starts with true; a sequence runs its parts in order; and
the loop over $r$ with body $p$ applies the semantics of $p$ exactly $|s(r)|$ times. -/
def exec : Program → State → State
  | .skip, s => s
  | .push b r, s => update s r (b :: s r)
  | .pop r, s => update s r (s r).tail
  | .branch r p₀ p₁ p₂, s =>
      match (s r).head? with
      | none => exec p₀ s
      | some false => exec p₁ s
      | some true => exec p₂ s
  | .seq p q, s => exec q (exec p s)
  | .loop r p, s => (exec p)^[(s r).length] s

/-- **Cost of an iteration.** For a cost function $c$ and a state transformer $f$ on states, the
cost of $m$ rounds from a state $s$ is $\sum_{i < m} (c(f^i(s)) + 1)$. -/
def iterSteps (c : State → ℕ) (f : State → State) : ℕ → State → ℕ
  | 0, _ => 0
  | m + 1, s => c s + 1 + iterSteps c f m (f s)

/-- **Step count of stack programs.** The number of steps the compiled machine takes on a program
from a state $s$: one step for the empty program, a push or a pop; one step plus the branch taken
for a branch; the sum for a sequence; and for a loop over $r$ with body $p$, the $2|s(r)| + 3$
steps of its set-up and exit plus one step and the cost of the body for each round. -/
def steps : Program → State → ℕ
  | .skip, _ => 1
  | .push _ _, _ => 1
  | .pop _, _ => 1
  | .branch r p₀ p₁ p₂, s =>
      1 + match (s r).head? with
        | none => steps p₀ s
        | some false => steps p₁ s
        | some true => steps p₂ s
  | .seq p q, s => steps p s + steps q (exec p s)
  | .loop r p, s => 2 * (s r).length + 3 + iterSteps (steps p) (exec p) (s r).length s

/-- **Registers below a bound.** A program uses only registers below $m$ when every push, pop,
branch and loop in it names a register $r < m$. -/
def RegsBelow (m : ℕ) : Program → Prop
  | .skip => True
  | .push _ r => r < m
  | .pop r => r < m
  | .branch r p₀ p₁ p₂ => r < m ∧ RegsBelow m p₀ ∧ RegsBelow m p₁ ∧ RegsBelow m p₂
  | .seq p q => RegsBelow m p ∧ RegsBelow m q
  | .loop r p => r < m ∧ RegsBelow m p

/-- **Programs that never write a register.** A program never writes register $r$ when none of
its pushes and pops names $r$. -/
def NoWrite (r : ℕ) : Program → Prop
  | .skip => True
  | .push _ r' => r' ≠ r
  | .pop r' => r' ≠ r
  | .branch _ p₀ p₁ p₂ => NoWrite r p₀ ∧ NoWrite r p₁ ∧ NoWrite r p₂
  | .seq p q => NoWrite r p ∧ NoWrite r q
  | .loop _ p => NoWrite r p

/-- **Programs looping over one register.** Every loop of a program runs over register $r$. -/
def LoopsOver (r : ℕ) : Program → Prop
  | .skip => True
  | .push _ _ => True
  | .pop _ => True
  | .branch _ p₀ p₁ p₂ => LoopsOver r p₀ ∧ LoopsOver r p₁ ∧ LoopsOver r p₂
  | .seq p q => LoopsOver r p ∧ LoopsOver r q
  | .loop r' p => r' = r ∧ LoopsOver r p

/-- **Step bound of a stack program.** For a program and $n \in \mathbb{N}$: $1$ for the empty
program, a push or a pop; one more than the sum of the bounds of the three programs of a branch;
the sum of the bounds of the parts of a sequence; and $2n + 3 + n(c + 1)$ for a loop whose body
has bound $c$. -/
def stepBound : Program → ℕ → ℕ
  | .skip, _ => 1
  | .push _ _, _ => 1
  | .pop _, _ => 1
  | .branch _ p₀ p₁ p₂, n => 1 + (stepBound p₀ n + stepBound p₁ n + stepBound p₂ n)
  | .seq p q, n => stepBound p n + stepBound q n
  | .loop _ p, n => 2 * n + 3 + n * (stepBound p n + 1)

/-- **Step bound of a stack program, as a polynomial.** The polynomial with natural-number
coefficients whose value at $n$ is the step bound of the program at $n$. -/
noncomputable def stepPoly : Program → Polynomial ℕ
  | .skip => 1
  | .push _ _ => 1
  | .pop _ => 1
  | .branch _ p₀ p₁ p₂ => 1 + (stepPoly p₀ + stepPoly p₁ + stepPoly p₂)
  | .seq p q => stepPoly p + stepPoly q
  | .loop _ p => 2 * Polynomial.X + 3 + Polynomial.X * (stepPoly p + 1)

theorem eval_stepPoly (p : Program) (n : ℕ) : (stepPoly p).eval n = stepBound p n := by
  induction p with
  | skip => simp [stepPoly, stepBound]
  | push => simp [stepPoly, stepBound]
  | pop => simp [stepPoly, stepBound]
  | branch _ _ _ _ h₀ h₁ h₂ => simp [stepPoly, stepBound, h₀, h₁, h₂]
  | seq _ _ h₁ h₂ => simp [stepPoly, stepBound, h₁, h₂]
  | loop _ _ h => simp [stepPoly, stepBound, h]

theorem exec_seq (p q : Program) (s : State) : exec (.seq p q) s = exec q (exec p s) := rfl

theorem exec_loop (r : ℕ) (p : Program) (s : State) : exec (.loop r p) s =
    (exec p)^[(s r).length] s :=
  rfl

theorem exec_branch (r : ℕ) (p₀ p₁ p₂ : Program) (s : State) :
    exec (.branch r p₀ p₁ p₂) s =
      match (s r).head? with
      | none => exec p₀ s
      | some false => exec p₁ s
      | some true => exec p₂ s := rfl

theorem exec_noWrite {r : ℕ} : ∀ {p : Program}, NoWrite r p → ∀ s, exec p s r = s r
  | .skip, _, _ => rfl
  | .push _ r', h, s => by simp [exec, update_of_ne (Ne.symm h)]
  | .pop r', h, s => by simp [exec, update_of_ne (Ne.symm h)]
  | .branch r' p₀ p₁ p₂, h, s => by
      rw [exec_branch]
      rcases (s r').head? with _ | _ | _
      · exact exec_noWrite h.1 s
      · exact exec_noWrite h.2.1 s
      · exact exec_noWrite h.2.2 s
  | .seq p q, h, s => by rw [exec_seq, exec_noWrite h.2, exec_noWrite h.1]
  | .loop r' p, h, s => by
      rw [exec_loop]
      generalize (s r').length = j
      induction j generalizing s with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply, ih, exec_noWrite (p := p) h]

theorem iterSteps_le_of {c : State → ℕ} {f : State → State} {r : ℕ} {B : ℕ} {s : State}
    (hf : ∀ s', f s' r = s' r) (hc : ∀ s', s' r = s r → c s' ≤ B) :
    ∀ (j : ℕ) (s' : State), s' r = s r → iterSteps c f j s' ≤ j * (B + 1)
  | 0, _, _ => by simp [iterSteps]
  | j + 1, s', h => by
      have := iterSteps_le_of hf hc j (f s') (by rw [hf, h])
      have := hc s' h
      simp only [iterSteps, Nat.succ_mul]
      omega

theorem steps_le {r : ℕ} : ∀ {p : Program}, LoopsOver r p → NoWrite r p → ∀ s,
    steps p s ≤ stepBound p (s r).length
  | .skip, _, _, _ => le_rfl
  | .push _ _, _, _, _ => le_rfl
  | .pop _, _, _, _ => le_rfl
  | .branch r' p₀ p₁ p₂, hl, hw, s => by
      have h₀ := steps_le hl.1 hw.1 s
      have h₁ := steps_le hl.2.1 hw.2.1 s
      have h₂ := steps_le hl.2.2 hw.2.2 s
      simp only [steps, stepBound]
      rcases (s r').head? with _ | _ | _ <;> dsimp only <;> omega
  | .seq p q, hl, hw, s => by
      have h₁ := steps_le hl.1 hw.1 s
      have h₂ := steps_le hl.2 hw.2 (exec p s)
      rw [exec_noWrite hw.1] at h₂
      simp only [steps, stepBound]
      omega
  | .loop r' p, hl, hw, s => by
      obtain ⟨hr, hl⟩ := hl
      subst hr
      have := iterSteps_le_of (r := r') (f := exec p) (c := steps p)
          (B := stepBound p (s r').length)
        (fun s' => exec_noWrite (p := p) hw s')
        (fun s' h => (steps_le (p := p) hl hw s').trans_eq (by rw [h]))
        (s r').length s rfl
      simp only [steps, stepBound]
      omega

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.StackProg

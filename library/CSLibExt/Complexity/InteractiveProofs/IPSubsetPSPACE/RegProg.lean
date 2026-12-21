/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.List.Basic

/-!
# Register programs with procedures and oracle calls

A small structured language for describing space-bounded algorithms. A program acts on finitely
many registers, each holding a bitstring used as a stack (its head is the top). The commands push
and pop single bits, branch on the top bit of a register, loop while the top bit of a register
has a given value, call one of finitely many (possibly recursive) procedures, and call one of
finitely many oracles, which reads the contents of an input register and pushes its answer onto
an output register.

The semantics `Exec` is a big-step relation indexed by a bound `B` and a depth `n`: along the
execution every register has length at most `B` and the depth, the number of pending
continuations of `seq` and `whl` commands, is at most `B` (`Fits`). A register program is
later compiled to a multi-stack machine whose stacks stay below a polynomial in `B`
(`Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.mem_PSPACE_of_exec`).

## Main definitions

- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.Cmd`: commands.
- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.Fits`: states within a bound.
- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.Exec`: the bounded big-step semantics.
-/

@[expose] public section

namespace Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

open Function

/-- **Commands of register programs.** Over a type $R$ of registers, a type $J$ of oracles and a
type $P$ of procedures, a command is one of: `skip`; `push r b`, which pushes the bit $b$ onto
register $r$; `pop r`, which removes the top bit of $r$ (if any); `seq c d`, which runs $c$ and
then $d$; `ifh r cn cf ct`, which runs $c_n$, $c_f$ or $c_t$ according as $r$ is empty, has top
bit false or has top bit true; `whl r onF onT c`, which runs $c$ as long as the top bit of $r$ is
false and $\mathit{onF}$ holds, or true and $\mathit{onT}$ holds; `proc p`, which runs the body
of procedure $p$; and `call j i o`, which asks oracle $j$ about the contents of register $i$ and
pushes the answer reversed onto register $o$, so that its last bit is on top. -/
inductive Cmd (R J P : Type) where
  | skip
  | push (r : R) (b : Bool)
  | pop (r : R)
  | seq (c d : Cmd R J P)
  | ifh (r : R) (cn cf ct : Cmd R J P)
  | whl (r : R) (onF onT : Bool) (c : Cmd R J P)
  | proc (p : P)
  | call (j : J) (i o : R)
  deriving DecidableEq

variable {R J P : Type}

/-- **Register contents.** A state of a register program assigns a bitstring to each register:
`Regs R = R → List Bool`. -/
abbrev Regs (R : Type) := R → List Bool

-- **Three-way choice on an optional bit.** `pick cn cf ct none = cn`, `pick cn cf ct (some false) =
-- cf` and `pick cn cf ct (some true) = ct`.
def pick {α : Type} (cn cf ct : α) : Option Bool → α
  | none => cn
  | some false => cf
  | some true => ct

-- **Loop condition.** `loopOn onF onT none = false`, `loopOn onF onT (some false) = onF` and
-- `loopOn onF onT (some true) = onT`.
def loopOn (onF onT : Bool) : Option Bool → Bool := pick false onF onT

-- **Subcommands.** The list of subcommands of a command, the command itself first:
-- $\mathrm{subs}(c) = c :: (\mathrm{subs}(c_1) \mathbin{+\!\!+} \dots \mathbin{+\!\!+}
-- \mathrm{subs}(c_m))$ for the immediate subcommands $c_1, \dots, c_m$ of $c$.
def Cmd.subs : Cmd R J P → List (Cmd R J P)
  | .seq c d => .seq c d :: (c.subs ++ d.subs)
  | .ifh r cn cf ct => .ifh r cn cf ct :: (cn.subs ++ cf.subs ++ ct.subs)
  | .whl r onF onT c => .whl r onF onT c :: c.subs
  | c => [c]

-- **A command is among its sub-commands.** Every command $c$ lies in `c.subs`.
theorem Cmd.mem_subs_self (c : Cmd R J P) : c ∈ c.subs := by
  cases c <;> simp [Cmd.subs]

-- **Sub-commands are transitive.** If $d$ is a sub-command of $c$ and $e$ a sub-command of $d$,
-- then $e$ is a sub-command of $c$.
theorem Cmd.subs_trans {c d e : Cmd R J P} (hd : d ∈ c.subs) (he : e ∈ d.subs) : e ∈ c.subs := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [Cmd.subs, List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | hd | hd
    · exact he
    · simp only [Cmd.subs, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl (ih₁ hd))
    · simp only [Cmd.subs, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr (ih₂ hd))
  | ifh r c₁ c₂ c₃ ih₁ ih₂ ih₃ =>
    simp only [Cmd.subs, List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | (hd | hd) | hd
    · exact he
    · simp only [Cmd.subs, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl (Or.inl (ih₁ hd)))
    · simp only [Cmd.subs, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl (Or.inr (ih₂ hd)))
    · simp only [Cmd.subs, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr (ih₃ hd))
  | whl r onF onT c ih =>
    simp only [Cmd.subs, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact he
    · simp only [Cmd.subs, List.mem_cons]; exact Or.inr (ih hd)
  | skip => simp only [Cmd.subs, List.mem_singleton] at hd; subst hd; exact he
  | push r b => simp only [Cmd.subs, List.mem_singleton] at hd; subst hd; exact he
  | pop r => simp only [Cmd.subs, List.mem_singleton] at hd; subst hd; exact he
  | proc p => simp only [Cmd.subs, List.mem_singleton] at hd; subst hd; exact he
  | call j i o => simp only [Cmd.subs, List.mem_singleton] at hd; subst hd; exact he

/-- **States within a bound.** `Fits B n s` says that the depth $n$ and the length of every
register of $s$ are at most $B$: $n \le B$ and $|s(r)| \le B$ for every register $r$. -/
def Fits (B n : ℕ) (s : Regs R) : Prop := n ≤ B ∧ ∀ r, (s r).length ≤ B

-- **Smaller depths fit.** If `Fits B n s` and $m \le n$, then `Fits B m s`.
theorem Fits.mono {B n m : ℕ} {s : Regs R} (h : Fits B n s) (hm : m ≤ n) : Fits B m s :=
  ⟨Nat.le_trans hm h.1, h.2⟩

variable [DecidableEq R]

variable (body : P → Cmd R J P) (Ret : J → List Bool → List Bool → Prop) (B : ℕ)

/-- **Bounded big-step semantics.** For procedure bodies `body`, an oracle relation `Ret` (where
`Ret j w o` says that oracle $j$ answers $o$ on $w$) and a bound $B$, `Exec n c s s'` says that
the command $c$, run at depth $n$ from register contents $s$, terminates with contents $s'$, and
that every state $u$ reached at a depth $m$ along the way satisfies `Fits B m u`.
Its rules are the usual big-step rules: `seq c d` runs $c$ at depth $n + 1$ and then $d$ at depth
$n$; a `whl` loop whose condition holds runs its body at depth $n + 1$ and then the loop again at
depth $n$; `push`, `pop`, `skip` and a failing loop condition act directly; `ifh` runs the chosen
branch; `proc p` runs `body p`; and `call j i o` pushes $o_{\mathrm{out}}$ reversed onto
register $o$ for any answer $o_{\mathrm{out}}$ with `Ret j (s i) o_out`. -/
inductive Exec : ℕ → Cmd R J P → Regs R → Regs R → Prop
  | skip {n : ℕ} {s : Regs R} : Fits B n s → Exec n .skip s s
  | push {n : ℕ} {s : Regs R} {r : R} {b : Bool} :
      Fits B n (update s r (b :: s r)) → Exec n (.push r b) s (update s r (b :: s r))
  | pop {n : ℕ} {s : Regs R} {r : R} :
      Fits B n s → Exec n (.pop r) s (update s r (s r).tail)
  | seq {n : ℕ} {s₁ s₂ s₃ : Regs R} {c d : Cmd R J P} :
      Exec (n + 1) c s₁ s₂ → Exec n d s₂ s₃ → Exec n (.seq c d) s₁ s₃
  | ifh {n : ℕ} {s s' : Regs R} {r : R} {cn cf ct : Cmd R J P} :
      Exec n (pick cn cf ct (s r).head?) s s' → Exec n (.ifh r cn cf ct) s s'
  | whlT {n : ℕ} {s₁ s₂ s₃ : Regs R} {r : R} {onF onT : Bool} {c : Cmd R J P} :
      loopOn onF onT (s₁ r).head? = true → Exec (n + 1) c s₁ s₂ →
        Exec n (.whl r onF onT c) s₂ s₃ → Exec n (.whl r onF onT c) s₁ s₃
  | whlF {n : ℕ} {s : Regs R} {r : R} {onF onT : Bool} {c : Cmd R J P} :
      loopOn onF onT (s r).head? = false → Fits B n s → Exec n (.whl r onF onT c) s s
  | proc {n : ℕ} {s s' : Regs R} {p : P} : Exec n (body p) s s' → Exec n (.proc p) s s'
  | call {n : ℕ} {s : Regs R} {j : J} {i o : R} {out : List Bool} :
      Ret j (s i) out → Fits B n (update s o (out.reverse ++ s o)) →
        Exec n (.call j i o) s (update s o (out.reverse ++ s o))

variable {body Ret B}

-- **Runs start within the bound.** If `Exec body Ret B n c s s'`, then `Fits B n s`.
theorem Exec.fits_start {n : ℕ} {c : Cmd R J P} {s s' : Regs R} (h : Exec body Ret B n c s s') :
    Fits B n s := by
  induction h with
  | skip h => exact h
  | @push n s r b h =>
    refine ⟨h.1, fun r' => ?_⟩
    have := h.2 r'
    by_cases hr : r' = r
    · subst hr; simp at this; omega
    · rwa [update_of_ne hr] at this
  | pop h => exact h
  | seq _ _ ih _ => exact ih.mono (by omega)
  | ifh _ ih => exact ih
  | whlT _ _ _ ih _ => exact ih.mono (by omega)
  | whlF _ h => exact h
  | proc _ ih => exact ih
  | @call n s j i o out _ h =>
    refine ⟨h.1, fun r' => ?_⟩
    have := h.2 r'
    by_cases hr : r' = o
    · subst hr; simp at this; omega
    · rwa [update_of_ne hr] at this

-- **Runs end within the bound.** If `Exec body Ret B n c s s'`, then `Fits B n s'`.
theorem Exec.fits_end {n : ℕ} {c : Cmd R J P} {s s' : Regs R} (h : Exec body Ret B n c s s') :
    Fits B n s' := by
  induction h with
  | skip h => exact h
  | push h => exact h
  | @pop n s r h =>
    refine ⟨h.1, fun r' => ?_⟩
    by_cases hr : r' = r
    · subst hr; simp only [update_self, List.length_tail]; have := h.2 r'; omega
    · rw [update_of_ne hr]; exact h.2 r'
  | seq _ _ _ ih => exact ih
  | ifh _ ih => exact ih
  | whlT _ _ _ _ ih => exact ih
  | whlF _ h => exact h
  | proc _ ih => exact ih
  | call _ h => exact h

end Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

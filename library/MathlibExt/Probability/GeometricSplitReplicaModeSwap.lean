/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A shared split clock and persistent replica modes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan describes a walk through its step operator. Geometric
splitting and normalized replica-mode records with private calibrations are introduced here.
-/

@[expose] public section
namespace MathlibExt.Probability.GeometricSplitReplicaModeSwap

/-- **Replica overlap while a common split clock is still running.** Let $r\in[0,1]$.
The replicas start together. On each tick, conditional on still being together, they stay
together with probability $r$ and otherwise split before that tick’s mode update.
Through tick $n$ the replicas have not split with probability $r^n$. After separation the
mode propagates by $t$ per tick. The update retains $t$ times the old overlap
and restores $(1-t)r^{n+1}$ for copies still together. Every measurement mode
can have its own affine detector and its own post-split persistence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan describes stochastic walk transitions. The geometric
split clock and this replica-mode overlap are defined here. -/
def mode (r t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => t*mode r t n+(1-t)*r^(n+1)

private theorem recur (r t : ℝ) (n : ℕ) :
    mode r t (n+2)=(r+t)*mode r t (n+1)-r*t*mode r t n := by
  simp only [mode,pow_succ]; ring

private theorem symmetric (r t : ℝ) (n : ℕ) : mode r t n=mode t r n := by
  have pair k : mode r t k=mode t r k ∧ mode r t (k+1)=mode t r (k+1) := by
    induction k with
    | zero => exact ⟨rfl,by simp [mode]; ring⟩
    | succ k ih =>
      refine ⟨ih.2,?_⟩; rw [recur,recur,ih.1,ih.2]; ring
  exact (pair n).1

/-- **Reads at ticks 0, 1, 2, 3 classify even infinite-horizon aliases of a common split clock.**
For positive interior clock probabilities, and nonzero private gains and live
modes ($t_i\ne1$), each trace at ticks 0, 1, 2, 3 fixes the unordered clock/mode pair.
A rival either agrees everywhere or interchanges the common clock with a single
homogeneous post-split persistence on the entire bank. In either case gains
and backgrounds are identified, and the two models agree at every tick.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan analyzes the evolution of a walk. This root-label
ambiguity concerns a replicated walk with a geometric split and private mode scales. -/
theorem classify {I : Type*} (r R : ℝ) (t T g G f F : I → ℝ)
    (clock : r ∈ Set.Ioo (0 : ℝ) 1 ∧ R ∈ Set.Ioo (0 : ℝ) 1)
    (live : ∀ i, g i ≠ 0 ∧ t i ≠ 1) :
    let matchAt := fun n ↦ ∀ i,f i+g i*mode r (t i) n=F i+G i*mode R (T i) n
    let params := f=F ∧ g=G ∧ ((r=R ∧ t=T) ∨ (∀ i,t i=R) ∧ ∀ i,T i=r)
    ((∀ n≤3,matchAt n) ↔ params) ∧ (params ↔ ∀ n,matchAt n) := by
  intro matchAt params
  have global (p : params) n : matchAt n := by
    obtain ⟨rfl,rfl,⟨rfl,rfl⟩|⟨a,b⟩⟩ := p
    · intro; rfl
    · intro i; rw [a,b,symmetric]
  have localFit (obs : ∀ n≤3,matchAt n) i : f i=F i ∧ g i=G i ∧
      ((r=R ∧ t i=T i) ∨ (r=T i ∧ t i=R)) := by
    have a := obs 0 (by decide) i; have b := obs 1 (by decide) i
    have c := obs 2 (by decide) i; have d := obs 3 (by decide) i
    dsimp only [mode,pow_succ,pow_zero] at a b c d
    let v := g i*(1-r)*(1-t i); let V := G i*(1-R)*(1-T i)
    have nz : v≠0 := mul_ne_zero (mul_ne_zero (live i).1 (sub_pos.mpr clock.1.2).ne')
        (sub_ne_zero.mpr (Ne.symm (live i).2))
    have eq : v=V := by dsimp only [v,V]; linear_combination a-b
    have sum : r+t i=R+T i := by
      apply mul_right_cancel₀ nz; dsimp only [v,V] at eq ⊢; linear_combination b-c-(R+T i)*eq
    have prod : r*t i=R*T i := by
      apply mul_right_cancel₀ nz; dsimp only [v,V] at eq ⊢
      linear_combination d-c+g i*(1-r)*(1-t i)*(r+t i+R+T i)*sum+(R^2+R*T i+(T i)^2)*eq
    have root : (r-R)*(r-T i)=0 := by linear_combination r*sum-prod
    have cases : (r=R ∧ t i=T i) ∨ (r=T i ∧ t i=R) := by
      rcases mul_eq_zero.mp root with e|e
      · exact .inl ⟨sub_eq_zero.mp e,by linarith only [e,sum]⟩
      · exact .inr ⟨sub_eq_zero.mp e,by linarith only [e,sum]⟩
    have gain : g i=G i := by
      apply mul_right_cancel₀ (mul_ne_zero (sub_pos.mpr clock.1.2).ne'
        (sub_ne_zero.mpr (Ne.symm (live i).2)))
      dsimp only [v,V] at eq
      rcases cases with ⟨e,h⟩|⟨e,h⟩ <;> rw [←e,←h] at eq <;> linear_combination eq
    exact ⟨by linarith only [a,gain],gain,cases⟩
  have finite (obs : ∀ n≤3,matchAt n) : params := by
    have e := localFit obs; refine ⟨funext fun i ↦ (e i).1,funext fun i ↦ (e i).2.1,?_⟩
    by_cases z : r=R
    · left; exact ⟨z,funext fun i ↦ by rcases (e i).2.2 with k|k <;> grind⟩
    · right; have sw i := ((e i).2.2).resolve_left (fun h ↦ z h.1)
      exact ⟨fun i ↦ (sw i).2,fun i ↦ (sw i).1.symm⟩
  exact ⟨⟨finite,fun h n _ ↦ global h n⟩,⟨global,fun h ↦ finite (fun n _ ↦ h n)⟩⟩

end MathlibExt.Probability.GeometricSplitReplicaModeSwap

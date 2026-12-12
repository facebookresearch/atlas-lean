/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Two-anchor redirection of a hidden midpoint

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan composes finite walk distributions. The
two-anchor intervention is defined here. Reconstruction and uniqueness for data generated
by the model are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedMidpointRedirectCalibration
open Finset
variable {I J : Type*} [Fintype I]

/-- **Endpoint mass when one midpoint uses an anchor's continuation.** Choose the
midpoint with weights $p$, then the endpoint by its row of $K$. Redirecting visits at $i$
to row $a$ does not discard any runs or change the other midpoint choices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan propagates a finite distribution through a
walk matrix. The single-row intervention is defined here. -/
noncomputable def redirect (p : I → ℝ) (K : I → J → ℝ) (a i : I) (j : J) :=
  (∑ k, p k * K k j) + p i * (K a j - K i j)

/-- **Two different anchor rows recover every hidden midpoint and continuation.**
Use a strictly positive normalized midpoint law and an endpoint coordinate where the two
anchor rows differ. Only the redirected readings from the same starting population are
required. One self-redirection supplies the baseline, the sum of anchor contrasts supplies
the missing normalization, and each continuation is reconstructed even for singular tables.
Any other positive normalized fit to these two experiments must give the same parameters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan composes finite transition laws. The paired
redirection formulas and uniqueness at one starting law are proved here. -/
theorem recover (p : I → ℝ) (K : I → J → ℝ) (a b : I) (t : J)
    (pos : ∀ i, 0 < p i) (norm : (∑ i, p i) = 1) (different : K a t ≠ K b t) :
    let A := redirect p K a; let B := redirect p K b; let m := A a
    let d := fun i ↦ A i t - B i t; let v := fun i ↦ d i / (∑ k, d k)
    let h := fun j ↦ (∑ k, A k j) - ((Fintype.card I : ℝ) - 1) * m j
    let R := fun i j ↦ h j - (A i j - m j) / v i
    v=p ∧ R=K ∧ ∀ q L,(∀ i,0 < q i) → (∑ i,q i)=1 →
      redirect q L a=A → redirect q L b=B → q=p ∧ L=K := by
  intro A B m d v h R
  have unique (q : I → ℝ) (L : I → J → ℝ) (pq : ∀ i,0 < q i) (nq : (∑ i,q i)=1)
      (u : redirect q L a=A) (y : redirect q L b=B) (nz : (∑ k,d k)≠0) : v=q ∧ R=L := by
    have base j : m j=∑ i,q i*L i j := by dsimp only [m]; rw [← u]; simp [redirect]
    have line i j : A i j=m j+q i*(L a j-L i j) := by rw [base,← u]; rfl
    have diff i : d i=q i*(L a t-L b t) := by dsimp only [d]; rw [← u,← y]; dsimp [redirect]; ring
    have sum : (∑ k,d k)=L a t-L b t := by simp_rw [diff,← sum_mul,nq,one_mul]
    have vq : v=q := by funext i; dsimp only [v]; rw [diff,sum,mul_div_cancel_right₀ _ (sum ▸ nz)]
    have anchor j : h j=L a j := by
      dsimp only [h]; simp_rw [line,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,nq,one_mul,
        sum_const,card_univ,nsmul_eq_mul,← base]; ring
    refine ⟨vq,?_⟩; funext i j; dsimp only [R]; rw [vq,anchor,line,add_sub_cancel_left]
    rw [mul_div_cancel_left₀ _ (pq i).ne']; ring
  have diff i : d i=p i*(K a t-K b t) := by dsimp [d,A,B,redirect]; ring
  have nz : (∑ k,d k)≠0 := by simp_rw [diff,← sum_mul,norm,one_mul]; exact sub_ne_zero.mpr different
  obtain ⟨vp,rk⟩ := unique p K pos norm rfl rfl nz
  refine ⟨vp,rk,?_⟩; intro q L pq nq u y; obtain ⟨vq,rl⟩ := unique q L pq nq u y nz
  exact ⟨vq.symm.trans vp,rl.symm.trans rk⟩

end MathlibExt.Probability.PairedMidpointRedirectCalibration

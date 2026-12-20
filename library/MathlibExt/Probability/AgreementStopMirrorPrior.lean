/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Mirror balance from consecutive-agreement stopping depths

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetition for decision error. The
finite tests of orientation balance under a shared latent bias are local.
-/

@[expose] public section

namespace MathlibExt.Probability.AgreementStopMirrorPrior

/-- **Mass of a first consecutive agreement of a specified sign at two stop parities.**
For independent bits of one fixed success probability $p$, the entry for an even stop
at $2k+2$ with final bit one is $p^2[p(1-p)]^k$. For an odd stop at $2k+3$ it is
$p[p(1-p)]^{k+1}$. Substituting $1-p$ gives the masses for a zero. These are joint
masses, not conditional winning chances.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses repetitions using independent bits. The
parity-indexed local readout is defined here. -/
def joint (odd : Bool) (k : ℕ) (p : ℝ) : ℝ :=
  if odd then p*(p*(1-p))^(k+1) else p^2*(p*(1-p))^k

open Finset

private theorem separate {n : ℕ} (s v : Fin n → ℝ) (inj : Function.Injective s)
    (zero : ∀ k : Fin n, ∑ i,v i*s i^k.val = 0) : ∀ i,v i = 0 := by
  classical
  have unit : IsUnit (Matrix.vandermonde s) := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.mpr inj))
  have eq : Matrix.vecMul v (Matrix.vandermonde s) = 0 := by
    funext k; simpa [Matrix.vecMul,dotProduct,Matrix.vandermonde_apply] using zero k
  have all : v = 0 := Matrix.vecMul_injective_of_isUnit unit (eq.trans (Matrix.zero_vecMul _).symm)
  exact fun i ↦ congrFun all i


/-- **Flat odd-stop winner shares give a strict trend at every even stop.**
Take $n≥2$ distinct low rates strictly between zero and one half, each paired with
its complementary rate. The two orientation masses per band are nonnegative with
positive sum. Suppose the winner-one share is the same $c$ at the first $n$ odd stop
times $3,5,\ldots,2n+1$. At successive even stop times, the share strictly increases
if $c>1/2$ and strictly decreases if $c<1/2$. The difference is cross-multiplied by
the two total stop masses. Equality at any two successive even stops occurs precisely
when all latent bands have equal masses on their two orientations, and then $c=1/2$.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetitions. The trend on the other
stop parity and its mirror exception are proved here. -/
theorem drift {n : ℕ} (hn : 2 ≤ n) (x l h : Fin n → ℝ) (inj : Function.Injective x)
    (band : ∀ i, x i ∈ Set.Ioo 0 (1 / 2)) (pos : ∀ i, 0 ≤ l i ∧ 0 ≤ h i ∧ 0 < l i + h i)
    (c : ℝ) :
    let one := fun b k ↦ ∑ i, (l i*joint b k (x i)+h i*joint b k (1-x i))
    let off := fun b k ↦ ∑ i, (h i*joint b k (x i)+l i*joint b k (1-x i))
    (∀ k : Fin n, one true k.val = c * (one true k.val + off true k.val)) →
      ∀ k : ℕ,
        let Δ := one false (k+1)*(one false k + off false k) -
          one false k*(one false (k+1) + off false (k+1))
        (0 < Δ ↔ 1/2 < c) ∧ (Δ < 0 ↔ c < 1/2) ∧ (Δ=0 ↔ c=1/2 ∧ ∀ i,l i=h i) := by
  classical
  dsimp only; intro odd
  let s := fun i ↦ x i*(1-x i)
  let m := fun i ↦ l i*x i+h i*(1-x i)
  let w := fun i ↦ l i+h i
  have sp (i) : 0 < s i := mul_pos (band i).1 (by linarith [(band i).2])
  have uniq : Function.Injective s := by
    intro i j eq; apply inj
    have prod : (x i-x j)*(1-x i-x j)=0 := by dsimp [s] at eq; nlinarith only [eq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (ne_of_gt (by linarith [(band
        i).2,(band j).2])))
  have minor (i : Fin n) (k : ℕ) :
      (m i-c*w i)*s i*s i^k = (l i*joint true k (x i)+h i*joint true k (1-x i)) -
        c*((l i*joint true k (x i)+h i*joint true k (1-x i)) +
          (h i*joint true k (x i)+l i*joint true k (1-x i))) := by
    dsimp [joint,m,s,w]; simp only [sub_sub_cancel, mul_comm (1-x i) (x i),pow_succ]; ring
  have moments (k : Fin n) : ∑ i,((m i-c*w i)*s i)*s i^k.val = 0 := by
    simp only [minor,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    have z := odd k; simp only [Finset.sum_add_distrib] at z; linarith only [z]
  have recover := separate s (fun i ↦ (m i-c*w i)*s i) uniq moments
  have mi (i) : m i=c*w i := sub_eq_zero.mp ((mul_eq_zero.mp (recover i)).resolve_right (sp i).ne')
  intro k
  let W := fun i ↦ w i * s i^k
  let A := ∑ i,W i; let B := ∑ i,W i*s i; let C := ∑ i,W i*s i^2
  let hum := fun j ↦ ∑ i,(l i*joint false j (x i)+h i*joint false j (1-x i))
  let off := fun j ↦ ∑ i,(h i*joint false j (x i)+l i*joint false j (1-x i))
  have formula (i : Fin n) (t : ℕ) : (l i*joint false t (x i)+h i*joint false t (1-x i)) =
      c*(w i*s i^t) - (w i*s i^t)*s i := by
    have e := mi i; dsimp [m,w] at e; dsimp only [joint, Bool.false_eq_true,ite_false]
    simp only [sub_sub_cancel,mul_comm (1-x i) (x i)]
    dsimp [w,s]
    linear_combination ((x i*(1-x i))^t)*e
  have both (i : Fin n) (t : ℕ) : (l i*joint false t (x i)+h i*joint false t (1-x i)) +
      (h i*joint false t (x i)+l i*joint false t (1-x i)) = (w i*s i^t)-2*((w i*s i^t)*s i) := by
    dsimp [joint,w,s]; simp only [sub_sub_cancel,mul_comm (1-x i) (x i)]; ring
  have one0 : hum k = c*A-B := by
    dsimp only [hum,A,B,W]
    simp only [formula,sum_sub_distrib,← mul_sum]
  have one1 : hum (k+1) = c*B-C := by
    dsimp only [hum,B,C,W]
    simp only [formula,sum_sub_distrib,← mul_sum,pow_succ,mul_assoc]
    ring_nf
  have total0 : hum k+off k=A-2*B := by
    dsimp only [hum,off,A,B,W]; rw [← sum_add_distrib]; simp only [both,sum_sub_distrib,← mul_sum]
  have total1 : hum (k+1)+off (k+1)=B-2*C := by
    dsimp only [hum,off,B,C,W]
    rw [← sum_add_distrib]
    simp only [both,sum_sub_distrib,← mul_sum,pow_succ,mul_assoc]
    ring_nf
  let diff := hum (k+1)*(hum k+off k)-hum k*(hum (k+1)+off (k+1))
  have identity : diff=(2*c-1)*(A*C-B^2) := by dsimp [diff]; rw [total0,total1,one0,one1]; ring
  let i : Fin n := ⟨0,by omega⟩; let j : Fin n := ⟨1,by omega⟩
  have pi (i : Fin n) : 0<W i := mul_pos (pos i).2.2 (pow_pos (sp i) k)
  have ap : 0<A := sum_pos' (fun i _ ↦ (pi i).le) ⟨i,mem_univ _,pi i⟩
  have ne : i ≠ j := by
    intro e; have v := congrArg Fin.val e; simp [i,j] at v
  have sep : s i ≠ s j := fun e ↦ ne (uniq e)
  have notflat : ∃ t, s t ≠ B/A := by by_contra! no; exact sep ((no i).trans (no j).symm)
  obtain ⟨v,hv⟩ := notflat
  have evar : ∑ t,W t*(s t-B/A)^2 = C - 2*(B/A)*B + (B/A)^2*A := by
    calc
      _ = ∑ t,((W t*s t^2)-2*(B/A)*(W t*s t)+(B/A)^2*W t) := by
        apply sum_congr rfl; intro _ _; ring
      _ = _ := by simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,A,B,C]
  have positive : 0 < ∑ t,W t*(s t-B/A)^2 := sum_pos'
    (fun t _ ↦ mul_nonneg (pi t).le (sq_nonneg _))
    ⟨v,mem_univ _,mul_pos (pi v) (sq_pos_of_ne_zero (sub_ne_zero.mpr hv))⟩
  rw [evar] at positive
  have strict : 0<A*C-B^2 := by
    have z := mul_pos ap positive; field_simp [ap.ne'] at z; nlinarith only [z]
  change (0 < diff ↔ _) ∧ (diff < 0 ↔ _) ∧ (diff=0 ↔ _)
  rw [identity]; refine ⟨?_,?_,?_⟩
  · rw [mul_pos_iff_of_pos_right strict]; constructor <;> intro h <;> linarith
  · constructor
    · intro h; by_contra! no
      exact h.not_ge (mul_nonneg (by linarith) strict.le)
    · intro h; exact mul_neg_of_neg_of_pos (by linarith) strict
  · constructor
    · intro e; have v := (mul_eq_zero.mp e).resolve_right strict.ne'
      have ce : c=1/2 := by linarith
      refine ⟨ce,fun i ↦ ?_⟩; have z := mi i; dsimp [m,w] at z; rw [ce] at z
      have prod : (l i-h i)*(x i-1/2)=0 := by linarith only [z]
      exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr (band i).2.ne))
    · rintro ⟨e,_⟩; rw [e]; ring

end MathlibExt.Probability.AgreementStopMirrorPrior

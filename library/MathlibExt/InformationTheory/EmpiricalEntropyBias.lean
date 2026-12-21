/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset ProbabilityTheory

/-- **Finite-sample downward bias of the empirical Shannon entropy.**
Draw $n>0$ independent samples from a law $p$ on its finite support of size $k$. Write $u$
for the histogram divided by $n$ and $H(u)=-\sum_i u_i\log u_i$, taking zero terms as zero.
Then $H(p)-E H(u)=E D(u\Vert p)$, with divergence in nats. In particular the plug-in entropy
underestimates on average, and its downward bias is at most $\log(1+(k-1)/n)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.9, Corollary 7.18, (7.58), and discussion after Remark 7.9, pp. 137–138.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem empirical_entropy_bias {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    (p : X → ℝ) (hp : ∀ i, 0 < p i) (pn : ∑ i, p i = 1) {n : ℕ} (hn : 0 < n) :
    let H := fun a : X → ℝ => -(∑ i, a i*log (a i))
    let D := fun a : X → ℝ => ∑ i, a i*log (a i/p i)
    let u := fun (x : X → ℕ) i => (x i:ℝ)/n
    let E := fun f : (X → ℕ) → ℝ => ∑ x ∈ piAntidiag univ n, multinomialReal n p x*f x
    H p - E (fun x => H (u x)) = E (fun x => D (u x)) ∧
      0 ≤ H p - E (fun x => H (u x)) ∧ H p - E (fun x => H (u x)) ≤
        log (1+((Fintype.card X : ℝ)-1)/n) := by
  intro H D u E
  let W := multinomialReal n p; let S : Finset (X → ℕ) := piAntidiag univ n
  let B := 1+((Fintype.card X : ℝ)-1)/n
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have B0 : 0 < B := by
    have k : 1 ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (sub_nonneg.mpr k) n0.le)
  have w0 x : 0 ≤ W x := multinomialReal_nonneg (fun i => (hp i).le) _
  have u0 x i : 0 ≤ u x i := div_nonneg (Nat.cast_nonneg _) n0.le
  have un x (hx : x ∈ S) : ∑ i, u x i = 1 := by
    dsimp only [u]; rw [← sum_div,← Nat.cast_sum,(mem_piAntidiag.mp hx).1,div_self n0.ne']
  have wn : ∑ x ∈ S, W x = 1 := sum_multinomialReal pn
  have m1 i : ∑ x ∈ S, W x*u x i = p i := by
    dsimp only [u]; simp_rw [mul_div_assoc',mul_comm (W _) _,← sum_div]
    rw [sum_mul_multinomialReal pn (fun i => (hp i).le),mul_div_cancel_left₀ _ n0.ne']
  have split x i : u x i*log (u x i/p i) = u x i*log (u x i)-u x i*log (p i) := by
    by_cases z : u x i=0
    · simp [z]
    · rw [log_div z (hp i).ne']; ring
  have cross : (∑ x ∈ S, W x*∑ i, u x i*log (p i)) = ∑ i, p i*log (p i) := by
    simp_rw [mul_sum,← mul_assoc]; rw [sum_comm]; simp_rw [← sum_mul,m1]
  have bias : H p-E (fun x => H (u x)) = E (fun x => D (u x)) := by
    dsimp only [E,H,D]
    simp_rw [split,sum_sub_distrib,mul_sub,sum_sub_distrib,mul_neg,sum_neg_distrib]
    change -_ - -_ = _-∑ x ∈ S, W x*∑ i, u x i*log (p i); rw [cross]; ring
  rw [bias]; refine ⟨rfl,?_,?_⟩
  · apply sum_nonneg; intro x hx; apply mul_nonneg (w0 x); dsimp only [D]
    have e i : p i*klFun (u x i/p i)=u x i*log (u x i/p i)-u x i+p i := by
      dsimp [klFun]; field_simp [(hp i).ne']; ring
    have z := sum_nonneg (s := univ) fun i _ =>
      mul_nonneg (hp i).le (klFun_nonneg (div_nonneg (u0 x i) (hp i).le))
    simp_rw [e,sum_add_distrib,sum_sub_distrib,un x hx,pn] at z; linarith
  · have moment i : (∑ x ∈ S, W x*(u x i)^2/p i) = p i+(1-p i)/n := by
      have e x : W x*(u x i)^2/p i =
          (((x i:ℝ)-n*p i)^2*W x)/(n^2*p i)+2*(W x*u x i)-p i*W x := by
        dsimp [u]; field_simp [n0.ne',(hp i).ne']; ring
      simp_rw [e,sum_sub_distrib,sum_add_distrib,← sum_div,← mul_sum,m1,wn,mul_one]
      have var := sum_covariance_multinomialReal (N := n) pn (fun i => (hp i).le) i i
      simp only [ite_true,← sq] at var; rw [var]; field_simp [n0.ne',(hp i).ne']; ring
    have allmom : (∑ x ∈ S, W x*∑ i, (u x i)^2/p i) = B := by
      simp_rw [mul_sum,mul_div_assoc']; rw [sum_comm]
      simp_rw [moment,sum_add_distrib,← sum_div,sum_sub_distrib,pn]; simp [B]
    have row x (hx : x ∈ S) : D (u x) ≤ log B+(∑ i, (u x i)^2/p i)/B-1 := by
      have cap i : u x i*log (u x i/p i) ≤ u x i*log B+((u x i)^2/p i)/B-u x i := by
        rcases (u0 x i).eq_or_lt with h|h
        · simp [← h]
        · have a := log_le_sub_one_of_pos (div_pos (div_pos h (hp i)) B0)
          rw [log_div (div_pos h (hp i)).ne' B0.ne'] at a
          have z := mul_le_mul_of_nonneg_left a h.le; rw [mul_sub,mul_sub,mul_one] at z
          rw [sq,mul_div_assoc,mul_div_assoc]; linarith
      have z := sum_le_sum (s := univ) fun i _ => cap i
      simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_div,un x hx,one_mul] at z; exact z
    have z := sum_le_sum (s := S) fun x hx => mul_le_mul_of_nonneg_left (row x hx) (w0 x)
    simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,← sum_mul,mul_div_assoc',
      ← sum_div,allmom,wn,one_mul,div_self B0.ne'] at z
    change (∑ x ∈ S, W x*D (u x)) ≤ log B; linarith

end InformationTheory

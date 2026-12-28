/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Nested outer histories of repeated independent trials

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetition in decision-error reduction.
The compatibility theorem for unidentified inner mechanisms is local.
-/

@[expose] public section

namespace MathlibExt.Probability.RepetitionHistoryPrefix
open Polynomial

/-- **Reliability polynomial of a repetition history with an unknown inner mechanism.**
Read the list from the outermost stage inwards. A false stage requires all $2u+3$
independent runs of its input mechanism to succeed; a true stage needs at least one
success out of $2v+3$ independent runs. The empty list returns the supplied inner
success polynomial itself. Runs at different children of a common stage are independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetitions for decision error. This
mixed-stage reliability model is defined here. -/
noncomputable def response (u v : ℕ) : List Bool → ℝ[X] → ℝ[X]
  | [], p => p
  | false::w, p => (response u v w p)^(2*u+3)
  | true::w, p => 1-(1-response u v w p)^(2*v+3)

private def good (p : ℝ[X]) := 0<p.natDegree ∧ ∀ x∈Set.Icc (0:ℝ) 1,p.eval x∈Set.Icc 0 1
private theorem degflip (p : ℝ[X]) : (1-p).natDegree=p.natDegree := by
  rw [←natDegree_neg,neg_sub]; exact natDegree_sub_C (a := 1)
private theorem stays (u v) (s : List Bool) (p : ℝ[X]) (ok : good p) : good (response u v s p) := by
  induction s with
  | nil => exact ok
  | cons b s ih =>
    cases b
    · refine ⟨?_,?_⟩
      · rw [response,natDegree_pow]; exact Nat.mul_pos (by omega) ih.1
      · intro x hx
        rw [response,eval_pow]
        exact ⟨pow_nonneg (ih.2 x hx).1 _,pow_le_one₀ (ih.2 x hx).1 (ih.2 x hx).2⟩
    · refine ⟨?_,?_⟩
      · rw [response,degflip,natDegree_pow,degflip]; exact Nat.mul_pos (by omega) ih.1
      · intro x hx; simp only [response,eval_sub,eval_one,eval_pow]
        have a := ih.2 x hx; have b := pow_nonneg (sub_nonneg.mpr a.2) (2*v+3)
        have c := pow_le_one₀ (sub_nonneg.mpr a.2) (show 1-(response u v s p).eval x≤1 by
            linarith only [a.1]) (n := 2*v+3)
        exact ⟨by linarith,by linarith⟩

private theorem clash (f g : ℝ[X]) (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) (m n : ℕ) :
    f^(m+2)+g^(n+2)≠1 := by
  intro eq
  have cop : IsCoprime f g := ⟨f^(m+1),g^(n+1),by simpa only [←pow_succ] using eq⟩
  have ea : m+2-1=m+1 := by omega
  have eb : n+2-1=n+1 := by omega
  have der := congrArg derivative eq
  simp only [derivative_add,derivative_pow,derivative_one,ea,eb] at der
  let d := derivative (f^(m+2))
  have df : f^(m+1) ∣ d := by use C ((m+2:ℕ):ℝ)*derivative f; simp only [d,derivative_pow,ea]; ring
  have dg : g^(n+1) ∣ d := by
    use -C ((n+2:ℕ):ℝ)*derivative g
    dsimp only [d]; rw [derivative_pow,ea]; linear_combination der
  have dd : 0<(f^(m+2)).natDegree := by rw [natDegree_pow]; exact Nat.mul_pos (by omega) hf
  have nz : d≠0 := fun h ↦ dd.ne' (derivative_eq_zero.mp h)
  have nt := natDegree_le_of_dvd (cop.pow.mul_dvd df dg) nz
  have fn : f≠0 := fun h ↦ by simp [h] at hf
  have gn : g≠0 := fun h ↦ by simp [h] at hg
  rw [natDegree_mul (pow_ne_zero _ fn) (pow_ne_zero _ gn),natDegree_pow,natDegree_pow] at nt
  have cmp := natDegree_derivative_lt dd.ne'; change d.natDegree<_ at cmp; rw [natDegree_pow] at cmp
  have form : f^(m+2)=1-g^(n+2) := by linear_combination eq
  have same := congrArg natDegree form; rw [degflip,natDegree_pow,natDegree_pow] at same
  nlinarith only [nt,cmp,same,Nat.zero_le (m*f.natDegree),Nat.zero_le (n*g.natDegree)]

private theorem cancel (k : ℕ) {f g : ℝ[X]} (eq : f ^ (2 * k + 3) = g ^ (2 * k + 3)) : f = g := by
  apply Polynomial.funext; intro t; have e := congrArg (eval t) eq; simp only [eval_pow] at e
  exact (show Odd (2*k+3) from ⟨k+1,by omega⟩).strictMono_pow.injective e

/-- **Two candidate outer repetition histories fit a common response exactly when nested.**
Fix the two odd arities $2u+3$ and $2v+3$ for all-success and any-success stages. Each
candidate history may start from its own unknown nonconstant real polynomial taking
$[0,1]$ into $[0,1]$. Equality of the output polynomials is possible if and only if one
outermost-first list is a prefix of the other. Unknown inner mechanisms can hide extra
inner stages, but cannot conceal a first disagreement in outer stage type, even if both
arities coincide. There is no bound on the degrees of the two inner polynomials.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§2.2.3, Theorem 2.21, p. 22. Vadhan uses repeated independent experiments. The compatibility test
for two outer histories with unspecified polynomial cores is proved here. -/
theorem nested (u v : ℕ) (s t : List Bool) :
    (∃ p q : ℝ[X], (0<p.natDegree ∧ ∀ x∈Set.Icc (0:ℝ) 1,p.eval x∈Set.Icc 0 1) ∧
      (0<q.natDegree ∧ ∀ x∈Set.Icc (0:ℝ) 1,q.eval x∈Set.Icc 0 1) ∧
      response u v s p=response u v t q) ↔ s <+: t ∨ t <+: s := by
  have append (a b : List Bool) (p : ℝ[X]) :
      response u v (a++b) p=response u v a (response u v b p) := by
    induction a with
    | nil => rfl
    | cons h a ih => cases h <;> simp [response,ih]
  have ok : good (X : ℝ[X]) := ⟨by simp,by simp⟩
  constructor
  · rintro ⟨p,q,hp,hq,e⟩
    induction s generalizing t p q with
    | nil => exact Or.inl ⟨t,rfl⟩
    | cons a s ih =>
      cases t with
      | nil => exact Or.inr ⟨a::s,rfl⟩
      | cons b t =>
        have left := stays u v s p hp; have right := stays u v t q hq
        have next (same : response u v s p=response u v t q) (h : a=b) :
            a::s <+: b::t ∨ b::t <+: a::s := by
          subst b; simpa only [List.prefix_cons_inj] using ih t p q hp hq same
        cases a <;> cases b
        · exact next (cancel u e) rfl
        · exfalso
          apply clash (response u v s p) (1-response u v t q) left.1
            (by simpa only [degflip] using right.1) (2*u+1) (2*v+1)
          dsimp only [response] at e; linear_combination e
        · exfalso
          apply clash (response u v t q) (1-response u v s p) right.1
            (by simpa only [degflip] using left.1) (2*u+1) (2*v+1)
          dsimp only [response] at e; linear_combination -e
        · apply next _ rfl
          have z : (1-response u v s p)^(2*v+3)=(1-response u v t q)^(2*v+3) := by
            dsimp only [response] at e; linear_combination -e
          linear_combination -(cancel v z)
  · rintro (⟨w,rfl⟩|⟨w,rfl⟩)
    · exact ⟨_,X,stays u v w X ok,ok,(append s w X).symm⟩
    · exact ⟨X,_,ok,stays u v w X ok,append t w X⟩

end MathlibExt.Probability.RepetitionHistoryPrefix

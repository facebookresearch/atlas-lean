/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real

/-- **Three factorial-cumulant differences identify a common binomial blur length and both rates.**
Two count laws have the same latent component but add independent binomial noise with
a positive common trial count and two distinct unknown success probabilities. In the
factorial generating coordinate $t$, one noise contribution to the logarithm is
$n\log(1+pt)$. Cancel the common latent factor in the ratio of the generating functions,
then take the first three derivatives of the log ratio at zero. The first difference
determines the direction of the rate change, the second their sum,
and the third the squared gap; together they also determine the trial count. The
first two differences can agree for different positive integer trial counts.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers independent bits whose coordinate
biases can differ. Identification of the common binomial noise length and both unknown success
probabilities from two blurred readings of one latent law is proved here. -/
theorem binomial_blur_cumulants (n : ℕ) (hn : 0 < n) (p q : ℝ) (diff : p ≠ q) :
    let c1 := fun (n : ℕ) (p t : ℝ) => (n:ℝ)*p/(1+p*t)
    let c2 := fun (n : ℕ) (p t : ℝ) => -(n:ℝ)*p^2/(1+p*t)^2
    let c3 := fun (n : ℕ) (p t : ℝ) => 2*(n:ℝ)*p^3/(1+p*t)^3
    let D := fun n p q => (c1 n p 0-c1 n q 0,c2 n p 0-c2 n q 0,c3 n p 0-c3 n q 0)
    let d := D n p q; let s := -d.2.1/d.1
    (∀ (N : ℕ) (a t : ℝ),1+a*t≠0 → HasDerivAt (fun z => (N:ℝ)*log (1+a*z)) (c1 N a t) t ∧
      HasDerivAt (c1 N a) (c2 N a t) t ∧ HasDerivAt (c2 N a) (c3 N a t) t) ∧
      (s=p+q ∧ 2*d.2.2/d.1-3*s^2=(p-q)^2) ∧
      (∀ (N : ℕ) (a b : ℝ),0<N → (D N a b=d ↔ N=n ∧ a=p ∧ b=q)) ∧
        (D 2 (3/4) (1/4)).1=(D 4 (5/8) (3/8)).1 ∧ (D 2 (3/4) (1/4)).2.1=(D 4 (5/8) (3/8)).2.1 := by
  intro c1 c2 c3 D d s
  have deriv (N : ℕ) a t (ne : 1+a*t≠0) : HasDerivAt (fun z => (N:ℝ)*log (1+a*z)) (c1 N a t) t ∧
      HasDerivAt (c1 N a) (c2 N a t) t ∧ HasDerivAt (c2 N a) (c3 N a t) t := by
    have g : HasDerivAt (fun z : ℝ => 1+a*z) a t := by
      convert ((hasDerivAt_id t).const_mul a).const_add 1 using 1 <;> simp
    refine ⟨?_,?_,?_⟩
    · convert (g.log ne).const_mul (N:ℝ) using 1; dsimp only [c1]; ring
    · convert (hasDerivAt_const t ((N:ℝ)*a)).div g ne using 1; dsimp only [c2]; ring
    · convert (hasDerivAt_const t (-(N:ℝ)*a^2)).div (g.pow 2) (pow_ne_zero _ ne) using 1
      dsimp only [c3,Pi.pow_apply]; field_simp [ne]; ring
  have raw N a b : D N a b=((N:ℝ)*(a-b),-(N:ℝ)*(a-b)*(a+b),
      2*(N:ℝ)*(a-b)*(a^2+a*b+b^2)) := by dsimp only [D,c1,c2,c3]; congr 1 <;> congr 1 <;> ring
  have id (N : ℕ) (a b : ℝ) (pos : 0<N) (ne : a≠b) :
      let z := D N a b; let u := -z.2.1/z.1
      u=a+b ∧ 2*z.2.2/z.1-3*u^2=(a-b)^2 := by
    intro z u; have zero : (N:ℝ)≠0 := by exact_mod_cast pos.ne'
    have e : u=a+b := by dsimp only [u,z]; rw [raw]; dsimp; field_simp [zero,sub_ne_zero.mpr ne]
    refine ⟨e,?_⟩; rw [e]; dsimp only [z]; rw [raw]; dsimp
    field_simp [zero,sub_ne_zero.mpr ne]; ring
  have ref := id n p q hn diff
  refine ⟨deriv,ref,?_,by norm_num [D,c1,c2,c3],by norm_num [D,c1,c2,c3]⟩
  intro N a b pos; constructor
  · intro same; have z := congrArg Prod.fst same; dsimp only [d] at z; rw [raw,raw] at z
    change (N:ℝ)*(a-b)=(n:ℝ)*(p-q) at z
    have nn : 0<(n:ℝ) := by exact_mod_cast hn
    have pn : 0<(N:ℝ) := by exact_mod_cast pos
    have ne : a≠b := by
      intro e; rw [e,sub_self,mul_zero] at z
      exact mul_ne_zero nn.ne' (sub_ne_zero.mpr diff) z.symm
    have other := id N a b pos ne; rw [same] at other
    have su : a+b=p+q := other.1.symm.trans ref.1
    have sq : (a-b)^2=(p-q)^2 := other.2.symm.trans ref.2
    have eq : a-b=p-q := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h; · exact h
      rw [h] at z; have bad : ((N:ℝ)+(n:ℝ))*(p-q)=0 := by linear_combination -z
      exact False.elim (mul_ne_zero (add_pos pn nn).ne' (sub_ne_zero.mpr diff) bad)
    rw [eq] at z; have Nn : (N:ℝ)=n := mul_right_cancel₀ (sub_ne_zero.mpr diff) z
    exact ⟨by exact_mod_cast Nn,by linarith only [eq,su],by linarith only [eq,su]⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability

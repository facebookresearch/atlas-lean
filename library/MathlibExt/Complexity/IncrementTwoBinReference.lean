/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Set

private theorem stripDrift (a b : ℝ) (ab : a ≠ b) :
    IsCoprime (C (1-b)+C b*X : ℝ[X]) (C (1-a)+C a*X) := by
  let u := a/(a-b); let v := -b/(a-b); have den := sub_ne_zero.mpr ab
  have s : u*(1-b)+v*(1-a)=1 := by dsimp only [u,v]; field_simp [den]; ring
  have z : u*b+v*a=0 := by dsimp only [u,v]; field_simp [den]; ring
  have h := congrArg (C : ℝ → ℝ[X]) s; have j := congrArg (C : ℝ → ℝ[X]) z
  simp only [map_add,map_mul,map_one,map_zero] at h j
  exact ⟨C u,C v,by linear_combination h+X*j⟩

/-- **A two-bin reference can hide only a reflected Bernoulli factor in increment histograms.**
Successive latent readings are iid on the integer grid from zero to $n+1$, for any natural
$n$, with positive masses at both ends. Each reported increment adds a fresh independent
zero-or-one drift. In a second experiment draw a fresh endpoint from the latent law $P$.
Independently of that endpoint, start at the top grid point or one below it, with unknown
interior probability $a$ of being one below. Read both shifted
increment histograms. In the successive-readings experiment, the far right cell as a
share of the two extreme cells gives the drift chance throughout the closed unit interval.
After removing the drift,
the two polynomials are $P P^*$ and $P L_a$, where $P$ is the latent mass polynomial, $P^*$
its reflection at the grid width and $L_a=1-a+aX$. Every rival has the same drift. It is
identical or exchanges $a$ with $1-a$ while swapping a factor $L_{1-a}$ of $P$ for $L_a$.
The common quotient need not be a probability polynomial; the two resulting laws must be.
The algebraic test also allows real drift weights and real tables with positive end weights.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite coordinates. The
two-bin reference ambiguity for drifted increments is derived here. -/
theorem increment_two_bin_reference (n : ℕ) (p q : ℝ[X]) (a A d D : ℝ)
    (dp : p.natDegree ≤ n + 1) (dq : q.natDegree ≤ n + 1)
    (ends : 0 < p.eval 0 ∧ 0 < (reflect (n + 1) p).eval 0 ∧ 0 < q.eval 0 ∧
      0 < (reflect (n + 1) q).eval 0) (pa : a ∈ Ioo (0 : ℝ) 1) (pA : A ∈ Ioo (0 : ℝ) 1) :
    let L := fun z : ℝ => C (1-z)+C z*X
    let read := fun (p : ℝ[X]) a d => let h := p.eval 0*(reflect (n+1) p).eval 0
      (d*h/((1-d)*h+d*h),p*reflect (n+1) p*L d,p*L a*L d)
    read p a d=read q A D ↔ d=D ∧ ((p=q ∧ a=A) ∨
      (a≠A ∧ A=1-a ∧ ∃ g : ℝ[X],g.natDegree≤n ∧ p=g*L A ∧ q=g*L a)) := by
  intro L read
  have deg z : (L z).natDegree≤1 := by dsimp only [L]; compute_degree
  have nz z : L z≠0 := by
    intro eq; have h := congrArg (eval (1:ℝ)) eq; simp [L] at h
  have flip z : reflect 1 (L z)=L (1-z) := by
    have xx := reflect_reflect (N:=1) (p:=(1:ℝ[X])); rw [reflect_one,pow_one] at xx
    dsimp only [L]; rw [reflect_add,reflect_C,reflect_C_mul,xx,pow_one,mul_one]
    rw [show 1-(1-z)=z by ring,add_comm]
  have original : p*reflect (n+1) p≠0 := by
    intro e; have z := congrArg (eval (0:ℝ)) e
    rw [eval_mul,eval_zero] at z; exact (mul_pos ends.1 ends.2.1).ne' z
  have frac (x h : ℝ) (ph : 0<h) : x*h/((1-x)*h+x*h)=x := by
    rw [show (1-x)*h+x*h=h by ring,mul_div_cancel_right₀ _ ph.ne']
  constructor
  · intro obs; dsimp only [read] at obs; simp only [Prod.mk.injEq] at obs
    obtain ⟨r,u,h⟩ := obs
    rw [frac _ _ (mul_pos ends.1 ends.2.1),frac _ _ (mul_pos ends.2.2.1 ends.2.2.2)] at r
    subst D; have U := mul_right_cancel₀ (nz d) u; have H := mul_right_cancel₀ (nz d) h
    have mirror := congrArg (reflect (n+1+1)) H
    rw [reflect_mul _ _ dp (deg a),reflect_mul _ _ dq (deg A),flip,flip] at mirror
    have z : (L a)*(L (1-a))=(L A)*(L (1-A)) := by
      apply mul_left_cancel₀ original
      calc
        _ = (p*L a)*(reflect (n+1) p*L (1-a)) := by ring
        _ = (q*L A)*(reflect (n+1) q*L (1-A)) := by rw [H,mirror]
        _ = _ := by rw [U]; ring
    have roots : (1-a)*a=(1-A)*A := by simpa [L] using congrArg (eval (0:ℝ)) z
    have eq : (a-A)*(a+A-1)=0 := by linear_combination -roots
    refine ⟨rfl,?_⟩; by_cases same : a=A
    · rw [←same] at H; have nonzero : L a≠0 := by
        intro e; have v := congrArg (eval (0:ℝ)) e; simp [L] at v; linarith only [v,pa.2]
      exact Or.inl ⟨mul_right_cancel₀ nonzero H,same⟩
    have alt := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr same)
    have cop := stripDrift a A same
    obtain ⟨g,gp⟩ := cop.dvd_of_dvd_mul_left (show L A ∣ L a*p from ⟨q,by rw [mul_comm,H,mul_comm]⟩)
    have gg : g≠0 := by intro bad; rw [gp,bad,mul_zero,zero_mul] at original; exact original rfl
    have dg : g.natDegree≤n := by
      have da : (L A).natDegree=1 := by dsimp only [L]; compute_degree; exact pA.1.ne'
      rw [gp,natDegree_mul (nz A) gg,da] at dp; omega
    have qg : q=g*L a := by apply mul_right_cancel₀ (nz A); rw [←H,gp]; ring
    exact Or.inr ⟨same,by linarith only [alt],g,dg,gp.trans (mul_comm ..),qg⟩
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨_,e,g,dg,gp,gq⟩⟩
    · rfl
    · dsimp only [read]
      rw [frac _ _ (mul_pos ends.1 ends.2.1),frac _ _ (mul_pos ends.2.2.1 ends.2.2.2)]
      rw [e] at gp; rw [gp,gq,e]
      rw [reflect_mul _ _ dg (deg _),reflect_mul _ _ dg (deg _),flip,flip,show 1-(1-a)=a by ring]
      congr 1; ring_nf

end MathlibExt.Probability

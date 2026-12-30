/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unknown mirror center in mixed evaluation symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes polynomial evaluation codes over finite fields.
The real-address mirror mixture and its two-moment inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.UnknownMirrorPolynomialSymbols
open Polynomial

/-- **Mean and variance of a polynomial read with a mirrored address.** At $x$
read the displayed polynomial there with probability $r$, otherwise at $2h-x$.
The same unknown center and mixing probability apply at every address. The two
values, head labels and individual readings are not reported.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan introduces polynomial evaluation codes. This real-address
mixture and its moment registers are defined here. -/
noncomputable def reads (p : ℝ[X]) (h r x : ℝ) :=
  let u := p.eval x; let v := p.eval (2*h-x)
  (r*u+(1-r)*v,r*(1-r)*(u-v)^2)

private noncomputable def flip (p : ℝ[X]) (h : ℝ) := p.comp (C (2*h)-X)

private theorem flipEval (p : ℝ[X]) (h x : ℝ) : (flip p h).eval x=p.eval (2*h-x) := by
  simp [flip,eval_comp]

/-- **A single unknown reflection is recovered without assuming a biased head.**
Both mixing probabilities lie strictly between zero and one. If the reference symbol differs
from its mirror somewhere, equal mean and variance functions identify the center. The only
remaining possibilities are identical heads or global exchange of heads and mixing
probabilities. In particular even an exactly fair selector cannot exchange heads independently
at different sites. The finite zero-variance set locates the center before the symbols are
matched.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes using polynomial evaluations. This inverse
concerns an unknown reflected address and two moments rather than a Hamming separation guarantee.
-/
theorem identify (p q : ℝ[X]) (h H r s : ℝ) (pr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ps : s ∈ Set.Ioo (0 : ℝ) 1) (live : ∃ z, p.eval z ≠ p.eval (2 * h - z)) :
    (∀ x,reads p h r x=reads q H s x) ↔ H=h ∧
      ((q=p ∧ s=r) ∨ (q=p.comp (C (2*h)-X) ∧ s=1-r)) := by
  classical
  obtain ⟨z,nz⟩ := live
  have refl (k x : ℝ) : 2*k-(2*k-x)=x := by ring
  have info P Q h H r s x (o : reads P h r x=reads Q H s x) := Prod.mk.inj o
  have pp := mul_pos pr.1 (sub_pos.mpr pr.2); have pq := mul_pos ps.1 (sub_pos.mpr ps.2)
  constructor
  · intro obs
    let d := p-flip p h
    have roots x : d.IsRoot x ↔ p.eval x=p.eval (2*h-x) := by
      simp [d,IsRoot,flipEval,sub_eq_zero]
    have nd : d≠0 := by intro e; exact nz ((roots z).mp (by simp [e,IsRoot]))
    let S := d.roots.toFinset
    have mem x : x∈S ↔ p.eval x=p.eval (2*h-x) := by
      simpa only [S,Multiset.mem_toFinset,mem_roots nd] using roots x
    have eq x : (p.eval x=p.eval (2*h-x)) ↔ q.eval x=q.eval (2*H-x) := by
      have e := (info _ _ _ _ _ _ _ (obs x)).2
      constructor <;> intro a
      · rw [a,sub_self,zero_pow (by decide : 2≠0),mul_zero] at e
        exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp
          ((mul_eq_zero.mp e.symm).resolve_left pq.ne'))
      · rw [a,sub_self,zero_pow (by decide : 2≠0),mul_zero] at e
        exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp
          ((mul_eq_zero.mp e).resolve_left pp.ne'))
    have L x (m : x∈S) : 2*h-x∈S := (mem _).mpr (by rw [refl]; exact ((mem x).mp m).symm)
    have R x (m : x∈S) : 2*H-x∈S :=
      (mem _).mpr ((eq _).mpr (by rw [refl]; exact ((eq x).mp ((mem x).mp m)).symm))
    have ne : S.Nonempty := ⟨h,(mem h).mpr (by rw [show 2*h-h=h by ring])⟩
    let M := S.max' ne; have maxMem := S.max'_mem ne
    have a := S.le_max' _ (L _ (R _ maxMem)); have b := S.le_max' _ (R _ (L _ maxMem))
    have axis : H=h := by linarith only [a,b]
    subst H
    have atSite x : (q.eval x-p.eval x)*(q.eval x-p.eval (2*h-x))=0 := by
      let u := p.eval x; let v := p.eval (2*h-x); let U := q.eval x; let V := q.eval (2*h-x)
      have a := (info _ _ _ _ _ _ _ (obs x)).1; have b := (info _ _ _ _ _ _ _ (obs (2*h-x))).1
      have c := (info _ _ _ _ _ _ _ (obs x)).2; rw [refl] at b
      change r*u+(1-r)*v=s*U+(1-s)*V at a; change r*v+(1-r)*u=s*V+(1-s)*U at b
      change r*(1-r)*(u-v)^2=s*(1-s)*(U-V)^2 at c
      have sum : u+v=U+V := by linear_combination a+b
      have second : (u-v)^2=(U-V)^2 := by
        linear_combination ((2*r-1)*(u-v)+(2*s-1)*(U-V))*(a-b)+4*c
      change (U-u)*(U-v)=0; linear_combination ((u+v)-(U+V)+2*(V-U))*sum/4-second/4
    have all : (q-p)*(q-flip p h)=0 := by
      apply Polynomial.funext; intro x
      simpa only [eval_mul,eval_sub,flipEval,eval_zero] using atSite x
    refine ⟨rfl,?_⟩; have e := (info _ _ _ _ _ _ _ (obs z)).1
    rcases mul_eq_zero.mp all with u|v
    · have p' := sub_eq_zero.mp u; rw [p'] at e; left; refine ⟨p',?_⟩
      apply mul_right_cancel₀ (sub_ne_zero.mpr nz); linear_combination -e
    · have p' := sub_eq_zero.mp v; rw [p',flipEval,flipEval,refl] at e; right; refine ⟨p',?_⟩
      apply mul_right_cancel₀ (sub_ne_zero.mpr nz); linear_combination e
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · intro; rfl
    · intro x; dsimp only [reads]; simp only [eval_comp,eval_sub,eval_C,eval_X,refl]
      congr 1 <;> ring

end MathlibExt.InformationTheory.UnknownMirrorPolynomialSymbols

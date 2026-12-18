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
# Integral replication fits for a blended mean and variance detector

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan studies sums of independent observations. The blind gain and
replication criterion for the tilt instrument is derived here.

Reading of `survey` (not proved here): for $z>0$ and positive $s$, a bit of inverse odds $s$
succeeds at tilt $z$ with probability $z/(z+s)$; for $m_s$ bits of each type, all mutually
independent both within and across types, the two sums in `survey` are the mean and the
variance of the success count, weighted by the gains $a$ and $b$. Multiplicity zero lets
a catalog type be absent from the actual panel.
-/

@[expose] public section

namespace MathlibExt.Probability.TiltedPanelReplicationIndex
open Finset Polynomial

/-- **The reading of the tilted-panel detector.**
For a finite set $S$ of reals, multiplicities $m_s\in\mathbb N$, a mean gain $a$, a variance
gain $b$, a floor $f$ and a real $z$, this is
$f+\sum_{s\in S}m_s\,\bigl(az/(z+s)+bzs/(z+s)^2\bigr)$, where a quotient with denominator
$0$ is read as $0$, so the term of an $s$ with $z+s=0$ is $0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan studies sums of independent bounded observations. The mixed
mean and variance tilt detector is defined here. -/
noncomputable def survey (S : Finset ℝ) (m : ℝ → ℕ) (a b f z : ℝ) :=
  f + ∑ s ∈ S, (m s : ℝ) * (a*z/(z+s) + b*z*s/(z+s)^2)

private theorem poles (S : Finset ℝ) (u v : ℝ → ℝ) (f : ℝ) (pos : ∀ s ∈ S, 0 < s)
    (zero : ∀ z : ℝ, 0 < z → f+(∑ s∈S,(u s*z*(z+s)+v s*z*s)/(z+s)^2)=0) :
    f=0 ∧ ∀ s∈S,v s=0 := by
  classical
  let Q := ∏ s∈S,((X+C s)^2 : ℝ[X])
  let P := C f*Q + ∑ s∈S,(C (u s)*X*(X+C s)+C (v s)*X*C s)*∏ j∈S.erase s,(X+C j)^2
  have id : P=0 := by
    apply eq_zero_of_infinite_isRoot; apply (Set.Ioi_infinite (0:ℝ)).mono; intro z hz
    have eq := congrArg (fun t : ℝ ↦ t*Q.eval z) (zero z hz)
    change P.eval z=0
    dsimp only [P]
    simp only [eval_add,eval_mul,eval_finsetSum,eval_prod,eval_pow,eval_X,eval_C]
    rw [←show (0:ℝ)*Q.eval z=0 by ring,←eq,add_mul,sum_mul]; congr 1
    apply sum_congr rfl; intro s hs; have nz : z+s≠0 := by linarith [pos s hs,(show 0<z from hz)]
    dsimp only [Q]; rw [eval_prod]; simp only [eval_pow,eval_add,eval_C,eval_X]
    rw [←mul_prod_erase S (fun j ↦ (z+j)^2) hs]; field_simp
  constructor
  · have eq := congrArg (fun p : ℝ[X] ↦ p.eval 0) id
    have nz : (∏ i∈S,i^2)≠0 := prod_ne_zero_iff.mpr (fun i m ↦ pow_ne_zero _ (pos i m).ne')
    simpa [P,Q,eval_finsetSum,eval_prod,nz] using eq
  · intro s hs; have eq := congrArg (fun p : ℝ[X] ↦ p.eval (-s)) id
    simp only [P,Q,eval_add,eval_finsetSum,eval_mul,eval_prod,eval_pow,eval_C,eval_X,eval_zero]
        at eq
    have zz (T : Finset ℝ) (m : s∈T) : (∏ j∈T,(-s+j)^2)=0 := prod_eq_zero m (by ring)
    rw [zz _ hs,mul_zero,zero_add,sum_eq_single_of_mem s hs (fun i hi ne ↦ by
      rw [zz _ (mem_erase.mpr ⟨ne.symm,hs⟩),mul_zero])] at eq
    have good : (∏ j∈S.erase s,(-s+j)^2)≠0 := prod_ne_zero_iff.mpr (fun j hj ↦ pow_ne_zero _
      (fun h ↦ (mem_erase.mp hj).1 (by linarith)))
    have e := (mul_eq_zero.mp eq).resolve_right good
    have vs : v s*s*s=0 := by linarith only [e]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp vs).resolve_right (pos s hs).ne')).resolve_right
        (pos s hs).ne'

/-- **A blind mean–variance detector leaves exactly integral replications of a primitive panel.**
Use a finite catalog of positive inverse odds. The reference multiplicities have gcd one,
expressed by an integer linear combination equal to one. Both detectors have positive
variance gain, but their mean gains and floors may be arbitrary real numbers. Their
readings at all positive tilts agree exactly when one positive integer replicates every
reference multiplicity, divides both reference gains to produce the rival gains, and
leaves the floor unchanged. The detector need not respond to the mean at all.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan analyzes sums of independent variables. The exact replication
ambiguity of the blended moment instrument is proved here. -/
theorem fits (S : Finset ℝ) (pos : ∀ s ∈ S, 0 < s) (m n : ℝ → ℕ)
    (primitive : ∃ c : ℝ → ℤ, (∑ s ∈ S, c s * (m s : ℤ)) = 1)
    (a b f A B F : ℝ) (pb : 0 < b) (pB : 0 < B) :
    (∀ z : ℝ, 0 < z → survey S m a b f z=survey S n A B F z) ↔
      ∃ t : ℕ,0<t ∧ (∀ s∈S,n s=t*m s) ∧ (t:ℝ)*A=a ∧ (t:ℝ)*B=b ∧ F=f := by
  classical
  constructor
  · intro obs; let u := fun s ↦ (m s:ℝ)*a-(n s:ℝ)*A; let v := fun s ↦ (m s:ℝ)*b-(n s:ℝ)*B
    have raw (z : ℝ) (hz : 0<z) : f-F + (∑ s∈S,(u s*z*(z+s)+v s*z*s)/(z+s)^2)=0 := by
      have e := sub_eq_zero.mpr (obs z hz); dsimp only [survey] at e
      let M := fun s ↦ (m s:ℝ)*(a*z/(z+s)+b*z*s/(z+s)^2)
      let T := fun s ↦ (n s:ℝ)*(A*z/(z+s)+B*z*s/(z+s)^2)
      change f+(∑ s∈S,M s)-(F+∑ s∈S,T s)=0 at e
      have h : (∑ s∈S,(u s*z*(z+s)+v s*z*s)/(z+s)^2)=(∑ s∈S,M s)-(∑ s∈S,T s) := by
        rw [←sum_sub_distrib]; apply sum_congr rfl; intro s hs
        dsimp [u,v,M,T]; field_simp [show z+s≠0 by linarith [pos s hs]]; ring
      linarith only [e,h]
    obtain ⟨eq,vs⟩ := poles S u v (f-F) pos raw
    let k := b/B; have kp : 0<k := div_pos pb pB
    have scale (s) (hs : s∈S) : (n s:ℝ)=k*(m s:ℝ) := by
      have e := vs s hs; dsimp [v] at e; dsimp [k]; field_simp; linarith only [e]
    obtain ⟨c,prim⟩ := primitive; let j : ℤ := ∑ s∈S,c s*(n s:ℤ)
    have pc : (∑ s∈S,(c s:ℝ)*(m s:ℝ))=1 := by exact_mod_cast prim
    have jk : (j:ℝ)=k := by
      dsimp only [j]; push_cast; calc
        _ = ∑ s∈S,k*((c s:ℝ)*(m s:ℝ)) := sum_congr rfl (fun s hs ↦ by rw [scale s hs]; ring)
        _ = k := by rw [←mul_sum,pc,mul_one]
    have jp : 0<j := by exact_mod_cast (show 0<(j:ℝ) by linarith)
    let t := j.toNat
    have tk : (t:ℝ)=k := by
      dsimp [t]
      rw [←jk]
      exact_mod_cast Int.toNat_of_nonneg jp.le
    have gain : k*B=b := div_mul_cancel₀ _ pB.ne'
    have has : ∃ s∈S,0<m s := by
      by_contra! no
      have zz := sum_eq_zero (s:=S) (f:=fun s ↦ c s*(m s:ℤ)) (fun s hs ↦ by simp
          [Nat.eq_zero_of_le_zero (no s hs)])
      omega
    let V := ∑ s∈S,(m s:ℝ)/(1+s)
    have vp : 0<V := sum_pos' (fun s hs ↦ div_nonneg (by positivity) (by linarith [pos s hs])) (by
      obtain ⟨s,hs,mpos⟩ := has
      exact ⟨s,hs,div_pos (by exact_mod_cast mpos) (by linarith [pos s hs])⟩)
    have e := obs 1 zero_lt_one; have sum : (a-k*A)*V=0 := by
      dsimp only [survey] at e
      rw [show f=F by linarith] at e
      have d := sub_eq_zero.mpr (add_left_cancel e)
      rw [←sum_sub_distrib] at d; rw [←d]; dsimp [V]; rw [mul_sum]; apply sum_congr rfl; intro s hs
      rw [scale s hs,←gain]; ring
    refine ⟨t,by omega,?_,?_,by simpa [tk] using gain,by linarith⟩
    · intro s hs; exact_mod_cast (show (n s:ℝ)=(t:ℝ)*(m s:ℝ) by rw [tk,scale s hs])
    · rw [tk]; linarith [sub_eq_zero.mp ((mul_eq_zero.mp sum).resolve_right vp.ne')]
  · rintro ⟨t,_,rep,ga,gb,rfl⟩ z _; dsimp [survey]; congr 1; apply sum_congr rfl; intro s hs
    rw [rep s hs]; push_cast; rw [←ga,←gb]; ring

end MathlibExt.Probability.TiltedPanelReplicationIndex

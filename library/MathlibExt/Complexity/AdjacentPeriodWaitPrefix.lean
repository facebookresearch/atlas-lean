/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Two consecutive clock periods can share an almost complete prefix only in a geometric shape.**
One waiting-time clock has period $n\ge2$, the other $n+1$. The starting phase is random,
with strictly positive probability at every residue. After that phase each missed tick adds a
full period, independently with fixed skip probabilities $r,s$ in $(0,1)$. Read *raw* waiting
time frequencies from time zero, not a histogram renormalized on the window. Write $p_i,q_i$
for the first-cycle bin masses, summing respectively to $1-r,1-s$, and put $z=s/r$. Agreement
through time $2n-2$ inclusive forces $0<z<1$. The first $n-1$ common bins must be
$(1-z)z^i$, the last short-cycle bin $z^{n-1}-r>0$, and the extra long-cycle bin $r(1-z)$.
These conditions are sufficient as well. The next short-minus-long discrepancy is exactly
$r(z^n-r)$. It vanishes only for the genuinely geometric law, when all subsequent readings
agree. Thus a near-geometric initial phase need not be a true period ambiguity.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite draws. The
normalized consecutive-period clock boundary and next-bin discrepancy are derived here. -/
theorem adjacent_period_wait_prefix (n : ℕ) (size : 2 ≤ n) (p q : ℕ → ℝ) (r s : ℝ)
    (pr : r ∈ Ioo (0 : ℝ) 1) (ps : s ∈ Ioo (0 : ℝ) 1)
    (live : (∀ i < n, 0 < p i) ∧ (∀ i < n + 1, 0 < q i))
    (norm : (∑ i ∈ range n, p i) = 1 - r ∧ (∑ i ∈ range (n + 1), q i) = 1 - s) :
    let read := fun (d : ℕ) (p : ℕ → ℝ) (r : ℝ) k => p (k%d)*r^(k/d)
    let z := s/r
    let fit := ∀ i<2*n-1,read n p r i=read (n+1) q s i
    (fit ↔ 0<z ∧ z<1 ∧ r<z^(n-1) ∧ (∀ i<n-1,p i=(1-z)*z^i) ∧
      p (n-1)=z^(n-1)-r ∧ (∀ i<n,q i=p i) ∧ q n=r*(1-z)) ∧
      (fit → read n p r (2*n-1)-read (n+1) q s (2*n-1)=r*(z^n-r) ∧
        ((∀ i,read n p r i=read (n+1) q s i) ↔ r=z^n)) := by
  intro read z fit
  have pz : 0<z := div_pos ps.1 pr.1
  have scale : z*r=s := div_mul_cancel₀ _ pr.1.ne'
  have early d (w : ℕ → ℝ) t i (h : i<d) : read d w t i=w i := by
    simp [read,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
  have late d (w : ℕ → ℝ) t i (h : i<d) : read d w t (i+d)=w i*t := by
    simp [read,Nat.add_div_right,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,show 0<d by omega]
  have edge : read n p r n=p 0*r := by simpa using late n p r 0 (by omega)
  have split : fit ↔ (∀ i<n,q i=p i) ∧ q n=r*p 0 ∧ ∀ i<n-2,p (i+1)=z*p i := by
    constructor
    · intro h; have same i (hi : i<n) : q i=p i := by
        have a := h i (by omega); rw [early _ _ _ _ hi,early _ _ _ _ (by omega)] at a; exact a.symm
      have top := h n (by omega); rw [edge,early _ _ _ _ (by omega)] at top
      refine ⟨same,by linarith only [top],?_⟩; intro i hi
      have step := h (i+1+n) (by omega); rw [late _ _ _ _ (by omega),show i+1+n=i+(n+1) by omega,
        late _ _ _ _ (by omega),same i (by omega)] at step
      apply mul_right_cancel₀ pr.1.ne'; linear_combination step-(p i)*scale
    · rintro ⟨same,top,step⟩ i hi; by_cases first : i<n
      · rw [early _ _ _ _ first,early _ _ _ _ (by omega),same _ first]
      obtain eq|after := (Nat.eq_or_lt_of_le (Nat.le_of_not_gt first))
      · subst i; rw [edge,early _ _ _ _ (by omega),top,mul_comm]
      · let j := i-(n+1); have jj : j<n-2 := by dsimp only [j]; omega
        rw [show i=j+1+n by dsimp only [j]; omega,late _ _ _ _ (by omega),
          show j+1+n=j+(n+1) by omega,
          late _ _ _ _ (by omega),same _ (by omega),step _ jj,←scale]; ring
  have geom j : (∑ i ∈ range j,(1-z)*z^i)=1-z^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,ih,pow_succ]; ring
  have rule : fit ↔ 0<z ∧ z<1 ∧ r<z^(n-1) ∧ (∀ i<n-1,p i=(1-z)*z^i) ∧
      p (n-1)=z^(n-1)-r ∧ (∀ i<n,q i=p i) ∧ q n=r*(1-z) := by
    constructor
    · intro h; obtain ⟨same,top,step⟩ := split.mp h
      have e := norm.2
      rw [sum_range_succ,sum_congr rfl (fun i hi => same i (mem_range.mp hi)),norm.1,top] at e
      have p0 : p 0=1-z := by apply mul_left_cancel₀ pr.1.ne'; linear_combination e+scale
      have each i : i<n-1 → p i=(1-z)*z^i := by
        induction i with
        | zero => intro _; simpa using p0
        | succ i ih => intro hi; rw [step _ (by omega),ih (by omega),pow_succ]; ring
      have a := sum_range_succ p (n-1); rw [show n-1+1=n by omega,norm.1,
        sum_congr rfl (fun i hi => each i (mem_range.mp hi)),geom] at a
      have last : p (n-1)=z^(n-1)-r := by linarith only [a]
      exact ⟨pz,by linarith only [live.1 0 (by omega),p0],
        by linarith only [live.1 (n-1) (by omega),last],
        each,last,same,by rw [top,p0]⟩
    · rintro ⟨_,_,_,each,last,same,top⟩; refine split.mpr ⟨same,?_,?_⟩
      · have e := each 0 (by omega); simpa using (show q n=r*p 0 by rw [top,e,pow_zero,mul_one])
      · intro i h; rw [each (i+1) (by omega),each i (by omega),pow_succ]; ring
  refine ⟨rule,?_⟩; intro h; obtain ⟨_,_,_,each,last,same,top⟩ := rule.mp h
  have gap : read n p r (2*n-1)-read (n+1) q s (2*n-1)=r*(z^n-r) := by
    rw [show 2*n-1=(n-1)+n by omega,late _ _ _ _ (by omega),show n-1+n=(n-2)+(n+1) by omega,
      late _ _ _ _ (by omega),last,same _ (by omega),each _ (by omega),←scale]
    have a : z^(n-1)=z^(n-2)*z := by rw [←pow_succ]; congr 1; omega
    have b : z^n=z^(n-1)*z := by rw [←pow_succ]; congr 1; omega
    rw [b,a]; ring
  refine ⟨gap,?_⟩; constructor
  · intro all; rw [all,sub_self] at gap
    exact (sub_eq_zero.mp ((mul_eq_zero.mp gap.symm).resolve_left pr.1.ne')).symm
  · intro eq; have full i (hi : i<n) : p i=(1-z)*z^i := by
      rcases lt_or_eq_of_le (by omega : i≤n-1) with lt|e; · exact each i lt
      rw [e,last,eq,show n=n-1+1 by omega,pow_succ]; simp only [Nat.add_sub_cancel]; ring
    have full' i (hi : i<n+1) : q i=(1-z)*z^i := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|e; · rw [same _ lt,full _ lt]
      rw [e,top,eq,mul_comm]
    have ext (d : ℕ) (pd : 0<d) (w : ℕ → ℝ) (e : ∀ i<d,w i=(1-z)*z^i) i :
        read d w (z^d) i=(1-z)*z^i := by
      dsimp only [read]; rw [e _ (Nat.mod_lt _ pd),←pow_mul,mul_assoc,←pow_add,Nat.mod_add_div]
    have es : s=z^(n+1) := by rw [←scale,eq,pow_succ,mul_comm]
    intro i; rw [es,eq,ext _ (by omega) p full,ext _ (by omega) q full']

end MathlibExt.Probability

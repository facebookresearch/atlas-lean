/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **A sharp integer frontier for replicate counts with a per-subject setup cost.**
Assume $K,c,b,w$ are strictly positive and the design is finite and nonempty.
A subject with $n>0$ readings costs $K+cn$ and contributes a mean of variance $b+w/n$.
Subject means are uncorrelated. Choose a positive integer $q$ with
$bcq(q-1)\le Kw\le bcq(q+1)$. Every design, including unequal cluster sizes and arbitrary
unit-sum weights on its subject means, has cost times variance at least the product for one
$q$-cluster. Equality requires inverse-variance weights and optimal sizes; two consecutive
sizes may mix exactly on their shared boundary. No relaxation to a fractional replicate
count or fractional survey budget is required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear estimation with additive noise).
Proved here: the mixed-cluster cost bound and the precise tie conditions for integer designs.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem integer_cluster_cost_frontier (K c b w : ℝ) (kp : 0 < K) (cp : 0 < c)
    (bp : 0 < b) (wp : 0 < w) (q : ℕ) (qp : 0 < q)
    (lower : b * c * q * ((q : ℝ) - 1) ≤ K * w) (upper : K * w ≤ b * c * q * ((q : ℝ) + 1)) :
    let C := fun n : ℕ => K+c*n; let V := fun n : ℕ => b+w/n
    let F := fun n => C n*V n
    let tie := fun n : ℕ => n=q ∨ (n+1=q ∧ K*w=b*c*q*((q:ℝ)-1)) ∨
      (n=q+1 ∧ K*w=b*c*q*((q:ℝ)+1))
    (∀ n : ℕ,0<n → F q≤F n ∧ (F q=F n ↔ tie n)) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (n : ι → ℕ) (a : ι → ℝ),
        (∀ i,0<n i) → (∑ i,a i)=1 → let T := ∑ i,1/V (n i)
        let cost := ∑ i,C (n i); let var := ∑ i,(a i)^2*V (n i)
        cost*var≥F q ∧ (cost*var=F q ↔ (∀ i,tie (n i)) ∧ ∀ i,a i=(1/V (n i))/T) := by
  intro C V F tie
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  have bc := mul_pos bp cp
  have law n (np : 0<n) : F q≤F n ∧ (F q=F n ↔ tie n) := by
    have nr : 0<(n:ℝ) := by exact_mod_cast np
    have gap : (F n-F q)*((n:ℝ)*q)=((n:ℝ)-q)*(b*c*q*n-K*w) := by
      dsimp only [F,C,V]; field_simp; ring
    have pp := mul_pos nr qr; rcases lt_trichotomy n q with l|e|r
    · have ng : (n:ℝ)≤q-1 := by exact_mod_cast (show (n:ℤ)≤(q:ℤ)-1 by omega)
      have up := (mul_le_mul_of_nonneg_left ng (mul_pos bc qr).le).trans lower
      have nq : (n:ℝ)<q := by exact_mod_cast l
      have le := (mul_nonneg_iff_of_pos_right pp).mp (gap ▸
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr nq.le) (sub_nonpos.mpr up))
      refine ⟨sub_nonneg.mp le,⟨?_,?_⟩⟩
      · intro eq; rw [eq,sub_self,zero_mul] at gap
        have z := sub_eq_zero.mp ((mul_eq_zero.mp gap.symm).resolve_left (sub_ne_zero.mpr nq.ne))
        have same := (mul_right_inj' (mul_pos bc qr).ne').mp (le_antisymm
           (mul_le_mul_of_nonneg_left ng (mul_pos bc qr).le) (by linarith only [z,lower]))
        exact Or.inr (Or.inl ⟨by exact_mod_cast (show (n:ℝ)+1=q by linarith only [same]),
          by linarith only [z,same,congrArg (fun t : ℝ => b*c*q*t) same]⟩)
      · rintro (h|⟨_,h⟩|⟨h,_⟩)
        · omega
        · have z : (n:ℝ)=q-1 := by exact_mod_cast (show (n:ℤ)=(q:ℤ)-1 by omega)
          rw [h,←z,sub_self,mul_zero] at gap
          exact (sub_eq_zero.mp ((mul_eq_zero.mp gap).resolve_right pp.ne')).symm
        · omega
    · subst n; exact ⟨le_rfl,iff_of_true rfl (Or.inl rfl)⟩
    · have ng : (q:ℝ)+1≤n := by exact_mod_cast (show q+1≤n by omega)
      have lo := upper.trans (mul_le_mul_of_nonneg_left ng (mul_pos bc qr).le)
      have qn : (q:ℝ)<n := by exact_mod_cast r
      have le := (mul_nonneg_iff_of_pos_right pp).mp
        (gap ▸ mul_nonneg (sub_nonneg.mpr qn.le) (sub_nonneg.mpr lo))
      refine ⟨sub_nonneg.mp le,⟨?_,?_⟩⟩
      · intro eq; rw [eq,sub_self,zero_mul] at gap
        have z := sub_eq_zero.mp ((mul_eq_zero.mp gap.symm).resolve_left (sub_ne_zero.mpr qn.ne'))
        have same := (mul_right_inj' (mul_pos bc qr).ne').mp (le_antisymm
           (by linarith only [z,upper]) (mul_le_mul_of_nonneg_left ng (mul_pos bc qr).le))
        exact Or.inr (Or.inr ⟨by exact_mod_cast same,
          by linarith only [z,congrArg (fun t : ℝ => b*c*q*t) same]⟩)
      · rintro (h|⟨h,_⟩|⟨h,e⟩)
        · omega
        · omega
        · rw [h] at gap ⊢; push_cast at gap e; rw [e,sub_self,mul_zero] at gap
          apply Eq.symm; apply sub_eq_zero.mp
          exact (mul_eq_zero.mp gap).resolve_right (by positivity)
  refine ⟨law,?_⟩; intro ι _ _ n a np mass T cost var
  have v i : 0<V (n i) := add_pos bp (div_pos wp (by exact_mod_cast np i))
  have co i : 0<C (n i) := by dsimp only [C]; positivity
  have tp : 0<T := sum_pos (fun i _ => one_div_pos.mpr (v i)) univ_nonempty
  have costp : 0<cost := sum_pos (fun i _ => co i) univ_nonempty
  let g := fun i => C (n i)-F q*(1/V (n i))
  have gn i : 0≤g i := by
    dsimp only [g]; have z := (law (n i) (np i)).1; change _≤C (n i)*V (n i) at z
    apply sub_nonneg.mpr; rw [mul_one_div,div_le_iff₀ (v i)]; exact z
  have gs : (∑ i,g i)=cost-F q*T := by dsimp only [g,cost,T]; rw [sum_sub_distrib,←mul_sum]
  let e := fun i => (a i-(1/V (n i))/T)^2*V (n i)
  have en i : 0≤e i := mul_nonneg (sq_nonneg _) (v i).le
  have es : (∑ i,e i)=var-1/T := by
    have row i : e i=(a i)^2*V (n i)-(2/T)*a i+(1/T^2)*(1/V (n i)) := by
      dsimp only [e]; field_simp [(v i).ne']; ring
    simp_rw [row]; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,mass]
    change var-2/T*1+(1/T^2)*T=_; field_simp; ring
  have decomp : cost*var-F q=cost*(∑ i,e i)+(∑ i,g i)/T := by rw [es,gs]; field_simp; ring
  have ne : 0≤∑ i,e i := sum_nonneg (fun i _ => en i)
  have ng : 0≤∑ i,g i := sum_nonneg (fun i _ => gn i)
  refine ⟨sub_nonneg.mp (decomp ▸ add_nonneg (mul_nonneg costp.le ne) (div_nonneg ng tp.le)),
    ⟨?_,?_⟩⟩
  · intro eq; rw [eq,sub_self] at decomp
    have eg : (∑ i,g i)/T=0 := by linarith only [decomp,mul_nonneg costp.le ne,div_nonneg ng tp.le]
    have ee : cost*(∑ i,e i)=0 := by linarith only [decomp,eg]
    have g0 := (sum_eq_zero_iff_of_nonneg (fun i _ => gn i)).mp
      ((div_eq_zero_iff.mp eg).resolve_right tp.ne')
    have e0 := (sum_eq_zero_iff_of_nonneg (fun i _ => en i)).mp
      ((mul_eq_zero.mp ee).resolve_left costp.ne')
    constructor
    · intro i; apply (law _ (np i)).2.mp
      have z := sub_eq_zero.mp (g0 i (mem_univ i)); dsimp only [F]
      field_simp [(v i).ne'] at z; linarith only [z]
    · intro i; have z := (mul_eq_zero.mp (e0 i (mem_univ _))).resolve_right (v i).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  · rintro ⟨sizes,weights⟩
    have g0 i : g i=0 := by
      dsimp only [g]; rw [(law _ (np i)).2.mpr (sizes i)]
      dsimp only [F]; field_simp [(v i).ne']; ring
    have e0 i : e i=0 := by dsimp only [e]; rw [weights]; ring
    rw [show (∑ i,g i)=0 from sum_eq_zero (fun i _ => g0 i),
      show (∑ i,e i)=0 from sum_eq_zero (fun i _ => e0 i)] at decomp
    simp only [mul_zero,zero_div,add_zero] at decomp; exact sub_eq_zero.mp decomp

end InformationTheory

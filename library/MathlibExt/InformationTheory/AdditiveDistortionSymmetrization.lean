/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import MathlibExt.InformationTheory.LogSum
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

private lemma supportedLogSum {X : Type*} [Fintype X] (f g : X → ℝ)
    (fp : ∀ x, 0 ≤ f x) (gp : ∀ x, 0 ≤ g x) (abs : ∀ x, g x = 0 → f x = 0) :
    (∑ x,f x)*log ((∑ x,f x)/(∑ x,g x)) ≤ ∑ x,f x*log (f x/g x) := by
  classical
  let S := univ.filter (fun x => 0<g x)
  have trim (h : X → ℝ) (hz : ∀ x,g x=0 → h x=0) : (∑ x ∈ S,h x)=∑ x,h x := by
    apply sum_subset (subset_univ _);intro x _ hx
    exact hz x (le_antisymm (le_of_not_gt (fun pos => hx (mem_filter.mpr ⟨mem_univ _,pos⟩))) (gp x))
  have l := sum_mul_log_sum_div_sum_le_sum_mul_log_div S f g (fun x _ => fp x)
    (fun x hx => (mem_filter.mp hx).2)
  rwa [trim f abs,trim g (fun _ h => h),trim _ (fun x h => by simp [abs x h])] at l

/-- **Uniform inputs are worst for additive distortion on a finite abelian group.**
Take a reproduction channel $W$ for a uniform source on a finite abelian group. Average the
law of the difference between reproduction and source to obtain a noise law $q$. Adding this
noise independently to any source law $p$ preserves the uniform experiment's mean distortion
for every cost depending only on the difference. It uses no more mutual information in nats
than $W$ used for the uniform source. Thus every feasible uniform-source channel supplies a
feasible channel for each other source, without increasing either its rate or its distortion.
Zero input probabilities and zero channel entries are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.24(c), p. 551, asks to show that the uniform law
maximizes the rate–distortion function for a transitive invariant distortion. The explicit
additive-channel construction and the comparison channel by channel are proved here for
finite abelian groups. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem additive_distortion_symmetrization {X : Type*} [Fintype X] [AddCommGroup X]
    (W : X → X → ℝ) (wp : ∀ x y, 0 ≤ W x y) (wn : ∀ x, ∑ y, W x y = 1) :
    let N := (Fintype.card X:ℝ)
    let U := fun _ : X => 1/N
    let q := fun e => (∑ x,W x (x+e))/N
    let V := fun x y => q (y-x)
    let info := fun (p : X → ℝ) (T : X → X → ℝ) =>
      let m := fun y => ∑ x,p x*T x y
      (∑ x,p x*∑ y,T x y*log (T x y))-∑ y,m y*log (m y)
    (∀ x,(∀ y,0≤V x y) ∧ (∑ y,V x y)=1) ∧
      ∀ p : X → ℝ, (∀ x,0≤p x) → (∑ x,p x)=1 → info p V ≤ info U W ∧
        ∀ cost : X → ℝ, (∑ x,p x*∑ y,V x y*cost (y-x))=(∑ x,U x*∑ y,W x y*cost (y-x)) := by
  intro N U q V info
  have np : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have shift (x : X) (f : X → ℝ) : (∑ e,f (x+e))=∑ y,f y := Equiv.sum_comp (Equiv.addLeft x) f
  have sub (x : X) (f : X → ℝ) : (∑ y,f (y-x))=∑ e,f e := (Equiv.subRight x).sum_comp f
  have rows (x : X) (g : X → X → ℝ) : (∑ e,g (x+e) e)=∑ y,g y (y-x) := by
    simpa using shift x (fun y => g y (y-x))
  have qp e : 0≤q e := div_nonneg (sum_nonneg fun x _ => wp _ _) np.le
  have qn : (∑ e,q e)=1 := by
    dsimp only [q];rw [← sum_div,sum_comm];simp_rw [shift,wn];simp [N,np.ne']
  have avg (g : X → ℝ) : (∑ e,q e*g e)=∑ x,U x*∑ y,W x y*g (y-x) := by
    dsimp only [U,q];simp_rw [div_mul_eq_mul_div, sum_mul,← sum_div];rw [sum_comm]
    simp only [one_mul];congr 1;apply sum_congr rfl;intro x _;exact rows x (fun y e => W x y*g e)
  refine ⟨fun x => ⟨fun y => qp _,(sub x q).trans qn⟩,?_⟩
  intro p pp pn
  let out := fun (a : X → ℝ) (T : X → X → ℝ) y => ∑ x,a x*T x y
  have mass (a : X → ℝ) (T : X → X → ℝ) (an : ∑ x,a x=1)
      (tn : ∀ x,∑ y,T x y=1) : (∑ y,out a T y)=1 := by
    dsimp only [out];rw [sum_comm];simp_rw [← mul_sum,tn,mul_one];exact an
  have un : (∑ x,U x)=1 := by simp [U,N,np.ne']
  let m := out U W
  have mp y : 0≤m y := sum_nonneg fun x _ => mul_nonneg (one_div_pos.mpr np).le (wp _ _)
  have mn := mass U W un wn
  have den x y (h : m y=0) : W x y=0 := by
    have z := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun x => U x * W x y)
      (fun x _ => mul_nonneg (one_div_pos.mpr np).le (wp x y))).mp h x (mem_univ _)
    exact (mul_eq_zero.mp z).resolve_left (one_div_pos.mpr np).ne'
  have balance (f g : ℝ) (h : g=0 → f=0) : f*log (f/g)=f*log f-f*log g := by
    by_cases a : f=0
    · simp [a]
    · rw [log_div a (fun z => a (h z))];ring
  have col e : q e*log (q e*N) ≤ (∑ x,W x (x+e)*log (W x (x+e)/m (x+e)))/N := by
    have l := supportedLogSum (fun x => W x (x+e)) (fun x => m (x+e)) (fun x => wp _ _)
      (fun x => mp _) (fun x => den x _)
    have shiftR : (∑ x,m (x+e))=1 := by simpa only [add_comm _ e] using (shift e m).trans mn
    rw [shiftR,div_one] at l
    have k : q e*N=∑ x,W x (x+e) := div_mul_cancel₀ _ np.ne'
    apply (le_div_iff₀ np).mpr;rw [k]
    nlinarith [show q e*N*log (∑ x,W x (x+e))=(∑ x,W x (x+e))*log (∑ x,W x (x+e)) by rw [k]]
  have low : (∑ e,q e*log (q e*N)) ≤ info U W := by
    have h := sum_le_sum (s := univ) fun e _ => col e
    apply h.trans_eq
    have row x : (∑ e,W x (x+e)*log (W x (x+e)/m (x+e))) = ∑ y,W x y*log (W x y/m y) :=
      shift x (fun y => W x y*log (W x y/m y))
    rw [← sum_div,sum_comm];simp_rw [row];dsimp only [info]
    have v x y : W x y*log (W x y/m y)=W x y*log (W x y)-W x y*log (m y) := balance _ _ (den _ _)
    simp_rw [v,sum_sub_distrib];rw [sub_div, sum_div];congr 1
    · apply sum_congr rfl;intro x _;dsimp only [U];ring
    · rw [sum_comm,sum_div];apply sum_congr rfl;intro y _;rw [← sum_mul];change _=m y*log (m y)
      dsimp only [m,out,U];rw [← mul_sum];ring
  have vn x : (∑ y,V x y)=1 := (sub x q).trans qn
  let b := out p V
  have bp y : 0≤b y := sum_nonneg fun x _ => mul_nonneg (pp x) (qp _)
  have bn := mass p V pn vn
  have pos := supportedLogSum b U bp (fun _ => (one_div_pos.mpr np).le)
    (fun _ e => ((one_div_pos.mpr np).ne' e).elim)
  rw [bn,un,div_one,log_one,mul_zero] at pos
  have flog (r : ℝ) : r*log (r*N)=r*log r+r*log N := by
    by_cases h : r=0
    · simp [h]
    · rw [log_mul h np.ne'];ring
  have expb x : b x*log (b x/U x)=b x*log (b x)+b x*log N := by simpa [U] using flog (b x)
  have pos2 : 0 ≤ (∑ y,b y*log (b y)) + log N := by
    calc 0 ≤ _ := pos
         _ = _ := by simp_rw [expb];rw [sum_add_distrib,← sum_mul,bn,one_mul]
  have rowlog x : (∑ y,V x y*log (V x y))=∑ e,q e*log (q e) := sub x (fun e => q e*log (q e))
  refine ⟨le_trans ?_ low,?_⟩
  · change (∑ x,p x*∑ y,V x y*log (V x y))-(∑ y,b y*log (b y)) ≤ _
    simp_rw [rowlog,flog];rw [← sum_mul,pn,one_mul,sum_add_distrib,← sum_mul,qn,one_mul];linarith
  · intro c;rw [← avg]
    simp_rw [show ∀ x, (∑ y,V x y*c (y-x))=∑ e,q e*c e from fun x => sub x (fun e => q e*c e),
      ← sum_mul,pn,one_mul]

end InformationTheory

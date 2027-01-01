/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Simultaneous endpoint masses in repetition panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, pp. 68–70. Vadhan bounds error from second moments of repeated decisions. Here both
all-equal outcomes must fit one count law, not two independent worst-case tail bounds.
-/

@[expose] public section
namespace MathlibExt.Probability.DualUnanimityMomentWindow
open Finset

private noncomputable def dot (n : ℕ) (w f : ℕ → ℝ) := ∑ i ∈ range (n+1),w i*f i
private noncomputable def bin (j : ℕ) (x : ℝ) (i : ℕ) := if i=j then x else 0

private theorem bin_dot (n j : ℕ) (h : j ≤ n) (x : ℝ) (f : ℕ → ℝ) :
    dot n (bin j x) f=x*f j := by
  simp [dot,bin,ite_mul,mem_range.mpr (Nat.lt_succ_of_le h)]

private theorem combine (n : ℕ) (w v f : ℕ → ℝ) (a b : ℝ) :
    dot n (fun i ↦ a*w i+b*v i) f=a*dot n w f+b*dot n v f := by
  simp only [dot,add_mul,sum_add_distrib,mul_sum,mul_assoc]

private theorem bracket (n : ℕ) (r u : ℝ) (pz : 0 ≤ u) (pn : 0 < n)
    (last : u ≤ n * r) : ∃ k < n, (k : ℝ) * r ≤ u ∧ u ≤ ((k : ℝ) + 1) * r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases prev : u≤(n:ℝ)*r
    · by_cases zero : n=0
      · exact ⟨0,by omega,by simpa using pz,by simpa [zero] using last⟩
      · obtain ⟨k,h,l,v⟩ := ih (by omega) prev; exact ⟨k,by omega,l,v⟩
    · exact ⟨n,by omega,le_of_lt (lt_of_not_ge prev),by simpa only [Nat.cast_succ] using last⟩

/-- **Central count masses left after reserving the two unanimous outcomes.**
For a panel of size $n+2$, reserve masses $a,b$ at counts zero and $n+2$.
Index the central bins by $i=0,\ldots,n$ for counts $i+1$. A nonnegative
central inventory realizes specified first and second raw count moments when
the total including both endpoints is one and the following equations hold.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, pp. 68–70. Vadhan uses the second moment of a panel count. We track the two endpoint
probabilities separately. -/
def fits (n : ℕ) (a b m s : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ i≤n,0≤w i) ∧ (∑ i ∈ range (n+1),w i)=1-a-b ∧
    (∑ i ∈ range (n+1),w i*(i:ℝ))=m-b*(n+2)-(1-a-b) ∧
    (∑ i ∈ range (n+1),w i*(i:ℝ)^2)=s-b*(n+2)^2-2*(m-b*(n+2)-(1-a-b))-(1-a-b)

/-- **A lattice window decides simultaneous feasibility and supplies four central witness bins.**
Take a panel of size $n+2$ with positive $n$, nonnegative proposed endpoint
masses of sum at most one, and arbitrary proposed real raw moments. Subtract
the endpoints and shift central counts down by one. Write $r,u,v$ for their
remaining mass and unnormalized first and second moments. Zero remaining mass
requires both moments zero. Otherwise the remaining mean must lie between two
successive central indices; the lower second-moment bound is their chord and
the upper bound is the chord through zero and $n$. Whenever feasible, only
those four central bins are needed, allowing coincidences and zero weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, pp. 68–70. Vadhan exploits limits on the second moment of independent or
pairwise-independent repetitions. This is a joint feasibility statement for the two ends of a
count law. -/
theorem window (n : ℕ) (pn : 0 < n) (a b m s : ℝ) (rates : 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1) :
    let r := 1-a-b; let u := m-b*(n+2)-r; let v := s-b*(n+2)^2-2*u-r
    let ok := (r=0 ∧ u=0 ∧ v=0) ∨ (0<r ∧ ∃ k<n,
      (k:ℝ)*r≤u ∧ u≤((k:ℝ)+1)*r ∧ (2*(k:ℝ)+1)*u-k*((k:ℝ)+1)*r≤v ∧ v≤n*u)
    ((∃ w,fits n a b m s w) ↔ ok) ∧
      (ok → ∃ w k,k<n ∧ fits n a b m s w ∧ ∀ i,i≠0 → i≠n → i≠k → i≠k+1 → w i=0) := by
  classical
  intro r u v ok
  have build (h : ok) : ∃ w k,k<n ∧ fits n a b m s w ∧ ∀ i,i≠0 → i≠n → i≠k → i≠k+1 → w i=0 := by
    rcases h with ⟨hr,hu,hv⟩|⟨pr,k,hk,lo,hi,bot,top⟩
    · exact ⟨fun _ ↦ 0,0,pn,by simpa [fits] using And.intro hr.symm (And.intro hu.symm
        hv.symm),by simp⟩
    let x := ((k:ℝ)+1)*r-u; let y := u-k*r; let z := u/n
    let L := (2*(k:ℝ)+1)*u-k*((k:ℝ)+1)*r; let H := n*u
    have pN : 0<(n:ℝ) := by exact_mod_cast pn
    have px : 0≤x := sub_nonneg.mpr hi; have py : 0≤y := sub_nonneg.mpr lo
    have pu : 0≤u := (mul_nonneg (Nat.cast_nonneg k) pr.le).trans lo
    have pz : 0≤z := div_nonneg pu pN.le
    have zr : z≤r := by
      apply (div_le_iff₀ pN).mpr
      have h : (k:ℝ)+1≤n := by exact_mod_cast hk
      nlinarith only [hi,mul_nonneg (sub_nonneg.mpr h) pr.le]
    have nz : (n:ℝ)*z=u := by dsimp [z]; field_simp
    let w := fun i ↦ 1*bin k x i+1*bin (k+1) y i
    let W := fun i ↦ 1*bin 0 (r-z) i+1*bin n z i
    have low f : dot n w f=x*f k+y*f (k+1) := by rw [combine,bin_dot _ _ hk.le,bin_dot _ _ hk]; ring
    have high f : dot n W f=(r-z)*f 0+z*f n := by
      rw [combine,bin_dot _ _ (Nat.zero_le _),bin_dot _ _ le_rfl]
      ring
    obtain ⟨t,t0,t1,aff⟩ : ∃ t : ℝ,0≤t ∧ t≤1 ∧ (1-t)*L+t*H=v := by
      by_cases eq : H=L
      · exact ⟨0,le_rfl,by norm_num,by change L≤v at bot; change v≤H at top; linarith⟩
      · have d : 0<H-L := sub_pos.mpr (lt_of_le_of_ne (bot.trans top) (Ne.symm eq))
        refine ⟨(v-L)/(H-L),div_nonneg (sub_nonneg.mpr bot) d.le,?_,?_⟩
        · exact (div_le_one d).mpr (by linarith only [top])
        · field_simp; ring
    let F := fun i ↦ (1-t)*w i+t*W i
    have expr f : dot n F f=(1-t)*(x*f k+y*f (k+1))+t*((r-z)*f 0+z*f n) := by rw [combine,low,high]
    refine ⟨F,k,hk,⟨?_,?_,?_,?_⟩,?_⟩
    · intro i _; dsimp [F,w,W,bin]; have r0 := sub_nonneg.mpr zr; have t' := sub_nonneg.mpr t1
      split_ifs <;> positivity
    · have e := expr (fun _ ↦ 1)
      simp only [dot,mul_one] at e
      change (∑ i ∈ range (n+1),F i)=r
      dsimp [x,y] at e
      linear_combination e
    · have e := expr (fun i ↦ (i:ℝ))
      simp only [dot,Nat.cast_succ,Nat.cast_zero,mul_zero,zero_add] at e
      change (∑ i ∈ range (n+1),F i*(i:ℝ))=u; dsimp [x,y] at e; linear_combination e+t*nz
    · have e := expr (fun i ↦ (i:ℝ)^2); simp only [dot,Nat.cast_succ,Nat.cast_zero] at e
      change (∑ i ∈ range (n+1),F i*(i:ℝ)^2)=v
      dsimp [x,y] at e
      dsimp [L,H] at aff
      linear_combination e+aff+t*n*nz
    · intro i i0 iN ik ik'; simp [F,w,W,bin,i0,iN,ik,ik']
  refine ⟨⟨?_,fun h ↦ by obtain ⟨w,_,_,fit,_⟩ := build h; exact ⟨w,fit⟩⟩,build⟩
  rintro ⟨w,nn,hm,hu,hv⟩
  change (∑ i ∈ range (n+1),w i)=r at hm; change (∑ i ∈ range (n+1),w i*(i:ℝ))=u at hu
  change (∑ i ∈ range (n+1),w i*(i:ℝ)^2)=v at hv
  have p i (hi : i∈range (n+1)) := nn i (by simpa using hi)
  by_cases zero : r=0
  · rw [zero] at hm; have all := (sum_eq_zero_iff_of_nonneg p).mp hm
    have flat (f : ℕ → ℝ) : (∑ i ∈ range (n+1),w i*f i)=0 := sum_eq_zero fun i hi ↦ by rw [all
        i hi,zero_mul]
    exact Or.inl ⟨zero,hu.symm.trans (flat _),hv.symm.trans (flat _)⟩
  have pr : 0<r := by
    apply lt_of_le_of_ne _ (Ne.symm zero)
    dsimp [r]; linarith only [rates.2.2]
  have pu : 0≤u := hu ▸ sum_nonneg (fun i hi ↦ mul_nonneg (p i hi) (Nat.cast_nonneg i))
  have top := sum_le_sum (s:=range (n+1)) fun i hi ↦ mul_le_mul_of_nonneg_left
    (show (i:ℝ)≤n by exact_mod_cast (show i≤n by simpa using hi)) (p i hi)
  rw [hu,←sum_mul,hm] at top
  obtain ⟨k,hk,lo,hi⟩ := bracket n r u pu pn (by linarith only [top])
  refine Or.inr ⟨pr,k,hk,lo,hi,?_,?_⟩
  · have z := sum_nonneg (s:=range (n+1)) (f:=fun i ↦ w i*(i:ℝ)^2-(2*(k:ℝ)+1)*(w
      i*i)+(k*((k:ℝ)+1))*w i) (fun i ci ↦ by
        have prod : 0≤((i:ℝ)-k)*((i:ℝ)-(k+1)) := by
          rcases le_or_gt i k with h|h
          · have e : (i:ℝ)≤k := by exact_mod_cast h
            apply mul_nonneg_of_nonpos_of_nonpos <;> linarith only [e]
          · have e : (k:ℝ) + 1 ≤ i := by exact_mod_cast h
            apply mul_nonneg <;> linarith only [e]
        nlinarith only [mul_nonneg (p i ci) prod])
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,hv,hu,hm] at z; linarith only [z]
  · have z := sum_le_sum (s:=range (n+1)) fun i h ↦ mul_le_mul_of_nonneg_left
        (show (i:ℝ)^2≤n*i by
          have e : (i:ℝ)≤n := by exact_mod_cast (show i≤n by simpa using h)
          nlinarith only [mul_nonneg (sub_nonneg.mpr e) (Nat.cast_nonneg i)]) (p i h)
    simp_rw [show ∀ i : ℕ,w i*(n*i:ℝ)=n*(w i*i) by intro i; ring] at z
    rw [hv,←mul_sum,hu] at z; exact z

end MathlibExt.Probability.DualUnanimityMomentWindow

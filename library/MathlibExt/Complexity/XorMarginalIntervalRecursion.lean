/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open BooleanCube Finset Set
open scoped BigOperators

/-- **Adjoining a bit updates the entire attainable interval for XOR probabilities.**
Suppose a class of laws on existing bits realizes every odd-parity mass in $[l,u]$ and no
others. The new bit has prescribed head probability $t$ but may depend arbitrarily on the
old bits. The new odd mass ranges from the distance of $t$ to $[l,u]$ to one minus the
distance of $1-t$ to that interval, including both endpoints. For each fixed old law of
odd mass $a$, the interval is $[|a-t|,1-|a+t-1|]$. A joint extension is specified by its
mass at each old word with the new bit equal to one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, relates sign disagreement to a two-value
statistic. The exact update of the attainable odd-parity probability interval when a new bit
with prescribed marginal is appended is proved here. -/
theorem xor_marginal_interval_recursion {n : ℕ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (L : Set (BoolCube n → ℝ)) (l u : ℝ) (lo : 0 ≤ l) (order : l ≤ u) :
    let odd := fun x => cubeChi n univ x= -1
    let mass := fun (p : BoolCube n → ℝ) => ∑ x,if odd x then p x else 0
    let joint := fun (p s : BoolCube n → ℝ) => (∀ x,s x∈Icc 0 (p x)) ∧ (∑ x,s x)=t
    let xorMass := fun (p s : BoolCube n → ℝ) => ∑ x,if odd x then p x-s x else s x
    let dist := fun a => max 0 (max (l-a) (a-u))
    (∀ p∈L,(∀ x,0≤p x) ∧ (∑ x,p x)=1) → mass '' L=Icc l u →
      (∀ p∈L,{b | ∃ s,joint p s ∧ xorMass p s=b}=Icc |mass p-t| (1-|mass p+t-1|)) ∧
      {b | ∃ p∈L,∃ s,joint p s ∧ xorMass p s=b}=Icc (dist t) (1-dist (1-t)) := by
  classical
  intro odd mass joint xorMass dist laws rangeEq
  let between := fun a b : ℝ => a-t≤b ∧ t-a≤b ∧ b≤2-a-t ∧ b≤a+t
  have range a b : b∈Icc |a-t| (1-|a+t-1|) ↔ between a b := by
    change |a-t|≤b ∧ b≤1-|a+t-1| ↔ _; rw [le_sub_comm,abs_le,abs_le]
    dsimp only [between]; constructor <;> intro h <;> grind
  have val p s : xorMass p s=mass p+(∑ x,s x)-2*mass s := by
    dsimp only [xorMass,mass]; simp_rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl; intro x _; split_ifs <;> ring
  have fixed p (mem : p∈L) b : (∃ s,joint p s ∧ xorMass p s=b) ↔ between (mass p) b := by
    obtain ⟨nn,tot⟩ := laws p mem
    let a := mass p
    have comp (f : BoolCube n → ℝ) : (∑ x,if odd x then 0 else f x)=(∑ x,f x)-mass f := by
      dsimp only [mass]; rw [←sum_sub_distrib]; apply sum_congr rfl; intro x _; split_ifs <;> ring
    constructor
    · rintro ⟨s,⟨bs,ms⟩,rfl⟩; rw [val,ms]
      have non : 0≤mass s := sum_nonneg fun x _ => by
        split_ifs <;> first | exact (bs x).1 | exact le_rfl
      have s1 : mass s≤mass p := sum_le_sum fun x _ => by
        split_ifs <;> first | exact (bs x).2 | exact le_rfl
      have e0 := sum_nonneg (s := univ) (fun x _ => show 0≤(if odd x then 0 else s x) by
        split_ifs <;> first | exact le_rfl | exact (bs x).1)
      have e1 : (∑ x,if odd x then 0 else s x)≤∑ x,if odd x then 0 else p x :=
        sum_le_sum fun x _ => by split_ifs <;> first | exact le_rfl | exact (bs x).2
      rw [comp,ms] at e0 e1; rw [comp,tot] at e1
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · rintro ⟨h1,h2,h3,h4⟩; let z := (a+t-b)/2
      have bounds : 0≤z ∧ z≤a ∧ 0≤t-z ∧ t-z≤1-a := by
        dsimp [z,a]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
      have splitMass (x d : ℝ) (h : 0≤x ∧ x≤d) : x/d∈Icc (0:ℝ) 1 ∧ (x/d)*d=x := by
        by_cases zero : d=0
        · have e := le_antisymm (zero ▸ h.2) h.1; simp [zero,e]
        · have pos := lt_of_le_of_ne (h.1.trans h.2) (Ne.symm zero)
          exact ⟨⟨div_nonneg h.1 pos.le,(div_le_one pos).mpr h.2⟩,div_mul_cancel₀ _ zero⟩
      have oa := splitMass z a ⟨bounds.1,bounds.2.1⟩; have ob := splitMass (t-z) (1-a) bounds.2.2
      let s := fun x => if odd x then (z/a)*p x else ((t-z)/(1-a))*p x
      have cell (c : ℝ) (h : c∈Icc (0:ℝ) 1) x : c*p x∈Icc 0 (p x) :=
        ⟨mul_nonneg h.1 (nn x),by simpa using mul_le_mul_of_nonneg_right h.2 (nn x)⟩
      have point x : s x=(z/a)*(if odd x then p x else 0)
          +((t-z)/(1-a))*(if odd x then 0 else p x) := by
        dsimp only [s]; split_ifs <;> ring
      have ms : (∑ x,s x)=t := by
        simp_rw [point,sum_add_distrib,←mul_sum,comp,tot]
        change (z/a)*a+((t-z)/(1-a))*(1-a)=t; rw [oa.2,ob.2]; ring
      have mz : mass s=z := by
        have single x : (if odd x then s x else 0)=(z/a)*(if odd x then p x else 0) := by
          dsimp only [s]; split_ifs <;> ring
        dsimp only [mass]; simp_rw [single,←mul_sum]; exact oa.2
      have feasible x : s x∈Icc 0 (p x) := by
        dsimp only [s]; split_ifs <;> first | exact cell _ oa.1 x | exact cell _ ob.1 x
      refine ⟨s,⟨feasible,ms⟩,?_⟩
      rw [val,ms,mz]; dsimp only [z,a]; ring
  refine ⟨fun p hp => Set.ext fun b => (fixed p hp b).trans (range _ _).symm,?_⟩
  ext b; constructor
  · rintro ⟨p,hp,s,ok,eq⟩; have h := (fixed p hp b).mp ⟨s,ok,eq⟩
    have inside := rangeEq ▸ (show mass p∈mass '' L from ⟨p,hp,rfl⟩)
    rcases inside with ⟨al,au⟩; rcases h with ⟨h1,h2,h3,h4⟩
    change max 0 (max (l-t) (t-u))≤b ∧ b≤1-max 0 (max (l-(1-t)) ((1-t)-u))
    rw [le_sub_comm]; simp only [max_le_iff]
    exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩
  · rintro ⟨lower,upper⟩; dsimp only [dist] at lower upper
    rw [le_sub_comm] at upper; simp only [max_le_iff] at lower upper
    let a := max l (max (b-t) (t-b))
    have prop : a∈Icc l u ∧ between a b := by
      dsimp only [a,between,Set.mem_Icc]; rcases lower with ⟨z,h1,h2⟩
      rcases upper with ⟨v,h3,h4⟩; rcases ht with ⟨t0,t1⟩
      rcases le_total (b-t) (t-b) with h|h <;>
        rcases le_total l (max (b-t) (t-b)) with g|g <;>
        simp_all only [max_eq_right,max_eq_left] <;> grind
    obtain ⟨p,hp,eq⟩ := (show a∈mass '' L from rangeEq.symm ▸ prop.1)
    exact ⟨p,hp,(fixed p hp b).mpr (eq.symm ▸ prop.2)⟩

end MathlibExt.Probability

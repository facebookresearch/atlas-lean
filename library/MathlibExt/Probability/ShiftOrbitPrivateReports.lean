/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Two-level orbit reports preserving all displacement distances

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan compares finite laws by statistical difference. The
simultaneous realization of translated comparison profiles under a likelihood-ratio cap is local.
-/

@[expose] public section

namespace MathlibExt.Probability.ShiftOrbitPrivateReports
open Finset

private def bit {I : Type*} [DecidableEq I] (S : Finset I) (i : I) : ℝ := if i∈S then 1 else 0

private theorem layers {I : Type*} [Fintype I] [DecidableEq I] (H : ℝ) (hn : 0 ≤ H) (x : I → ℝ)
    (ok : ∀ i, 0 ≤ x i ∧ x i ≤ H) :
    ∃ w : Finset I → ℝ,(∀ S,0≤w S) ∧ (∑ S,w S)=H ∧
      (∀ i,(∑ S,w S*bit S i)=x i) ∧
      ∀ i j,(∑ S,w S*|bit S i-bit S j|)=|x i-x j| := by
  classical
  generalize e : (univ.filter (fun i ↦ 0<x i)).card=n
  induction n using Nat.strong_induction_on generalizing H x with
  | ind n ih =>
    let A := univ.filter (fun i ↦ 0<x i)
    by_cases non : A.Nonempty
    · obtain ⟨k,mem,low⟩ := A.exists_min_image x non
      let t := x k; have tp : 0<t := (mem_filter.mp mem).2
      let y := fun i ↦ x i-t*bit A i
      have casesAt (i) : (i∈A ∧ t≤x i) ∨ (i∉A ∧ x i=0) := by
        by_cases h : i∈A
        · exact Or.inl ⟨h,low i h⟩
        · exact Or.inr ⟨h,le_antisymm (le_of_not_gt (fun v ↦ h (mem_filter.mpr ⟨mem_univ _,v⟩)))
            (ok i).1⟩
      have box (i) : 0≤y i ∧ y i≤H-t := by
        rcases casesAt i with ⟨h,l⟩|⟨h,z⟩
        · simp only [y,bit,ite_eq_left h,mul_one]; constructor <;> linarith only [l,(ok i).2]
        · simp [y,bit,h,z,show 0≤H-t from sub_nonneg.mpr (ok k).2]
      have smaller : (univ.filter (fun i ↦ 0<y i)).card<n := by
        rw [←e]; apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr; constructor
        · intro i hi; rcases casesAt i with hin|⟨h,z⟩
          · exact hin.1
          · have u := (mem_filter.mp hi).2; simp [y,bit,h,z] at u
        · intro eq; have h : k∈univ.filter (fun i ↦ 0<y i) := eq ▸ mem
          have v := (mem_filter.mp h).2; simp [y,bit,mem,t] at v
      obtain ⟨v,vp,sum,point,dist⟩ := ih _ smaller (H-t) (sub_nonneg.mpr (ok k).2) y box rfl
      let w := fun S ↦ v S + if S=A then t else 0
      have take (f : Finset I → ℝ) : (∑ S,w S*f S)=(∑ S,v S*f S)+t*f A := by
        simp [w,add_mul,ite_mul,sum_add_distrib]
      refine ⟨w,fun S ↦ add_nonneg (vp S) (by split_ifs <;> positivity),?_,?_,?_⟩
      · simpa [sum] using take (fun _ ↦ 1)
      · intro i; rw [take,point]; dsimp [y]; ring
      · intro i j; rw [take,dist]
        rcases casesAt i with ⟨a,ai⟩|⟨a,ai⟩ <;> rcases casesAt j with ⟨b,bj⟩|⟨b,bj⟩
        · simp [y,bit,a,b]
        · simp [y,bit,a,b,bj,abs_of_nonneg (sub_nonneg.mpr ai),abs_of_nonneg (ok i).1]
        · simp [y,bit,a,b,ai,abs_of_nonpos (sub_nonpos.mpr bj),abs_of_nonneg (ok j).1]
        · simp [y,bit,a,b,ai,bj]
    · have all (i) : x i=0 := le_antisymm (le_of_not_gt (fun v ↦ non ⟨i,mem_filter.mpr
        ⟨mem_univ _,v⟩⟩)) (ok i).1
      let w := fun S : Finset I ↦ if S=∅ then H else 0
      have take (f : Finset I → ℝ) : (∑ S,w S*f S)=H*f ∅ := by simp [w,ite_mul]
      refine ⟨w,fun S ↦ by dsimp only [w]; split_ifs <;> positivity,?_,?_,?_⟩
      · simpa using take (fun _ ↦ 1)
      · intro i; rw [take,all]; simp [bit]
      · intro i j; rw [take,all,all]; simp [bit]

private def level {G : Type*} [DecidableEq G] (r : ℝ) (S : Finset G) (i : G) :=
  1+(r-1)*bit S i

private theorem splitCol {G : Type*} [Fintype G] [Nonempty G] [DecidableEq G] (r : ℝ)
    (gt : 1 < r) (v : G → ℝ) (p : ∀ i, 0 ≤ v i) (cap : ∀ i j, v i ≤ r * v j) :
    ∃ a : Finset G → ℝ,(∀ S,0≤a S) ∧ (∀ i,(∑ S,a S*level r S i)=v i) ∧
      ∀ i j,(∑ S,a S*|level r S i-level r S j|)=|v i-v j| := by
  obtain ⟨k,_,least⟩ := univ.exists_min_image v univ_nonempty
  let m := v k; let x := fun i ↦ v i-m
  have b (i) : 0≤x i ∧ x i≤(r-1)*m := by
    refine ⟨sub_nonneg.mpr (least i (mem_univ _)),?_⟩
    dsimp [x,m]; linarith only [cap i k]
  have rp := sub_pos.mpr gt
  obtain ⟨w,pos,total,atI,dist⟩ := layers ((r-1)*m) (mul_nonneg rp.le (p k)) x b
  let a := fun S ↦ w S/(r-1)
  have A : (∑ S,a S)=m := by dsimp only [a]; rw [←sum_div,total,mul_div_cancel_left₀ _ rp.ne']
  have ew (S) : a S*(r-1)=w S := div_mul_cancel₀ _ rp.ne'
  have part (S i) : a S*level r S i = a S+w S*bit S i := by
    dsimp [level]
    rw [mul_add,mul_one,←mul_assoc,ew]
  have split (S i j) : a S*|level r S i-level r S j|=w S*|bit S i-bit S j| := by
    have eq : level r S i-level r S j=(r-1)*(bit S i-bit S j) := by dsimp [level]; ring
    rw [eq,abs_mul,abs_of_pos rp,←mul_assoc,ew]
  refine ⟨a,fun S ↦ div_nonneg (pos S) rp.le,?_,?_⟩
  · intro i; simp_rw [part]; rw [sum_add_distrib,A,atI]; dsimp [x]; ring
  · intro i j; simp_rw [split]; rw [dist]; dsimp [x]; ring_nf

/-- **A lottery of two-level orbit reporters preserves every shifted testing distance at once.**
The input is a finite abelian group and the output alphabet is finite. In each column
of the stochastic reporter, no input probability exceeds $r>1$ times any other.
For each displacement, average the distance from the output law at $i$ to that at $i+d$
over uniform $i$, using the sum of absolute differences (twice total variation). A single
lottery over subsets reproduces this whole profile. Announce the chosen subset and a
phase from the group: a phase has relative weight $r$ when its translate by the input
lands in that subset, and weight one otherwise. The resulting reporter obeys the same
cap; for *every* starting input its distance to the displaced row is now the prescribed
average. The construction preserves exact distances, not just their largest weighted
sum, and makes no symmetry assumption on the original channel or its report alphabet.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference for finite laws. Exact
realization of an entire displacement profile by translated capped reports is proved here. -/
theorem realize {G Y : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] [Fintype Y]
    (r : ℝ) (gt : 1 < r) (K : G → Y → ℝ) (pos : ∀ i y, 0 ≤ K i y)
    (row : ∀ i, ∑ y, K i y = 1) (cap : ∀ i j y, K i y ≤ r * K j y) :
    let w := fun (S : Finset G) i ↦ if i∈S then r else 1
    let Z := fun S ↦ ∑ i,w S i
    ∃ u : Finset G → ℝ,(∀ S,0≤u S) ∧ (∑ S,u S)=1 ∧
      let report := fun i (z : Finset G × G) ↦ u z.1*w z.1 (i+z.2)/Z z.1
      (∀ i,∑ y,report i y=1) ∧ (∀ i j y,report i y≤r*report j y) ∧
        ∀ i d,(∑ y,|report i y-report (i+d) y|) =
          (∑ x : G,∑ y,|K x y-K (x+d) y|)/(Fintype.card G : ℝ) := by
  classical
  intro w Z
  let N : ℝ := Fintype.card G; have np : 0<N := by dsimp [N]; positivity
  have wp (S i) : 0<w S i := by dsimp [w]; split_ifs <;> linarith
  have zp (S) : 0<Z S := sum_pos (fun i _ ↦ wp S i) univ_nonempty
  have shape (S i) : level r S i=w S i := by dsimp [level,bit,w]; split_ifs <;> ring
  choose a non points dists using fun y ↦ splitCol r gt (fun i ↦ K i y) (fun i ↦ pos i y) (fun
      i j ↦ cap i j y)
  simp_rw [shape] at points dists
  let b := fun S ↦ ∑ y,a y S; have bp (S) : 0≤b S := sum_nonneg (fun y _ ↦ non y S)
  have all (i) : (∑ S,b S*w S i)=1 := by
    dsimp [b]; simp_rw [sum_mul]; rw [sum_comm]; simpa only [points] using row i
  have norm : (∑ S,b S*Z S)=N := by
    dsimp only [Z]; simp_rw [mul_sum]; rw [sum_comm]; simp [all,N]
  let u := fun S ↦ b S*Z S/N
  have up (S) : 0≤u S := div_nonneg (mul_nonneg (bp S) (zp S).le) np.le
  have one : (∑ S,u S)=1 := by dsimp [u]; rw [←sum_div,norm,div_self np.ne']
  refine ⟨u,up,one,?_⟩; intro report
  have eq (i S j) : report i (S,j) = b S/N*w S (i+j) := by
    dsimp [report,u]
    field_simp [(zp S).ne',np.ne']
  have shift (i : G) (f : G → ℝ) : (∑ j,f (i+j))=∑ j,f j := Equiv.sum_comp (Equiv.addLeft i) f
  refine ⟨?_,?_,?_⟩
  · intro i; rw [Fintype.sum_prod_type]; simp_rw [eq,←mul_sum,shift]
    change (∑ S,b S/N*Z S)=1; convert one using 1; apply sum_congr rfl; intro S _; dsimp [u]; ring
  · intro i j y; rcases y with ⟨S,z⟩; rw [eq,eq,mul_left_comm r]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (bp S) np.le)
    dsimp [w]; split_ifs <;> nlinarith only [gt,sq_nonneg (r-1)]
  · intro i d; rw [Fintype.sum_prod_type]
    have term (S) (j : G) : |report i (S,j)-report (i+d) (S,j)| =
        b S/N*|w S (i+j)-w S ((i+j)+d)| := by
      rw [eq,eq,←mul_sub,abs_mul,abs_of_nonneg (div_nonneg (bp S) np.le),add_right_comm i d j]
    let dist := fun S x ↦ |w S x-w S (x+d)|
    have trans (S : Finset G) : (∑ j,dist S (i+j))=∑ j,dist S j := shift i (dist S)
    have fold (S) : (∑ j,|report i (S,j)-report (i+d) (S,j)|) = (∑ x,b S*dist S x)/N := by
      simp_rw [term]; change (∑ j,b S/N*dist S (i+j))=_
      rw [←mul_sum,trans,←mul_sum]; ring
    simp_rw [fold]; rw [←sum_div]; congr 1; rw [sum_comm]
    apply sum_congr rfl; intro x _; dsimp only [b]; simp_rw [sum_mul]; rw [sum_comm]
    exact sum_congr rfl (fun y _ ↦ dists y x (x+d))

end MathlibExt.Probability.ShiftOrbitPrivateReports

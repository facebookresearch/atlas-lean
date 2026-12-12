/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Robust two-workload residency with competing keys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary lookup and collisions, pp. 66–67. Vadhan discusses dictionary lookup and
collisions. The choice of one resident among competing keys and its worst-workload optimum are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OpposedWorkloadBucketResidency
open Finset

/-- **Hit mass for two opposing workloads.** For each contested bucket the probability
of retaining its first candidate is $z_i$. The two workloads respectively query its first and
second candidate. Their guaranteed unnormalized hit mass is the smaller of the two totals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary lookup and collisions, pp. 66–67. Vadhan describes lookup at a dictionary
address. This two-workload payoff is defined here. -/
noncomputable def guarantee {I : Type*} [Fintype I] (a b z : I → ℝ) :=
  min (∑ i,a i*z i) (∑ i,b i*(1-z i))

/-- **At most one fractional bucket is needed for the robust hit optimum.** Assume a nonempty finite
family of contested buckets, positive query weights for both opposing workloads, and buckets ordered
by decreasing first-to-second weight ratio. Retain the first candidate throughout a prefix, the
second after a boundary bucket, and choose the boundary probability to equalize the two hit masses.
Every optimal policy attains this same balance and makes the indicated deterministic choices at all
strict ratio comparisons with the boundary. Tied workloads may share mass. Independence of resident
choices across buckets is not required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary lookup and collisions, pp. 66–67. Vadhan studies dictionary lookups and
collisions. The two-workload worst hit mass, threshold rule and equality conditions are proved
here. -/
theorem robust (n : ℕ) [NeZero n] (a b : Fin n → ℝ) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i)
    (sort : Antitone fun i ↦ a i / b i) :
    ∃ j : Fin n,∃ t ∈ Set.Icc (0:ℝ) 1,
      let z := fun i ↦ if i < j then (1:ℝ) else if i=j then t else 0
      let A := fun v : Fin n → ℝ ↦ ∑ i,a i*v i; let B := fun v : Fin n → ℝ ↦ ∑ i,b i*(1-v i)
      A z=B z ∧ ∀ v,(∀ i,v i ∈ Set.Icc (0:ℝ) 1) → guarantee a b v≤A z ∧
        (guarantee a b v=A z ↔ A v=B v ∧
          ∀ i,(a j/b j < a i/b i → v i=1) ∧ (a i/b i < a j/b j → v i=0)) := by
  classical
  let T := ∑ i,b i; let H := fun k : ℕ ↦ ∑ i : Fin n,if i.val < k then a i+b i else 0
  have tot : 0 < T := sum_pos (fun i _ ↦ pb i) univ_nonempty
  have endp : T≤H n := by
    dsimp [H,T]; simp only [Fin.is_lt,ite_true]; rw [sum_add_distrib]
    linarith [sum_nonneg (s := univ) (fun i _ ↦ (pa i).le)]
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have last : T≤H ((n-1)+1) := by simpa [Nat.sub_add_cancel hn] using endp
  have ex : ∃ k : ℕ,T≤H (k+1) := ⟨n-1,last⟩
  let k := Nat.find ex; have stop := Nat.find_spec ex
  have kn : k < n := by have lo : k≤n-1 := Nat.find_min' ex last; omega
  let j : Fin n := ⟨k,kn⟩; have start : H k≤T := by
    by_contra! big; by_cases zero : k=0; · simpa [zero,H] using (tot.trans big)
    have eq : k-1+1=k := by omega
    have earlier := Nat.find_min' ex (show T≤H (k-1+1) by rw [eq]; exact big.le)
    change k≤k-1 at earlier; omega
  have next : H (k+1)=H k+(a j+b j) := by
    have cell (i : Fin n) : (if i.val < k+1 then a i+b i else 0)=
        (if i.val < k then a i+b i else 0)+(if i=j then a j+b j else 0) := by
      by_cases e : i=j; · subst i; simp [j]
      have ne : i.val≠k := fun h ↦ e (Fin.ext h); have h : i.val < k+1 ↔ i.val < k := by omega
      simp [e,h]
    dsimp [H]; simp_rw [cell,sum_add_distrib]; simp
  let t := (T-H k)/(a j+b j); have den := add_pos (pa j) (pb j)
  have tbox : t∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr start) den.le,
    (div_le_one den).mpr (by change T≤H (k+1) at stop; linarith)⟩
  refine ⟨j,t,tbox,?_⟩; intro z A B
  have bal : A z=B z := by
    have cell i : (a i+b i)*z i=
        (if i.val < k then a i+b i else 0)+(if i=j then (a j+b j)*t else 0) := by
      by_cases l : i < j <;> by_cases e : i=j <;> simp_all [z,j,Fin.lt_def]
    have sum : (∑ i,(a i+b i)*z i)=T := by
      simp_rw [cell,sum_add_distrib]; simp [t]; field_simp [den.ne']; ring
    dsimp [A,B,T] at *; simp_rw [add_mul,sum_add_distrib] at sum
    simp_rw [mul_sub,mul_one,sum_sub_distrib]; linarith only [sum]
  let diff := fun i ↦ b j*a i-a j*b i
  have rel i : a j/b j < a i/b i ↔ 0 < diff i := by
    rw [div_lt_div_iff₀ (pb j) (pb i)]; dsimp [diff]; constructor <;> intro h <;> linarith
  have low i : a i/b i < a j/b j ↔ diff i < 0 := by
    rw [div_lt_div_iff₀ (pb i) (pb j)]; dsimp [diff]; constructor <;> intro h <;> linarith
  have up i (p : 0 < diff i) : z i=1 := by
    have lt : i < j := by by_contra! le; exact (not_lt_of_ge (sort le)) ((rel i).mpr p)
    simp [z,lt]
  have dn i (p : diff i < 0) : z i=0 := by
    have lt : j < i := by by_contra! le; exact (not_lt_of_ge (sort le)) ((low i).mpr p)
    simp [z,lt.not_gt,lt.ne.symm]
  refine ⟨bal,?_⟩; intro v box; let gap := fun i ↦ diff i*(z i-v i)
  have non i : 0≤gap i := by
    rcases lt_trichotomy (diff i) 0 with l|e|g
    · rw [show gap i=diff i*(z i-v i) from rfl,dn i l]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg l.le (box i).1]
    · simp [gap,e]
    · simp only [gap,up i g]; exact mul_nonneg g.le (sub_nonneg.mpr (box i).2)
  have ledger : (∑ i,gap i)=b j*(A z-A v)+a j*(B z-B v) := by
    dsimp [gap,diff,A,B]; simp only [mul_sub,sub_mul,sum_sub_distrib,mul_one,mul_sum]
    simp only [← mul_assoc]; ring
  have eps := sum_nonneg (s := univ) (fun i _ ↦ non i); let h := guarantee a b v
  have hA : h≤A v := min_le_left ..; have hB : h≤B v := min_le_right ..
  have le : h≤A z := by
    by_contra! gt
    have x := mul_pos (pb j) (sub_pos.mpr (gt.trans_le hA))
    have y := mul_pos (pa j) (sub_pos.mpr (gt.trans_le hB))
    rw [← bal] at ledger; linarith only [ledger,eps,x,y]
  refine ⟨le,?_⟩; constructor
  · intro eq; change h=A z at eq; have x : 0≤b j*(A v-h) := mul_nonneg (pb j).le (sub_nonneg.mpr hA)
    have y := mul_nonneg (pa j).le (sub_nonneg.mpr hB)
    have g0 : (∑ i,gap i)=0 := by rw [← bal,← eq] at ledger; linarith only [ledger,eps,x,y]
    have av : A v=h := by
      by_contra ne; have lt := mul_pos (pb j) (sub_pos.mpr (lt_of_le_of_ne hA (Ne.symm ne)))
      rw [← bal,← eq,g0] at ledger; linarith only [ledger,lt,y]
    have bv : B v=h := by
      by_contra ne; have lt := mul_pos (pa j) (sub_pos.mpr (lt_of_le_of_ne hB (Ne.symm ne)))
      rw [← bal,← eq,g0] at ledger; linarith only [ledger,lt,x]
    refine ⟨av.trans bv.symm,?_⟩; intro i
    have each := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ non i)).mp g0 i (mem_univ _)
    constructor <;> intro lt
    · have p := (rel i).mp lt; dsimp [gap] at each; rw [up i p] at each
      exact (sub_eq_zero.mp ((mul_eq_zero.mp each).resolve_left p.ne')).symm
    · have p := (low i).mp lt; dsimp [gap] at each; rw [dn i p,zero_sub,mul_neg,neg_eq_zero] at each
      exact (mul_eq_zero.mp each).resolve_left p.ne
  · rintro ⟨eq,strict⟩; have g0 : (∑ i,gap i)=0 := by
      apply sum_eq_zero; intro i _; rcases lt_trichotomy (diff i) 0 with l|e|g
      · simp [gap,dn i l,(strict i).2 ((low i).mpr l)]
      · simp [gap,e]
      · simp [gap,up i g,(strict i).1 ((rel i).mpr g)]
    change min (A v) (B v)=A z; rw [eq,min_self]; rw [← bal,g0,eq] at ledger
    have zero : (b j+a j)*(A z-B v)=0 := by linarith only [ledger]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (add_pos (pb j) (pa j)).ne')).symm

end MathlibExt.Combinatorics.OpposedWorkloadBucketResidency

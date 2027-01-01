/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Two censored tag histograms for collision calibration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash collisions in a directory, pp. 66–67. Vadhan compares pairs of hash addresses for
equality. The two occupancy levels, heterogeneous reporting and reconstruction are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ConflictTagEfficiencyInverse
open Finset

/-- **Raw tagged conflict mass against a batch of competing keys.** The tag and
all competitors choose an address independently with the same categorical probabilities.
Report the tag exactly when at least one competitor hits its address and the sensor fires.
Conditional on this tag address and at least one hit, the sensor fires with probability $e$
independent of batch size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash collisions in a directory, pp. 66–67. Vadhan analyzes collisions between stored
addresses. This censored conflict experiment is defined here. -/
def raw (x e : ℝ) (k : ℕ) := e*x*(1-(1-x)^k)

/-- **Two conditional conflict histograms remove arbitrary positive address sensitivity.**
On a nonempty finite alphabet assume every address has positive probability and positive
report efficiency. Compare the retained tag histograms with one versus two competitors.
The ratio of histograms is proportional to two minus the address mass. Normalization
therefore recovers the source and relative efficiencies without either retained fraction.
Conversely all common positive rescalings of efficiencies preserve both normalized reports.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash collisions in a directory, pp. 66–67. Vadhan studies address collisions. The
inversion with unknown bucket sensitivities is proved here. -/
theorem identify {I : Type*} [Fintype I] (o : I) (p e : I → ℝ) (hp : ∀ i, 0 < p i)
    (he : ∀ i, 0 < e i) (norm : (∑ i, p i) = 1) :
    let hist := fun (v w : I → ℝ) k i ↦ raw (v i) (w i) k/(∑ j,raw (v j) (w j) k)
    let U := hist p e 1; let V := hist p e 2; let r := fun i ↦ V i/U i
    let c := (2*(Fintype.card I:ℝ)-1)/(∑ i,r i); let P := fun i ↦ 2-c*r i
    P=p ∧ (∀ i,(U i/(P i)^2)/(U o/(P o)^2)=e i/e o) ∧
      (∀ q f : I → ℝ,(∀ i,0 < q i) → (∀ i,0 < f i) → (∑ i,q i)=1 →
        hist q f 1=U → hist q f 2=V → q=p ∧ ∀ i,f i/f o=e i/e o) ∧
      ∀ k : ℕ,∀ t : ℝ,t≠0 → hist p (fun i ↦ t*e i) k=hist p e k := by
  classical
  intro hist U V r c P
  have inverse (q f : I → ℝ) (pq : ∀ i,0 < q i) (pf : ∀ i,0 < f i) (nq : (∑ i,q i)=1)
      (one : hist q f 1=U) (two : hist q f 2=V) :
      P=q ∧ ∀ i,(U i/(P i)^2)/(U o/(P o)^2)=f i/f o := by
    let a := fun i ↦ f i*(q i)^2; let b := fun i ↦ a i*(2-q i)
    let A := ∑ i,a i; let B := ∑ i,b i
    have l i : q i ≤ 1 := nq ▸ single_le_sum (fun j _ ↦ (pq j).le) (mem_univ i)
    have ap i : 0 < a i := mul_pos (pf i) (sq_pos_of_pos (pq i))
    have bp i : 0 < b i := mul_pos (ap i) (by linarith [l i])
    let _ : Nonempty I := ⟨o⟩
    have pa : 0 < A := sum_pos (fun i _ ↦ ap i) univ_nonempty
    have pb : 0 < B := sum_pos (fun i _ ↦ bp i) univ_nonempty
    have f1 i : raw (q i) (f i) 1=a i := by dsimp [raw,a]; ring
    have f2 i : raw (q i) (f i) 2=b i := by dsimp [raw,a,b]; ring
    have u i : U i=a i/A := by rw [← one]; dsimp only [hist,A]; simp_rw [f1]
    have v i : V i=b i/B := by rw [← two]; dsimp only [hist,B]; simp_rw [f2]
    have rr i : r i=(A/B)*(2-q i) := by
      dsimp only [r]; rw [v,u]; dsimp only [b]; field_simp [pa.ne',pb.ne',(ap i).ne']
    have no : (2*(Fintype.card I:ℝ)-1)≠0 := by
      have z : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
      linarith
    have cc : c=B/A := by
      dsimp only [c]; simp_rw [rr,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,nq]
      field_simp [pa.ne',pb.ne']
    have eq : P=q := by funext i; dsimp only [P]; rw [cc,rr]; field_simp [pa.ne',pb.ne']; ring
    refine ⟨eq,?_⟩; intro i; rw [eq,u,u]; dsimp only [a]
    field_simp [pa.ne',(pq i).ne',(pq o).ne',(pf o).ne']
  obtain ⟨eq,eff⟩ := inverse p e hp he norm rfl rfl
  refine ⟨eq,eff,?_,?_⟩
  · intro q f pq pf nq u v; obtain ⟨eq',eff'⟩ := inverse q f pq pf nq u v
    exact ⟨eq'.symm.trans eq,fun i ↦ (eff' i).symm.trans (eff i)⟩
  · intro k t nz; funext i; dsimp only [hist]
    have scale j : raw (p j) (t*e j) k=t*raw (p j) (e j) k := by dsimp [raw]; ring
    simp_rw [scale,← mul_sum]; exact mul_div_mul_left _ _ nz

end MathlibExt.Combinatorics.ConflictTagEfficiencyInverse

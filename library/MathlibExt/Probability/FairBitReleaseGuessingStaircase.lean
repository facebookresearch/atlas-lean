/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Guessing a secret through a nearly fair public bit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.4, Problem 6.7, p. 206. Vadhan asks about best guessing probabilities after side information.
Here the side information must be compressed to a nearly fair single bit.
-/

@[expose] public section
namespace MathlibExt.Probability.FairBitReleaseGuessingStaircase
open Finset

/-- **Release mass and optimal binary guessing accuracy for a two-bank observation.**
The secret is fair. Given the false secret, the observation is uniformly drawn from
the heavy bank. Given the true secret, choose the light bank with probability $1-e$,
otherwise the heavy bank; conditional on a bank, the index is uniform. If a release
says yes at average rates $l,h$ in the respective banks, the two returned quantities
are its yes probability and the best probability of guessing the secret from its bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.4, Problem 6.7, p. 206. Vadhan asks about predicting a hidden value from side information.
Here the released information is a single bit subject to a balance constraint. -/
noncomputable def readout (e l h : ℝ) : ℝ × ℝ :=
  let a := (1-e)*l+e*h
  ((a+h)/2,(max a h+max (1-a) (1-h))/2)

private theorem value (e l h : ℝ) (he : e ≤ 1) :
    (readout e l h).2=(1+(1-e)*|l-h|)/2 := by
  have nn := sub_nonneg.mpr he
  rcases le_total l h with le|le
  · have a : (1-e)*l+e*h≤h := by nlinarith only [mul_nonneg nn (sub_nonneg.mpr le)]
    dsimp [readout]
    rw [max_eq_right a,max_eq_left (by linarith),abs_of_nonpos (sub_nonpos.mpr le)]; ring
  · have a : h≤(1-e)*l+e*h := by nlinarith only [mul_nonneg nn (sub_nonneg.mpr le)]
    dsimp [readout]
    rw [max_eq_left a,max_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr le)]; ring

/-- **Exact randomization beats nearly fair deterministic releases.**
Give each bank $M=2r$ possible observations with $r>0$ and $0<e<1/(2M+2)$.
For $0≤j≤r$, fix a tolerance $je/M≤τ<(j+1)e/M$ and allow output bias at most $τ$.
The greatest guessing success using a deterministic release is $1/2+(1-e)j/M$.
In contrast the greatest
success using an exactly fair randomized release is $1/(1+e)$. In particular, at the
first tolerance step every admissible deterministic bit gives no guessing advantage,
even as the randomized success tends to one when $e$ decreases to zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.4, Problem 6.7, p. 206. Vadhan's exercise asks to relate average min-entropy to best guessing
probability. The staircase concerns the additional constraint on the marginal distribution of a
public bit. -/
theorem frontier (r : ℕ) (pr : 0 < r) (e : ℝ) (pe : 0 < e)
    (small : (2 * (2 * (r : ℝ)) + 2) * e < 1) :
    let M : ℝ := 2*r
    let avg := fun f : Fin (2*r) → ℝ ↦ (∑ i,f i)/M
    let det := fun (A B : Finset (Fin (2*r))) ↦ readout e (A.card/M) (B.card/M)
    (∀ j≤r,∀ τ : ℝ,(j:ℝ)*e/M≤τ → τ<((j:ℝ)+1)*e/M →
      IsGreatest {z | ∃ A B,|(det A B).1-1/2|≤τ ∧ (det A B).2=z}
        (1/2+(1-e)*j/M)) ∧
      IsGreatest {z | ∃ f g : Fin (2*r) → ℝ,(∀ i,f i∈Set.Icc 0 1 ∧ g i∈Set.Icc 0 1) ∧
        (readout e (avg f) (avg g)).1=1/2 ∧ (readout e (avg f) (avg g)).2=z} (1/(1+e)) := by
  classical
  intro M avg det
  have rr : 0<(r:ℝ) := by exact_mod_cast pr
  have pm : 0<M := by dsimp [M]; positivity
  have count : (Fintype.card (Fin (2*r)):ℝ)=M := by simp [M]
  have c0 : 0≤M*e := mul_nonneg pm.le pe.le
  have h1 : e<1 := by change (2*M+2)*e<1 at small; nlinarith only [small,c0,pe]
  have ep : 0<1+e := by linarith
  have disp (k l : ℝ) : (readout e (k/M) (l/M)).1-1/2=(k+l-M+e*(l-k))/(2*M) := by
    dsimp [readout]; field_simp [pm.ne']; ring
  have acc (k l : ℝ) : (readout e (k/M) (l/M)).2=1/2+(1-e)*|k-l|/(2*M) := by
    rw [value _ _ _ h1.le,←sub_div,abs_div,abs_of_pos pm]; ring
  constructor
  · intro j hj τ low high
    have ca : r+j≤(univ:Finset (Fin (2*r))).card := by simp; omega
    obtain ⟨A,_,hA⟩ := (univ : Finset (Fin (2*r))).exists_subset_card_eq ca
    have cb : r-j≤(univ:Finset (Fin (2*r))).card := by simp; omega
    obtain ⟨B,_,hB⟩ := (univ : Finset (Fin (2*r))).exists_subset_card_eq cb
    have hJ : (j:ℝ)≤r := by exact_mod_cast hj
    have JA : (A.card:ℝ)=(r:ℝ)+j := by exact_mod_cast hA
    have JB : (B.card:ℝ)=(r:ℝ)-j := by rw [hB,Nat.cast_sub hj]
    have mm : M=2*(r:ℝ) := rfl
    constructor
    · refine ⟨A,B,?_,?_⟩
      · dsimp only [det]; rw [disp,JA,JB,abs_div,abs_of_pos (mul_pos (by norm_num) pm)]
        have ex : (r:ℝ)+j+(r-j)-M+e*((r-j)-(r+j))= -(2*((j:ℝ)*e)) := by rw [mm]; ring
        rw [ex,abs_neg,abs_of_nonneg (by positivity)]
        convert low using 1; field_simp
      · dsimp only [det]
        rw [acc,JA,JB,abs_of_nonneg (by linarith only [Nat.cast_nonneg j (α:=ℝ)])]; ring
    · rintro z ⟨A,B,bal,rfl⟩; let k := A.card; let l := B.card
      have ka : (k:ℝ)≤M := by
        dsimp only [M]; exact_mod_cast (show k≤2*r by simpa using card_le_univ A)
      have lb : (l:ℝ)≤M := by
        dsimp only [M]; exact_mod_cast (show l≤2*r by simpa using card_le_univ B)
      dsimp only [det] at bal ⊢
      rw [disp,abs_div,abs_of_pos (mul_pos (by norm_num) pm),div_le_iff₀ (by positivity)] at bal
      change |(k:ℝ)+l-M+e*(l-k)|≤_ at bal
      have top := (lt_div_iff₀ pm).mp high; have spec : (2*M+2)*e<1 := small
      obtain ⟨L,U⟩ := abs_le.mp bal
      have loD : -M≤(l:ℝ)-k := by linarith only [ka,Nat.cast_nonneg l (α:=ℝ)]
      have eL := mul_le_mul_of_nonneg_left loD pe.le
      have hiD : (l:ℝ)-k≤M := by linarith only [lb,Nat.cast_nonneg k (α:=ℝ)]
      have eU := mul_le_mul_of_nonneg_left hiD pe.le
      have je := mul_le_mul_of_nonneg_right hJ pe.le
      have total : k+l=2*r := by
        by_contra ne; rcases lt_or_gt_of_ne ne with below|above
        · have h : (k:ℝ)+l+1≤M := by dsimp only [M]; exact_mod_cast below
          nlinarith only [L,top,eU,spec,je,h,mm,congrArg (·*e) mm]
        · have h : M+1≤(k:ℝ)+l := by dsimp only [M]; exact_mod_cast above
          nlinarith only [U,top,eL,spec,je,h,mm,congrArg (·*e) mm]
      have htot : (k:ℝ)+l=M := by dsimp only [M]; exact_mod_cast total
      have bound : |(k:ℝ)-l|<2*((j:ℝ)+1) := by
        rw [htot,sub_self,zero_add,abs_mul,abs_of_pos pe,abs_sub_comm (l:ℝ)] at bal
        apply lt_of_mul_lt_mul_left (a:=e) _ pe.le; nlinarith only [bal,top]
      have natB : k≤r+j ∧ l≤r+j := by
        obtain ⟨L',U'⟩ := abs_lt.mp bound; constructor
        · by_contra! g; have h : (r:ℝ)+j+1≤k := by exact_mod_cast g
          linarith only [U',htot,mm,h]
        · by_contra! g; have h : (r:ℝ)+j+1≤l := by exact_mod_cast g
          linarith only [L',htot,mm,h]
      have ka' : (k:ℝ)≤r+j := by exact_mod_cast natB.1
      have lb' : (l:ℝ)≤r+j := by exact_mod_cast natB.2
      have width : |(k:ℝ)-l|≤2*j :=
        abs_le.mpr ⟨by linarith only [htot,mm,lb'],by linarith only [htot,mm,ka']⟩
      rw [acc]; change 1/2+(1-e)*|(k:ℝ)-l|/(2*M)≤_
      apply add_le_add_right
      calc
        (1-e)*|(k:ℝ)-l|/(2*M)≤(1-e)*(2*j)/(2*M) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left width (by linarith)) (by positivity)
        _ = _ := by ring
  · have av (c : ℝ) : avg (fun _ ↦ c)=c := by
      simp only [avg,sum_const,card_univ,nsmul_eq_mul,count]; field_simp
    have rate : e/(1+e)∈Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg pe.le ep.le,(div_le_one ep).mpr (by linarith)⟩
    refine ⟨⟨fun _ ↦ 1,fun _ ↦ e/(1+e),fun _ ↦ ⟨⟨zero_le_one,le_rfl⟩,rate⟩,?_,?_⟩,?_⟩
    · rw [av,av]; dsimp [readout]; field_simp [ep.ne']; ring
    · rw [av,av,value _ _ _ h1.le,abs_of_nonneg (sub_nonneg.mpr rate.2)]
      field_simp [ep.ne']; ring
    · rintro z ⟨f,g,box,bal,rfl⟩; let x:=avg f; let y:=avg g
      have px : 0≤x := div_nonneg (sum_nonneg (fun i _ ↦ (box i).1.1)) pm.le
      have ux : x≤1 := by
        apply (div_le_one pm).mpr
        have h := sum_le_sum (s:=univ) (fun i _ ↦ (box i).1.2); simpa [count] using h
      change ((1-e)*x+e*y+y)/2=1/2 at bal
      have eq : (x-y)*(1+e)=2*x-1 := by linear_combination -2*bal
      have absB : |x-y| * (1+e)≤1 := by
        rw [←abs_of_pos ep,←abs_mul,eq,abs_le]; constructor <;> linarith only [px,ux]
      rw [value _ _ _ h1.le]; change (1+(1-e)*|x-y|)/2≤1/(1+e)
      apply (le_div_iff₀ ep).mpr
      nlinarith only [mul_le_mul_of_nonneg_left absB (sub_nonneg.mpr h1.le)]

end MathlibExt.Probability.FairBitReleaseGuessingStaircase

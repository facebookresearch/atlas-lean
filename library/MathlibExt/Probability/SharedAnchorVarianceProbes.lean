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
# Variance cost of a shared probe anchor

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling an oracle, p. 24; §3.5.4, variance expansion, pp. 68–69. Vadhan analyzes the
variance of sampled scores. Reusing an anchor in squared-difference measurements and its exact
excess second moment are treated here.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedAnchorVarianceProbes
open Finset
variable {I : Type*} [Fintype I]

/-- **Squared-difference probe.** Read a score at an anchor and at an independent
comparison point. For iid draws its expectation is twice the score variance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling an oracle, p. 24; §3.5.4, variance expansion, pp. 68–69. Vadhan discusses
sampling scores and their variance. Pairwise squared differences are the readout used here. -/
noncomputable def probe (f : I → ℝ) (i j : I) := (f i-f j)^2

/-- **Exact price of sharing an anchor.** Draw all distinct samples mutually independently with
common law $p$. Two squared-difference probes use $A,J,K$ for the pairs $(A,J)$ and $(A,K)$, sharing
the first anchor, or $A,J,L,K$ for $(A,J)$ and $(L,K)$. The expected sum is the same, but the second
moment increases by twice the variance of the squared centered score of one draw. The excess
vanishes exactly when the squared centered score is constant on the support. A common positive
rescaling of both estimates preserves the comparison. All raw second moments below refer to the sum,
not the mean of the probes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling an oracle, p. 24; §3.5.4, variance expansion, pp. 68–69. Vadhan expands
variances of sampled scores. The two anchor protocols and their difference in second moments are
proved here. -/
theorem cost (p f : I → ℝ) (nn : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) :
    let E := fun (g : I → ℝ) ↦ ∑ i,p i*g i
    let d := probe f; let m := E f; let a := fun i ↦ (f i-m)^2; let v := E a
    let share := fun (h : ℝ → ℝ) ↦ E fun i ↦ E fun j ↦ E fun k ↦ h (d i j+d i k)
    let fresh := fun (h : ℝ → ℝ) ↦ E fun i ↦ E fun j ↦ E fun l ↦ E fun k ↦ h (d i j+d l k)
    share id=fresh id ∧ fresh id=4*v ∧
      share (fun z ↦ z^2)-fresh (fun z ↦ z^2)=2*E (fun i ↦ (a i-v)^2) ∧
      (share (fun z ↦ z^2)=fresh (fun z ↦ z^2) ↔ ∀ i,0<p i → a i=v) := by
  intro E d m a v share fresh
  have con (c : ℝ) : E (fun _ ↦ c)=c := by dsimp [E]; rw [← sum_mul,mass,one_mul]
  have add (g h : I → ℝ) : E (fun i ↦ g i+h i)=E g+E h := by
    dsimp [E]; simp_rw [mul_add,sum_add_distrib]
  have mul (c : ℝ) (g : I → ℝ) : E (fun i ↦ c*g i)=c*E g := by
    dsimp [E]; rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
  have sub (g h : I → ℝ) : E (fun i ↦ g i-h i)=E g-E h := by
    dsimp [E]; simp_rw [mul_sub,sum_sub_distrib]
  have square (c : ℝ) (g : I → ℝ) : E (fun i ↦ (c+g i)^2)=c^2+2*c*E g+E (fun i ↦ (g i)^2) := by
    have eq i : (c+g i)^2=c^2+(2*c)*g i+(g i)^2 := by ring
    simp_rw [eq,add,con,mul]
  have cen (c : ℝ) : E (fun i ↦ (f i-c)^2)=E (fun i ↦ (f i)^2)-2*c*m+c^2 := by
    have eq i : (f i-c)^2=(f i)^2-2*c*f i+c^2 := by ring
    simp_rw [eq,add,sub,con,mul]; rfl
  have raw : E (fun i ↦ (f i)^2)=v+m^2 := by
    have h := cen m; change v=_ at h; linarith
  have first i : E (d i)=a i+v := by
    change E (fun j ↦ (f i-f j)^2)=_
    have flip j : (f i-f j)^2=(f j-f i)^2 := by ring
    simp_rw [flip]; rw [cen,raw]; dsimp only [a]; ring
  have two : E (fun i ↦ E (d i))=2*v := by simp_rw [first,add,con]; change v+v=_; ring
  let B := fun i ↦ E (fun k ↦ (d i k)^2)
  have s1 : share id=4*v := by
    dsimp only [share,id]; simp_rw [add,con,first,add,con]; change (v+v)+(v+v)=_; ring
  have f1 : fresh id=4*v := by dsimp only [fresh,id]; simp_rw [add,con,two]; ring
  have ss : share (fun z ↦ z^2)=2*E B+2*E (fun i ↦ (a i+v)^2) := by
    dsimp only [share]; simp_rw [square,add,con];
    have piece i : E (fun j ↦ 2*d i j*E (d i))=(2*E (d i))*E (d i) := by
      have comm j : 2*d i j*E (d i)=2*E (d i)*d i j := by ring
      simp_rw [comm,mul]
    simp_rw [piece]; simp_rw [first];
    have cc i : 2*(a i+v)*(a i+v)=2*(a i+v)^2 := by ring
    simp_rw [cc,mul]; dsimp only [B]; ring
  have ff : fresh (fun z ↦ z^2)=2*E B+2*(2*v)^2 := by
    dsimp only [fresh]; simp_rw [square,add,con,mul,two]
    have adj i j : 2*d i j*(2*v)=(4*v)*d i j := by ring
    simp_rw [adj,mul,two]; dsimp only [B]; ring
  have gap : E (fun i ↦ (a i+v)^2)- (2*v)^2=E (fun i ↦ (a i-v)^2) := by
    have cell i : (a i+v)^2=(a i-v)^2+4*v*a i := by ring
    simp_rw [cell,add,mul]; change _+4*v*v-_= _; ring
  refine ⟨s1.trans f1.symm,f1,by linarith,?_⟩
  have eq : share (fun z ↦ z^2)=fresh (fun z ↦ z^2) ↔ E (fun i ↦ (a i-v)^2)=0 := by
    constructor <;> intro h <;> linarith
  rw [eq]; constructor
  · intro z i h; have t := (sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (nn j) (sq_nonneg (a j-v)))).mp z i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp t).resolve_left h.ne'))
  · intro h; apply sum_eq_zero; intro i _; by_cases z : p i=0; · simp [z]
    change p i*(a i-v)^2=0; rw [h i (lt_of_le_of_ne (nn i) (Ne.symm z))]; ring

end MathlibExt.Probability.SharedAnchorVarianceProbes

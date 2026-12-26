/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Hypergeometric
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset ProbabilityTheory
open scoped BigOperators

private lemma factorialMoment (N h k r : ℕ) (hh : h ≤ N) (hk : k ≤ N) (rr : r ≤ k) :
    (∑ j : Fin (k+1),hypergeometricReal N h k j.val*(j.val.choose r:ℝ))=
      (h.choose r:ℝ)*((N-r).choose (k-r):ℝ)/N.choose k := by
  classical
  have row (j : Fin (k+1)) := hypergeometricReal_of_le (N := N) (K := h) (Nat.le_of_lt_succ j.isLt)
  simp_rw [row,div_mul_eq_mul_div,←sum_div]; congr 1
  suffices nat : (∑ j : Fin (k+1),h.choose j.val*(N-h).choose (k-j.val)*j.val.choose r)=
      h.choose r*(N-r).choose (k-r) by exact_mod_cast nat
  rw [Fin.sum_univ_eq_sum_range (fun j => h.choose j*(N-h).choose (k-j)*j.choose r)]
  have size : k+1=r+(k-r+1) := by omega
  rw [size,sum_range_add]
  have first : (∑ i∈range r,h.choose i*(N-h).choose (k-i)*i.choose r)=0 := by
    apply sum_eq_zero; intro j inR; simp [Nat.choose_eq_zero_of_lt (mem_range.mp inR)]
  rw [first,zero_add]; by_cases small : h<r
  · rw [Nat.choose_eq_zero_of_lt small,zero_mul]; apply sum_eq_zero; intro j _
    rw [Nat.choose_eq_zero_of_lt (show h<r+j by omega),zero_mul,zero_mul]
  · have each j : h.choose (r+j)*(N-h).choose (k-(r+j))*(r+j).choose r=
        h.choose r*((h-r).choose j*(N-h).choose (k-r-j)) := by
      rw [mul_right_comm _ _ ((r+j).choose r),Nat.choose_mul (show r≤r+j by omega)]
      simp [show k-(r+j)=k-r-j by omega,mul_assoc]
    simp_rw [each,←mul_sum]; congr 1
    have v := Nat.add_choose_eq (h-r) (N-h) (k-r)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (h-r).choose i*(N-h).choose j),
      show h-r+(N-h)=N-r by omega] at v; exact v.symm

/-- **A fixed-size subsample count estimates without bias exactly the targets spanned by low
factorial counts.**
Draw $k$ of $N$ binary items uniformly without replacement and retain only the sample head
count $J$. A target depending on the full head count $h$ has an unbiased estimator based on
$J$ exactly when it is a real combination of $\binom{h}{r}$ for $0\le r\le k$. Such an
estimator is unique. The sample statistic $\binom{J}{r}$ has expectation $\binom{h}{r}$
times $\binom{N-r}{k-r}/\binom Nk$, including $k=0$ and the complete census. With $k<N$
no count statistic is unbiased for the indicator that all $N$ items are heads.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a–b), pp. 239–240, discusses bit counts, permutation paths
and restrictions. The exact space of targets with an unbiased count statistic for fixed-size
sampling without replacement is proved here. -/
theorem subsample_count_unbiased_estimable (N k : ℕ) (hk : k ≤ N) :
    let E := fun (g : Fin (k+1) → ℝ) (h : Fin (N+1)) =>
      ∑ j,hypergeometricReal N h.val k j.val*g j
    let F := fun (c : Fin (k+1) → ℝ) (h : Fin (N+1)) => ∑ r,c r*(h.val.choose r.val:ℝ)
    let t := fun r : Fin (k+1) => (((N-r.val).choose (k-r.val):ℝ)/(N.choose k:ℝ))
    (∀ h r,E (fun j => (j.val.choose r.val:ℝ)) h=(h.val.choose r.val:ℝ)*t r) ∧
      Function.Injective E ∧ (∀ f : Fin (N+1) → ℝ,(∃ c,F c=f) ↔ ∃ g,E g=f) ∧
      (k<N → ¬∃ g,∀ h : Fin (N+1),E g h=if h.val=N then 1 else 0) := by
  classical
  intro E F t
  have mom (h : Fin (N+1)) (r : Fin (k+1)) : E (fun j => (j.val.choose r.val:ℝ)) h=
      (h.val.choose r.val:ℝ)*t r := by
    change (∑ _,_)=_
    rw [factorialMoment N h.val k r.val (Nat.le_of_lt_succ h.isLt) hk
      (Nat.le_of_lt_succ r.isLt)]; dsimp only [t]; ring
  let L : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ) := {
    toFun := fun c j => ∑ r,c r*(j.val.choose r.val:ℝ)
    map_add' := fun a b => by funext j; simp [add_mul,sum_add_distrib]
    map_smul' := fun s a => by funext j; simp [mul_assoc,mul_sum] }
  have triangular (c : Fin (k+1) → ℝ)
      (z : ∀ j : Fin (k+1),(∑ r,c r*(j.val.choose r.val:ℝ))=0) : c=0 := by
    funext r; induction r using WellFoundedLT.induction with
    | ind r ih =>
      have eq := z r; rw [sum_eq_single r] at eq
      · simpa using eq
      · intro j _ ne; rcases lt_or_gt_of_ne ne with lt|gt
        · rw [ih j lt]; simp
        · rw [Nat.choose_eq_zero_of_lt gt]; simp
      · simp
  have linj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    (fun c z => triangular c (fun j => congrFun z j)))
  have onto := (LinearMap.injective_iff_surjective (f := L)).mp linj
  have transfer c : E (L c)=F (fun r => c r*t r) := by
    funext (h : Fin (N+1)); dsimp only [E,F]
    change (∑ j : Fin (k+1),hypergeometricReal N h.val k j.val*
      (∑ r : Fin (k+1),c r*(j.val.choose r.val:ℝ)))=_
    simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro r _
    simp_rw [mul_left_comm (hypergeometricReal ..),←mul_sum]; change c r*E _ h=_; rw [mom]; ring
  have tp r : 0<t r := div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_pos.mpr (Nat.choose_pos hk))
  have injF : Function.Injective F := by
    intro u v eq; apply linj; funext i
    exact congrFun eq (⟨i.val,by omega⟩ : Fin (N+1))
  refine ⟨mom,?_,?_,?_⟩
  · intro u v eq; obtain ⟨a,rfl⟩ := onto u; obtain ⟨b,rfl⟩ := onto v
    rw [transfer,transfer] at eq; have weights := injF eq
    congr 1; funext r
    exact mul_right_cancel₀ (tp r).ne' (congrFun weights r)
  · intro target; constructor
    · rintro ⟨c,rfl⟩; refine ⟨L (fun r => c r/t r),?_⟩
      rw [transfer]; congr 1; funext r; exact div_mul_cancel₀ _ (tp r).ne'
    · rintro ⟨g,eq⟩; obtain ⟨c,rfl⟩ := onto g; exact ⟨_,(transfer c).symm.trans eq⟩
  · rintro lt ⟨g,e⟩; obtain ⟨c,rfl⟩ := onto g
    have h := fun h => (congrFun (transfer c) h).symm.trans (e h)
    let b := fun r => c r*t r
    have zero : b=0 := triangular b (fun j => by
      let i : Fin (N+1) := ⟨j.val,by omega⟩
      have ne : i.val≠N := by dsimp only [i]; omega
      simpa only [ite_eq_right ne] using h i)
    have last := h (Fin.last N); change F b (Fin.last N)=_ at last
    simp [zero,F] at last

end MathlibExt.Probability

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
# Calibration from delayed pair-hit queries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials from a finite domain, pp. 24–25. Vadhan considers independent numerical
sampling. The common setup delay, pair-hit times and inverse test are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairHitSharedOverheadCalibration
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Mean delayed time to hit either member of a pair.** Pay a common nonnegative
setup cost, then draw independently from the same law $p$, assuming $p_i+p_j>0$ for the
queried pair. For distinct labels their success masses add, and
the waiting time counting the successful draw has the reciprocal of that sum as its mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials from a finite domain, pp. 24–25. Vadhan considers independent finite
samples. The delayed pair-hit experiment is defined here. -/
noncomputable def wait (p : I → ℝ) (a : ℝ) (i j : I) := a+1/(p i+p j)

/-- **A common setup delay and a normalized source are jointly identifiable.**
On at least three labels assume every source atom is strictly positive. The candidate delay
must be nonnegative and must be the unique root, below all distinct-pair times, of the ordered
reciprocal sum
equal to $2(n-1)$, where $n$ is the alphabet size. After subtracting that delay, the
reciprocal row sum is $1+(n-2)p_i$. Testing the resulting
positive candidate at every pair is necessary and sufficient. With two labels the source
is invisible even for known delay. Symmetry need not be assumed of the proposed data.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials from a finite domain, pp. 24–25. Vadhan uses independent samples. The
data test and the sharp two-label obstruction are proved here. -/
theorem calibrate (M : I → I → ℝ) (many : 3 ≤ Fintype.card I) :
    let n : ℝ := Fintype.card I
    let row := fun a i ↦ ∑ j ∈ univ.erase i,1/(M i j-a)
    let root := fun a ↦ (∀ i j,i≠j → a < M i j) ∧ (∑ i,row a i)=2*(n-1)
    let src := fun a i ↦ (row a i-1)/(n-2)
    let fit := fun a (p : I → ℝ) ↦ 0 ≤ a ∧ (∀ i,0 < p i) ∧ (∑ i,p i)=1 ∧
      ∀ i j,i≠j → wait p a i j=M i j
    (∀ a p,fit a p ↔ 0 ≤ a ∧ root a ∧ p=src a ∧ (∀ i,0 < src a i) ∧
      ∀ i j,i≠j → src a i+src a j=1/(M i j-a)) ∧
      (∀ a b,root a → root b → a=b) ∧
      ∃ p q : Bool → ℝ,p≠q ∧ (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧
        (∀ i,0 < p i ∧ 0 < q i) ∧ ∀ i j,i≠j → wait p 0 i j=wait q 0 i j := by
  classical
  intro n row root src fit
  have large : (3:ℝ) ≤ n := by dsimp only [n]; exact_mod_cast many
  have nz : n-2≠0 := by linarith
  refine ⟨?_,?_,?_⟩
  · intro a p; constructor
    · rintro ⟨cost,pos,total,eq⟩
      have val i j (ne : i≠j) : M i j-a=1/(p i+p j) := by rw [← eq i j ne]; dsimp [wait]; ring
      have pair i j (ne : i≠j) : 1/(M i j-a)=p i+p j := by rw [val i j ne]; simp
      have atRow i : row a i=(n-2)*p i+1 := by
        dsimp [row]
        rw [sum_congr rfl (fun j hj ↦ pair i j (mem_erase.mp hj).1.symm),sum_add_distrib,
          sum_erase_eq_sub (f := p) (mem_univ i),total,sum_const,card_erase_of_mem (mem_univ i),
          card_univ,nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ Fintype.card I)]; dsimp [n]; push_cast; ring
      have source : p=src a := by funext i; dsimp [src]; rw [atRow]; field_simp; ring
      have delay i j (ne : i≠j) : a < M i j :=
        sub_pos.mp ((val i j ne) ▸ one_div_pos.mpr (add_pos (pos i) (pos j)))
      refine ⟨cost,⟨delay,?_⟩,source,source ▸ pos,?_⟩
      · simp_rw [atRow,sum_add_distrib,← mul_sum,total,mul_one,sum_const,card_univ,nsmul_eq_mul]
        dsimp [n]; ring
      · intro i j ne; rw [← source]; exact (pair i j ne).symm
    · rintro ⟨cost,h,rfl,pos,eq⟩; refine ⟨cost,pos,?_,?_⟩
      · dsimp [src]; rw [← sum_div,sum_sub_distrib,h.2,sum_const,card_univ,nsmul_eq_mul]
        change (2*(n-1)-n*1)/(n-2)=1; field_simp; ring
      · intro i j ne; dsimp [wait]; rw [eq i j ne,one_div_one_div]; ring
  · have lt {a b} (A : root a) (B : root b) (ab : a < b) : False := by
      have grow i : row a i < row b i := by
        apply sum_lt_sum_of_nonempty
        · apply card_pos.mp; rw [card_erase_of_mem (mem_univ _),card_univ]; omega
        · intro j hj; have ne := (mem_erase.mp hj).1.symm
          exact one_div_lt_one_div_of_lt (sub_pos.mpr (B.1 i j ne)) (by linarith)
      have non : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ]; omega)
      have e := sum_lt_sum_of_nonempty non (fun i _ ↦ grow i); rw [A.2,B.2] at e; exact e.false
    intro a b A B; rcases lt_trichotomy a b with e|e|e
    · exact (lt A B e).elim
    · exact e
    · exact (lt B A e).elim
  · let p := fun _ : Bool ↦ (1/2:ℝ); let q := fun i : Bool ↦ if i then (1/4:ℝ) else 3/4
    refine ⟨p,q,?_,by norm_num [p,Fintype.sum_bool],by norm_num [q,Fintype.sum_bool],?_,?_⟩
    · intro eq; have e := congrFun eq true; norm_num [p,q] at e
    · intro i; cases i <;> norm_num [p,q]
    · intro i j ne; cases i <;> cases j <;> norm_num [wait,p,q] at *

end MathlibExt.Probability.PairHitSharedOverheadCalibration

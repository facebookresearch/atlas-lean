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
# Second records with the initial draw hidden

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, p. 24; §6.1.2, finite source masses, pp. 171–173. Vadhan samples
finite observations independently and describes source atoms. The anonymous record experiment and
its backwards ambiguity test are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AnonymousNextRecordCalibration
open Finset

/-- **Anonymous next-record mass.** On ordered scores $0,\ldots,n$, hide the first
draw from a strictly positive law. Repeat independent draws until a larger score arrives.
Conditional on the first score, its successor has the original law restricted to larger
scores and renormalized. The top first score instead produces a separate no-record report.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, p. 24; §6.1.2, finite source masses, pp. 171–173. Vadhan considers
independent finite sampling and source masses. This anonymous record readout is defined here. -/
noncomputable def record (n : ℕ) (p : ℕ → ℝ) (j : ℕ) :=
  p j*∑ i ∈ range j,p i/(∑ k ∈ (range (n+1)).filter (i < ·),p k)

/-- **Backward quadratic test for a hidden first draw.** For strictly positive
masses on consecutive ordered labels, the no-record probability fixes the top mass. The
positive record observations and upper tail sums give a quadratic equation for each next
unknown mass, descending from the top. Normalization, positivity, the bottom zero readout
and these equations are necessary and sufficient for a proposed law to produce the data.
Two different strictly positive three-label laws can pass the very same readout test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, p. 24; §6.1.2, finite source masses, pp. 171–173. Vadhan treats
finite sources and independent samples. The anonymous second-record inverse and its ambiguity are
proved here. -/
theorem calibrate (n : ℕ) (p r : ℕ → ℝ) (none : ℝ) (pos : ∀ j, j ≤ n → 0 < p j)
    (mass : (∑ j ∈ range (n + 1), p j) = 1) :
    let tail := fun j ↦ ∑ k ∈ (range (n+1)).filter (j < ·),p k
    (((∑ j ∈ range (n+1),p j)=1 ∧ p n=none ∧ ∀ j,j ≤ n → record n p j=r j) ↔
      p n=none ∧ r 0=0 ∧ ∀ j,j < n →
        p (j+1)*p j^2-tail j*r (j+1)*p j+tail j*p (j+1)*r j=0) ∧
      ∃ a b : Fin 3 → ℝ,(∀ i,0 < a i ∧ 0 < b i) ∧ (∑ i,a i)=1 ∧ (∑ i,b i)=1 ∧ a≠b ∧
        a 2=b 2 ∧ ∀ j,j ≤ 2 → record 2 (fun k ↦ a (Fin.ofNat 3 k)) j=
          record 2 (fun k ↦ b (Fin.ofNat 3 k)) j := by
  classical
  intro tail
  have tpos j (hj : j < n) : 0 < tail j := by
    apply sum_pos'
    · intro k hk; exact (pos k (by have e := (mem_filter.mp hk).1; simp at e; omega)).le
    exact ⟨j+1,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,pos _ (by omega)⟩
  have next j (hj : j < n) :
      p (j+1)*p j^2-tail j*(record n p (j+1))*p j+tail j*p (j+1)*(record n p j)=0 := by
    dsimp [record]; rw [sum_range_succ]; change _-tail j*(p (j+1)*(_+p j/tail j))*p j+_=0
    field_simp [(tpos _ hj).ne']; ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨_,h,e⟩; refine ⟨h,?_,?_⟩
    · rw [← e 0 (Nat.zero_le n)]; simp [record]
    · intro j hj; rw [← e j hj.le,← e _ (by omega)]; exact next j hj
  · rintro ⟨h,z,step⟩; refine ⟨mass,h,?_⟩; intro j; induction j with
    | zero => intro _; simp [record,z]
    | succ j ih =>
      intro hj; have l : j < n := by omega
      have h1 := next j l; rw [ih l.le] at h1
      have eq : tail j*p j*(record n p (j+1)-r (j+1))=0 := by linear_combination step j l-h1
      have nz := (mul_pos (tpos j l) (pos j l.le)).ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)
  · let a : Fin 3 → ℝ := ![1/3,1/3,1/3]; let b : Fin 3 → ℝ := ![1/2,1/6,1/3]
    refine ⟨a,b,?_,?_,?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num [a,b]
    · norm_num [Fin.sum_univ_three,a]
    · norm_num [Fin.sum_univ_three,b]
    · intro h; have eq := congrFun h 0; norm_num [a,b] at eq
    · rfl
    · intro j hj; interval_cases j <;> norm_num [record,a,b,sum_range_succ,Finset.sum_filter,
        Fin.ofNat]

end MathlibExt.Probability.AnonymousNextRecordCalibration

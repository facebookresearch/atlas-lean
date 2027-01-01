/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Origin replay at two observation horizons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, pp. 35–37; §4.3, Lemma 4.30, squaring, p. 106. Vadhan composes walk
transitions by matrix multiplication. The origin-replay model, diagonal witness and inverse are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OriginReplayWalkAcceleration
open Finset Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Endpoint table of a recorder that may replay the origin.** With common
probability $s$ it returns the endpoint of the supplied walk; on every other run it
returns the starting site, regardless of the actual endpoint or elapsed time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, pp. 35–37; §4.3, Lemma 4.30, squaring, p. 106. Vadhan gives the
finite transition-table description of a walk. The origin-replay readout is defined here. -/
def replay (s : ℝ) (P : Matrix I I ℝ) := (1 : Matrix I I ℝ)+s • (P-1)

/-- **Two endpoint horizons identify origin replay for every nonidentity stochastic kernel.**
Take a nonnegative finite transition table of row mass one and a strictly positive
reporting fraction common to both horizons. If the kernel is not the identity, there is
a strictly positive diagonal second difference between the two recorded horizons and the
origin table. At any such site a ratio identifies the reporting fraction, hence every
kernel entry. For an identity kernel the fraction has no effect at either horizon.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, pp. 35–37; §4.3, Lemma 4.30, squaring, p. 106. Vadhan uses the
square of the walk matrix for two steps. The diagonal calibration and its only exceptional kernel
are proved here. -/
theorem recover (P : Matrix I I ℝ) (s : ℝ) (ps : 0 < s) (nn : ∀ i j, 0 ≤ P i j)
    (rows : ∀ i, (∑ j, P i j) = 1) :
    let A := replay s P; let B := replay s (P*P); let H := A-1
    let W := fun i ↦ B i i-2*A i i+1
    ((∃ i,0 < W i) ↔ P≠1) ∧
      (∀ i,0 < W i → let g := (H*H) i i/W i
        g=s ∧ ∀ j k,P j k=(1 : Matrix I I ℝ) j k+H j k/g) ∧
      ∀ r : ℝ,replay r (1 : Matrix I I ℝ)=1 := by
  classical
  intro A B H W
  let D := P-1
  have h : H=s • D := by dsimp only [H,A,replay,D]; abel
  have mul : D*D=P*P-P-P+1 := by dsimp only [D]; noncomm_ring
  have diag i : W i=s*(D*D) i i := by
    rw [mul]; dsimp [W,A,B,replay,Matrix.one_apply]; simp only [ite_true]; ring
  have acceleration i : (H*H) i i=s*W i := by rw [h,Matrix.smul_mul,Matrix.mul_smul,diag]; rfl
  have diagPos i (neq : P i i≠1) : 0 < W i := by
    rw [diag]; apply mul_pos ps; rw [Matrix.mul_apply,← sum_erase_add _ _ (mem_univ i)]
    have non : 0 ≤ ∑ k ∈ univ.erase i,D i k*D k i := by
      apply sum_nonneg; intro k hk; have ki := (mem_erase.mp hk).1
      simpa [D,Matrix.one_apply,ki,Ne.symm ki] using mul_nonneg (nn i k) (nn k i)
    apply add_pos_of_nonneg_of_pos non; simp only [D,Matrix.sub_apply,Matrix.one_apply_eq]
    exact mul_self_pos.mpr (sub_ne_zero.mpr neq)
  refine ⟨⟨?_,?_,⟩,?_,?_⟩
  · rintro ⟨i,wi⟩ eq; have d : D=0 := by simp [D,eq]
    rw [diag,d] at wi; simp at wi
  · intro neq; by_contra! no; apply neq; ext i j
    have one : P i i=1 := by by_contra h; exact (no i).not_gt (diagPos i h)
    by_cases eq : i=j
    · subst j; simpa using one
    · have row := rows i; rw [← sum_erase_add _ _ (mem_univ i),one] at row
      have z : (∑ k ∈ univ.erase i,P i k)=0 := by linarith
      have e := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ nn i k)).mp z j
        (mem_erase.mpr ⟨Ne.symm eq,mem_univ j⟩)
      simpa [Matrix.one_apply,eq] using e
  · intro i pos g; have gs : g=s := (div_eq_iff pos.ne').mpr (acceleration i)
    refine ⟨gs,?_⟩; intro j k; rw [gs,h]; change _=_+s*(P j k-_)/s; field_simp [ps.ne']; ring
  · intro r; simp [replay]

end MathlibExt.Probability.OriginReplayWalkAcceleration

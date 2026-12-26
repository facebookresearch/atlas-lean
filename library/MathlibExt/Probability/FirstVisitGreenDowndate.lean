/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Occupation before first arrival at a new exit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and walk transition rows, pp. 35–36. Vadhan defines graph-walk hitting
time via a probability threshold. The transient-matrix update and new exit formula are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.FirstVisitGreenDowndate
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Schur complement of the marked entry.** For a real matrix $G$ indexed by `Option V`,
`avoid G i j` is `G (some i) (some j) - G (some i) none / G none none * G none (some j)`,
the Schur complement of the `none` entry of $G$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and walk transition rows, pp. 35–36. Vadhan defines a walk by its
transition matrix. This Schur complement is defined here.
-/
noncomputable def avoid (G : Matrix (Option V) (Option V) ℝ) (i j : V) :=
  G (some i) (some j)-G (some i) none/G none none*G none (some j)

/-- **Block inverse after removing a marked index.** Let $P$ be a real square matrix indexed
by `Option V`, with `none` the marked index, and let $G$ be a two-sided inverse of $1-P$ with
nonnegative entries and `0 < G none none`. Then `avoid G` is a two-sided inverse of the block
of $1-P$ on the indices `some i`. For every $i$,
`∑ j, avoid G i j * P (some j) none = G (some i) none / G none none`. For all $i$ and $j$,
`G (some i) (some j) - avoid G i j = (G (some i) none / G none none) * G none (some j)`, and
this difference is nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and walk transition rows, pp. 35–36. Vadhan defines a finite walk
hitting-time threshold. The matrix identities for a supplied fundamental matrix are proved here.
-/
theorem kill (P G : Matrix (Option V) (Option V) ℝ) (gp : 0 < G none none)
    (nn : ∀ i j, 0 ≤ G i j) (left : (1 - P) * G = 1) (right : G * (1 - P) = 1) :
    let A : Matrix V V ℝ := fun i j : V ↦ (1-P) (some i) (some j)
    let u := fun i : V ↦ P (some i) none
    let H : Matrix V V ℝ := avoid G; let hit := fun i : V ↦ G (some i) none/G none none
    A*H=1 ∧ H*A=1 ∧ (∀ i,∑ j,H i j*u j=hit i) ∧
      ∀ i j,0 ≤ hit i*G none (some j) ∧ G (some i) (some j)-H i j=hit i*G none (some j) := by
  classical
  intro A u H hit
  let v := fun j : V ↦ P none (some j)
  have lm i j := congrArg (fun M : Matrix (Option V) (Option V) ℝ ↦ M i j) left
  have rm i j := congrArg (fun M : Matrix (Option V) (Option V) ℝ ↦ M i j) right
  have ll i j : (∑ k,A i k*G (some k) (some j))-u i*G none (some j)=(1 : Matrix V V ℝ) i j := by
    simpa [A,u,Matrix.mul_apply,Fintype.sum_option,Matrix.sub_apply,Matrix.one_apply,sub_mul,
      sub_eq_add_neg,add_comm] using lm (some i) (some j)
  have lc i : (∑ k,A i k*G (some k) none)=u i*G none none := by
    have h := lm (some i) none
    simp [Matrix.mul_apply,Fintype.sum_option,Matrix.sub_apply,Matrix.one_apply] at h
    dsimp [A,u]; simp only [Matrix.one_apply,Option.some.injEq]; linarith
  have rr i j : (∑ k,G (some i) (some k)*A k j)-G (some i) none*v j=(1 : Matrix V V ℝ) i j := by
    simpa [A,v,Matrix.mul_apply,Fintype.sum_option,Matrix.sub_apply,Matrix.one_apply,mul_sub,
      sub_eq_add_neg,add_comm] using rm (some i) (some j)
  have rc j : (∑ k,G none (some k)*A k j)=G none none*v j := by
    have h := rm none (some j)
    simp [Matrix.mul_apply,Fintype.sum_option,Matrix.sub_apply,Matrix.one_apply] at h
    dsimp [A,v]; simp only [Matrix.one_apply,Option.some.injEq]; linarith
  have exit i : (∑ k,G (some i) (some k)*u k)=G (some i) none*(1-P none none) := by
    have h := rm (some i) none
    simp [Matrix.mul_apply,Fintype.sum_option,Matrix.sub_apply,Matrix.one_apply] at h
    dsimp [u]; linarith
  have marked : (∑ k,G none (some k)*u k)=G none none*(1-P none none)-1 := by
    have h := rm none none
    simp [Matrix.mul_apply,Fintype.sum_option,Matrix.sub_apply,Matrix.one_apply] at h
    dsimp [u]; linarith
  refine ⟨?_,?_,?_,?_⟩
  · ext i j; rw [Matrix.mul_apply]; dsimp only [H,avoid]; simp_rw [mul_sub,sum_sub_distrib]
    have fact k : A i k*(G (some k) none/G none none*G none (some j))=
        (A i k*G (some k) none)*(G none (some j)/G none none) := by ring
    simp_rw [fact,← sum_mul,lc]; rw [← ll]; field_simp
  · ext i j; rw [Matrix.mul_apply]; dsimp only [H,avoid]; simp_rw [sub_mul,sum_sub_distrib,
      mul_assoc,← mul_sum,rc]
    rw [← rr]; field_simp
  · intro i; dsimp only [H,avoid,hit]; simp_rw [sub_mul,sum_sub_distrib,
      mul_assoc,← mul_sum,exit,marked]
    field_simp; ring
  · intro i j; exact ⟨mul_nonneg (div_nonneg (nn ..) gp.le) (nn ..),by dsimp [H,hit,avoid]; ring⟩

end MathlibExt.Probability.FirstVisitGreenDowndate

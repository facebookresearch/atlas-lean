/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.LinearAlgebra.Matrix.BlockSolutionEquiv
import Mathlib.Tactic

/-!
# Order-independent elimination of walk states

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. Vadhan describes a graph walk and
its row evolution. Reward equations, pivot conditions and the commutation identity are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.CommutingWalkPivots
open Finset Matrix
open MathlibExt.LinearAlgebra.Matrix.BlockSolutionEquiv
variable {I : Type*}

/-- **Single-state bypass.** For an indexed transition table and a state to remove, add to
an entry the path weight through that state, summed over any number of self-loops. Only the
entries whose endpoints survive are interpreted as the new kernel. The stochastic meaning
requires a self-loop probability strictly below one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. The source gives one-step
transition matrices. This rational elimination operation is defined here. -/
noncomputable def pivot (P : I → I → ℝ) (a i j : I) := P i j + P i a*P a j/(1-P a a)

/-- **Reduced immediate reward.** For a Markov chain with `P a a < 1` and a surviving starting
state `i`, account for the expected reward at the eliminated state before exiting. This is a
reward correction, not a transition probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. The random-walk matrix is the
source setting. The affine reward correction is derived here. -/
noncomputable def reward (P : I → I → ℝ) (b : I → ℝ) (a i : I) := b i + P i a*b a/(1-P a a)

/-! ### The one-state elimination as a block Schur elimination

With survivor set `S = {j // j ≠ a}`, the equations `u = b + P u` are the block system with blocks
`1 - P_SS`, `-P_Sa`, `-P_aS` and `[1 - P_aa]`; the last block is invertible when `P a a ≠ 1`, and
`BlockSolutionEquiv.elim_iff` gives the reduced kernel, reward and recovery formula. -/

section blocks
variable [Fintype I] [DecidableEq I] (P : I → I → ℝ) (a : I)
private def blockSS : Matrix {j // j ≠ a} {j // j ≠ a} ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - P i j
private def blockSa : Matrix {j // j ≠ a} Unit ℝ := Matrix.of fun i _ => -P i a
private def blockaS : Matrix Unit {j // j ≠ a} ℝ := Matrix.of fun _ j => -P a j
private def blockaa : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1 - P a a

@[instance_reducible]
private noncomputable def blockaaInvertible (ha : P a a ≠ 1) : Invertible (blockaa P a) where
  invOf := Matrix.of fun _ _ => (1 - P a a)⁻¹
  invOf_mul_self := by
    have : 1 - P a a ≠ 0 := sub_ne_zero.mpr ha.symm
    ext; simp [blockaa, Matrix.mul_apply, this]
  mul_invOf_self := by
    have : 1 - P a a ≠ 0 := sub_ne_zero.mpr ha.symm
    ext; simp [blockaa, Matrix.mul_apply, this]

omit [Fintype I] [DecidableEq I] in
private theorem blockaa_inv (ha : P a a ≠ 1) :
    let := blockaaInvertible P a ha
    (blockaa P a)⁻¹ = Matrix.of fun _ _ => (1 - P a a)⁻¹ := by
  let := blockaaInvertible P a ha
  exact (Matrix.invOf_eq_nonsing_inv (blockaa P a)).symm

private theorem pivot_eq_schur (ha : P a a ≠ 1) (i j : {j // j ≠ a}) :
    let _ := blockaaInvertible P a ha
    pivot P a i j = (if i = j then 1 else 0) -
      schur (blockSS P a) (blockSa P a) (blockaS P a) (blockaa P a) i j := by
  let _ := blockaaInvertible P a ha
  simp only [schur, blockaa_inv P a ha]
  simp only [Matrix.sub_apply, Matrix.mul_apply, blockSS, blockaS, pivot]
  simp [blockSa]; ring

private theorem sum_erase_eq_sum_subtype {f : I → ℝ} :
    (∑ j ∈ univ.erase a, f j) = ∑ j : {j // j ≠ a}, f j :=
  sum_subtype _ (by simp) f

end blocks

/-- **Exact elimination of an affine reward equation.** On a finite state set, with real
coefficients and a pivot diagonal different from one, the original equations are equivalent
to the reduced equations away from the pivot together with a unique formula for its value.
No nonnegativity or invertibility of the entire matrix is required for this algebraic step.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. The source describes row-matrix
evolution. Elimination and recovery of the reward unknown are proved here. -/
theorem eliminate [Fintype I] [DecidableEq I] (P : I → I → ℝ) (b u : I → ℝ) (a : I)
    (ha : P a a ≠ 1) :
    let S := univ.erase a
    (∀ i, u i = b i + ∑ j, P i j*u j) ↔
      u a = (b a + ∑ j ∈ S, P a j*u j)/(1-P a a) ∧
      ∀ i ∈ S, u i = reward P b a i + ∑ j ∈ S, pivot P a i j*u j := by
  intro S
  let _ := blockaaInvertible P a ha
  have nz : 1-P a a ≠ 0 := sub_ne_zero.mpr ha.symm
  have sp i : (∑ j, P i j*u j) = (∑ j : {j // j ≠ a}, P i j*u j) + P i a*u a := by
    rw [← sum_erase_eq_sum_subtype a (f := fun j => P i j * u j)]
    exact (sum_erase_add univ _ (mem_univ a)).symm
  let x : {j // j ≠ a} → ℝ := fun j => u j
  have key := elim_iff (A := blockSS P a) (B := blockSa P a) (C := blockaS P a)
    (D := blockaa P a) (x := x) (y := fun _ => u a) (u := fun i : {j // j ≠ a} => b i)
    (v := fun _ => b a)
  have e1 : (blockSS P a *ᵥ x + blockSa P a *ᵥ (fun _ => u a) = fun i : {j // j ≠ a} => b i) ↔
      ∀ i : {j // j ≠ a}, u i = b i + ∑ j, P i j*u j := by
    rw [funext_iff]; apply forall_congr'; intro i
    simp only [Pi.add_apply, mulVec, dotProduct, blockSS, blockSa, sp, x]
    simp only [ne_eq, of_apply, univ_unique, PUnit.default_eq_unit, neg_mul, sum_neg_distrib,
      sum_const, card_singleton, one_smul, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true]
    constructor <;> intro h <;> linarith
  have e2 : (blockaS P a *ᵥ x + blockaa P a *ᵥ (fun _ => u a) = fun _ => b a) ↔
      u a = b a + ∑ j, P a j*u j := by
    rw [funext_iff]; simp only [Pi.add_apply, mulVec, dotProduct, blockaS, blockaa, sp, x]
    simp only [ne_eq, of_apply, neg_mul, sum_neg_distrib, univ_unique, PUnit.default_eq_unit,
      sum_const, card_singleton, one_smul, forall_const]
    constructor <;> intro h <;> linarith
  have e3 : (schur (blockSS P a) (blockSa P a) (blockaS P a) (blockaa P a) *ᵥ x =
      (fun i : {j // j ≠ a} => b i) - blockSa P a *ᵥ ((blockaa P a)⁻¹ *ᵥ fun _ => b a)) ↔
      ∀ i ∈ S, u i = reward P b a i + ∑ j ∈ S, pivot P a i j*u j := by
    have hs (i j : {j // j ≠ a}) :
        schur (blockSS P a) (blockSa P a) (blockaS P a) (blockaa P a) i j =
          (if i = j then 1 else 0) - pivot P a i j := by
      rw [pivot_eq_schur P a ha]; ring
    rw [funext_iff, blockaa_inv P a ha]
    simp only [mulVec, dotProduct, hs]
    simp only [Pi.sub_apply, mulVec, dotProduct, blockSa, x, S, sum_erase_eq_sum_subtype]
    constructor
    · intro h i hi
      have h' := h ⟨i, (mem_erase.mp hi).1⟩
      simp [sub_mul, sum_sub_distrib, reward, div_eq_mul_inv] at h' ⊢
      linarith
    · intro h i
      have h' := h i (mem_erase.mpr ⟨i.2, mem_univ _⟩)
      simp [sub_mul, sum_sub_distrib, reward, div_eq_mul_inv] at h' ⊢
      linarith
  have e4 : ((fun _ => u a) = (blockaa P a)⁻¹ *ᵥ ((fun _ => b a) - blockaS P a *ᵥ x)) ↔
      u a = (b a + ∑ j ∈ S, P a j*u j)/(1-P a a) := by
    rw [funext_iff, blockaa_inv P a ha]
    simp only [mulVec, dotProduct, blockaS, Pi.sub_apply, x, S, sum_erase_eq_sum_subtype]
    simp [div_eq_inv_mul]
  have e0 : (∀ i, u i = b i + ∑ j, P i j*u j) ↔
      (∀ i : {j // j ≠ a}, u i = b i + ∑ j, P i j*u j) ∧ u a = b a + ∑ j, P a j*u j :=
    ⟨fun H => ⟨fun i => H i, H a⟩, fun H i => if e : i = a then e ▸ H.2 else H.1 ⟨i, e⟩⟩
  rw [e0, ← e1, ← e2, key, e3, e4, and_comm]

/-- **Stochasticity survives an escaping pivot.** On finitely many states with nonnegative
unit-sum transition rows, removing a state with self-loop probability below one leaves finite
nonnegative rows summing to one over the other states.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. The source defines transition
probabilities. The row invariant after a rational pivot is derived here. -/
theorem stochastic [Fintype I] [DecidableEq I] (P : I → I → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1) (a : I) (ha : P a a < 1) (i : I) :
    (∀ j, 0 ≤ pivot P a i j) ∧ (∑ j ∈ univ.erase a, pivot P a i j) = 1 := by
  refine ⟨fun j ↦ add_nonneg (hp ..) (div_nonneg (mul_nonneg (hp ..) (hp ..)) (by linarith)),?_⟩
  have sp k : (∑ j ∈ univ.erase a, P k j) = 1-P k a := by
    have e := sum_erase_add univ (P k) (mem_univ a); rw [hs] at e; linarith
  unfold pivot; rw [sum_add_distrib,← sum_div,← mul_sum,sp,sp]; field_simp; ring

/-- **Two escaping pivots commute.** Let $P$ be a real table indexed by a type of states and let
$a, b$ be states (not required to be distinct) with $P_{aa} < 1$, $P_{bb} < 1$ and
$(1 - P_{aa})(1 - P_{bb}) - P_{ab}P_{ba} > 0$. Then the self-loop entry at $b$ after the pivot at
$a$ is below one, the self-loop entry at $a$ after the pivot at $b$ is below one, and for all
states $i, j$ the entry at $(i, j)$ of the pivot at $b$ of the pivot at $a$ equals the entry at
$(i, j)$ of the pivot at $a$ of the pivot at $b$. This is an identity of raw tables; its reading
as a two-state elimination of a Markov chain is `stochastic_two`, which needs $a \ne b$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. The book considers graph walks but
does not give this pivot theorem. Positivity and commutation are derived here. -/
theorem commute (P : I → I → ℝ) (a b : I) (ha : P a a < 1) (hb : P b b < 1)
    (hd : 0 < (1 - P a a) * (1 - P b b) - P a b * P b a) (i j : I) :
    pivot P a b b < 1 ∧ pivot P b a a < 1 ∧ pivot (pivot P a) b i j = pivot (pivot P b) a i j := by
  let D := (1 - P a a) * (1 - P b b) - P a b * P b a
  have left : 1-pivot P a b b = D/(1-P a a) := by unfold pivot D; field_simp; ring
  have right : 1-pivot P b a a = D/(1-P b b) := by unfold pivot D; field_simp; ring
  have pos : 0 < D := hd
  refine ⟨sub_pos.mp (left ▸ div_pos pos (sub_pos.mpr ha)),
    sub_pos.mp (right ▸ div_pos pos (sub_pos.mpr hb)),?_⟩
  unfold pivot; change _ + _ / (1-pivot P a b b) = _ + _ / (1-pivot P b a a)
  rw [left,right]; field_simp; dsimp [D]; ring

/-- **Eliminating two distinct states whose pair is exited almost surely, in either order.**
Let $P$ be a transition table on a finite set of states, with nonnegative entries and every row summing to
one. Let $a \ne b$ be states with $P_{aa} < 1$, $P_{bb} < 1$ and
$(1 - P_{aa})(1 - P_{bb}) - P_{ab}P_{ba} > 0$, and let $Q$ be the table obtained by the pivot at
$a$ followed by the pivot at $b$. Then for every state $i$: every entry $Q_{ij}$ is nonnegative,
the entries $Q_{ij}$ over the states $j$ other than $a$ and $b$ sum to one, and every $Q_{ij}$
equals the corresponding entry of the table obtained by the pivot at $b$ followed by the pivot
at $a$. For surviving endpoints $i,j$, the second pivot only reads entries between survivors
of the first pivot. On the states other than $a$ and $b$, the resulting table is the return
kernel on the survivors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the random-walk matrix, pp. 35–36. The book considers graph walks but
does not give this elimination theorem. It is derived here. -/
theorem stochastic_two [Fintype I] [DecidableEq I] (P : I → I → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1) (a b : I) (hab : a ≠ b)
    (ha : P a a < 1) (hb : P b b < 1)
    (hd : 0 < (1 - P a a) * (1 - P b b) - P a b * P b a) (i : I) :
    (∀ j, 0 ≤ pivot (pivot P a) b i j) ∧
      (∑ j ∈ (univ.erase a).erase b, pivot (pivot P a) b i j) = 1 ∧
      ∀ j, pivot (pivot P a) b i j = pivot (pivot P b) a i j := by
  have hbb := (commute P a b ha hb hd i i).1
  have nn k j : 0 ≤ pivot P a k j := (stochastic P hp hs a ha k).1 j
  have hbS : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
  have sp k : (∑ j ∈ (univ.erase a).erase b, pivot P a k j) = 1 - pivot P a k b := by
    have e := sum_erase_add (univ.erase a) (pivot P a k) hbS
    rw [(stochastic P hp hs a ha k).2] at e; linarith
  refine ⟨fun j ↦ add_nonneg (nn ..) (div_nonneg (mul_nonneg (nn ..) (nn ..)) (by linarith)),
    ?_, fun j ↦ (commute P a b ha hb hd i j).2.2⟩
  have nz : 1 - pivot P a b b ≠ 0 := by linarith
  change ∑ j ∈ _, (pivot P a i j + pivot P a i b * pivot P a b j / (1 - pivot P a b b)) = 1
  rw [sum_add_distrib, ← sum_div, ← mul_sum, sp, sp]; field_simp; ring

end MathlibExt.Probability.CommutingWalkPivots

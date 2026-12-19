/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators

/-!
# The nilpotency index of a matrix of bordered copies

A single hub is attached to the first coordinate of each of several identical blocks. The
coefficients down the hub column sum to zero, so the sum of the block vectors evolves by the
original matrix. Once that sum dies, the hub dies one step later, leaving the original matrix
to act on each block separately.
-/

open Matrix

/-- **Bordered copies with cancelling hub-column weights.**
There is one hub and there are $m$ copies of the real square matrix $N$. Its diagonal blocks
are $0,N,\ldots,N$, with zero blocks between distinct copies. In the hub row every off-diagonal
block is $e^{\mathsf T}$ for the first coordinate vector $e$. In the hub column the first block
is $(1-m)e$ and each remaining block is $e$. The paper assumes $m\ge2$.

Source: H. Bergsma, K. N. Vander Meulen and A. Van Tuyl, *Potentially nilpotent patterns and the
Nilpotent-Jacobian method*, Linear Algebra Appl. 436 (2012), no. 12, 4433–4445
(https://doi.org/10.1016/j.laa.2011.05.017), read in
[arXiv:1010.0018v1](https://arxiv.org/pdf/1010.0018v1), §2, display (2) and its equal-copy
specialization on p. 3. -/
@[expose] public def Matrix.bvtBorderedCopies (m : ℕ) {s : ℕ} [NeZero s]
    (N : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Option (Fin m × Fin s)) (Option (Fin m × Fin s)) ℝ
  | none, none => 0
  | none, some (_, j) => if j = 0 then 1 else 0
  | some (i, a), none => if a = 0 then (if i.val = 0 then 1 - (m : ℝ) else 1) else 0
  | some (i, a), some (j, b) => if i = j then N a b else 0

namespace BorderedCopies

private abbrev Idx (m s : ℕ) := Option (Fin m × Fin s)
private abbrev Vec (m s : ℕ) := Idx m s → ℝ

private def wt (m : ℕ) (i : Fin m) : ℝ := if i.val = 0 then 1 - (m : ℝ) else 1

private def leaf {m s : ℕ} (x : Vec m s) (i : Fin m) : Fin s → ℝ := fun a ↦ x (some (i, a))

private def total {m s : ℕ} (x : Vec m s) : Fin s → ℝ := ∑ i : Fin m, leaf x i

private def tip (s : ℕ) [NeZero s] : Fin s → ℝ := Pi.single 0 1

/- The hub receives the tip coordinate of every leaf. -/
private theorem hub_step {m s : ℕ} [NeZero s] (N : Matrix (Fin s) (Fin s) ℝ) (x : Vec m s) :
    ((bvtBorderedCopies m N) *ᵥ x) none = total x 0 := by
  simp [mulVec, dotProduct, Fintype.sum_option, Fintype.sum_prod_type,
    bvtBorderedCopies, ite_mul,
    total, Finset.sum_apply, leaf]

/- Each leaf evolves by `N`, with a weighted contribution from the hub at its tip. -/
private theorem leaf_step {m s : ℕ} [NeZero s] (N : Matrix (Fin s) (Fin s) ℝ) (x : Vec m s)
    (i : Fin m) : leaf (bvtBorderedCopies m N *ᵥ x) i =
      N *ᵥ leaf x i + (wt m i * x none) • tip s := by
  ext a
  by_cases ha : a = 0 <;> by_cases hi : i.val = 0 <;>
    simp [leaf, mulVec, dotProduct, Fintype.sum_option, Fintype.sum_prod_type,
      bvtBorderedCopies, ite_mul, tip, wt, ha, hi, add_comm]

private theorem sum_wt (m : ℕ) : ∑ i : Fin m, wt m i = 0 := by
  cases m with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp [wt]

/- The hub contributions cancel, so the total of the leaves evolves by `N`. -/
private theorem total_step {m s : ℕ} [NeZero s] (N : Matrix (Fin s) (Fin s) ℝ) (x : Vec m s) :
    total (bvtBorderedCopies m N *ᵥ x) = N *ᵥ total x := by
  unfold total
  simp_rw [leaf_step]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_mul, sum_wt m,
    zero_mul, zero_smul, add_zero]
  ext a
  simp [Finset.sum_apply, mulVec, dotProduct_sum]

section Powers

variable {m s q : ℕ} [NeZero s] (N : Matrix (Fin s) (Fin s) ℝ)

/- At time `2 * (q + 1)` the hub vanishes and each leaf retains only the
contribution from the hub at time `q + 1`. -/
private theorem last_power (hN : N ^ (q + 1) = 0)
    (x : Vec m s) :
    ((bvtBorderedCopies m N ^ (2 * (q + 1))) *ᵥ x) none = 0 ∧
      ∀ i, leaf ((bvtBorderedCopies m N ^ (2 * (q + 1))) *ᵥ x) i =
        (wt m i * ((N ^ q) *ᵥ total x) 0) • ((N ^ q) *ᵥ tip s) := by
  let w (t : ℕ) : Vec m s := (bvtBorderedCopies m N ^ t : Matrix (Idx m s) (Idx m s) ℝ) *ᵥ x
  have step (t : ℕ) : w (t + 1) = bvtBorderedCopies m N *ᵥ w t := by
    dsimp only [w]
    rw [pow_succ', mulVec_mulVec]
  have ht (t : ℕ) : total (w t) = (N ^ t) *ᵥ total x := by
    induction t with
    | zero => simp [w]
    | succ t ih => rw [step, total_step, ih, mulVec_mulVec, ← pow_succ']
  have hh (t : ℕ) : (w (t + 1)) none = ((N ^ t) *ᵥ total x) 0 := by
    rw [step, hub_step, ht]
  have hz (t : ℕ) : (w (q + 1 + t + 1)) none = 0 := by
    simp [hh, pow_add N (q + 1) t, hN]
  -- Once the hub is zero, each subsequent step on a leaf is just multiplication by N.
  have tail (i : Fin m) (t : ℕ) :
      leaf (w (q + 1 + t + 1)) i = (N ^ t) *ᵥ leaf (w (q + 1 + 1)) i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc (q + 1) t 1, step (q + 1 + t + 1), leaf_step, hz t, mul_zero,
        zero_smul, add_zero, ih, mulVec_mulVec, ← pow_succ']
  change (w (2 * (q + 1))) none = 0 ∧ ∀ i, leaf (w (2 * (q + 1))) i = _
  rw [show 2 * (q + 1) = q + 1 + q + 1 by omega]
  refine ⟨hz q, fun i ↦ ?_⟩
  rw [tail i q, step (q + 1), leaf_step, mulVec_add, mulVec_smul, mulVec_mulVec,
    ← pow_succ, hN, zero_mulVec, zero_add, hh]

/- Applying the last-power formula after one step produces the zero matrix. -/
private theorem upper_power (hN : N ^ (q + 1) = 0) :
    bvtBorderedCopies m N ^ (2 * (q + 1) + 1) = 0 := by
  apply Matrix.mulVec_injective
  funext x
  rw [zero_mulVec, pow_succ, ← mulVec_mulVec]
  have h := last_power N hN (bvtBorderedCopies m N *ᵥ x)
  funext j
  cases j with
  | none => exact h.1
  | some p =>
    obtain ⟨i, a⟩ := p
    have hl := h.2 i
    rw [total_step, mulVec_mulVec (total x) (N ^ q) N, ← pow_succ, hN, zero_mulVec] at hl
    simpa [leaf] using congrFun hl a

end Powers

/- The last-power formula detects a nonzero entry on leaf `1` whenever the zeroth row
and column of `N ^ q` are both nonzero. -/
private theorem star_last_pow_ne_zero {m s : ℕ} [NeZero s] (hm : 2 ≤ m)
    (N : Matrix (Fin s) (Fin s) ℝ) (q : ℕ)
    (hrow : ∃ j, (N ^ q) 0 j ≠ 0) (hcol : ∃ i, (N ^ q) i 0 ≠ 0)
    (hlast : ∀ (x : Vec m s) (i : Fin m),
      leaf (((bvtBorderedCopies m N) ^ (2 * (q + 1))) *ᵥ x) i =
        (wt m i * ((N ^ q) *ᵥ total x) 0) • ((N ^ q) *ᵥ tip s)) :
    (bvtBorderedCopies m N) ^ (2 * (q + 1)) ≠ 0 := by
  obtain ⟨j, hj⟩ := hrow
  obtain ⟨i, hi⟩ := hcol
  let b : Fin m := ⟨1, hm⟩
  let x : Vec m s
    | none => 0
    | some (k, a) => if k = b then (Pi.single j 1 : Fin s → ℝ) a else 0
  have htotal : total x = Pi.single j 1 := by
    funext a
    simp [total, Finset.sum_apply, leaf, x]
  intro hzero
  have h := congrFun (hlast x b) i
  rw [hzero, zero_mulVec, htotal, tip, mulVec_single_one, mulVec_single_one] at h
  change 0 = (wt m b * (N ^ q) 0 j) * (N ^ q) i 0 at h
  exact mul_ne_zero hj hi (by simpa [wt, b] using h.symm)

end BorderedCopies

open BorderedCopies in
/-- **Nilpotency index of a matrix of bordered copies.**
Let $m\ge2$ and let the real square matrix $N$ have nilpotency index $k$. The bordered matrix
$A_m(N)$ is nilpotent of index at most $2k+1$. If the first row and first column of $N^{k-1}$
each contain a nonzero entry, its index equals $2k+1$.

Source: H. Bergsma, K. N. Vander Meulen and A. Van Tuyl, *Potentially nilpotent patterns and the
Nilpotent-Jacobian method*, Linear Algebra Appl. 436 (2012), no. 12, 4433–4445
(https://doi.org/10.1016/j.laa.2011.05.017), read in
[arXiv:1010.0018v1](https://arxiv.org/pdf/1010.0018v1), §2, Theorem 2.3, p. 4. -/
public theorem Matrix.bvtBorderedCopies_nilpotency_index {m s : ℕ} [NeZero s] (hm : 2 ≤ m)
    (N : Matrix (Fin s) (Fin s) ℝ) (hN : IsNilpotent N) :
    let k := nilpotencyClass N
    IsNilpotent (bvtBorderedCopies m N) ∧ nilpotencyClass (bvtBorderedCopies m N) ≤ 2 * k + 1 ∧
      ((∃ j, (N ^ (k - 1)) 0 j ≠ 0) → (∃ i, (N ^ (k - 1)) i 0 ≠ 0) →
        nilpotencyClass (bvtBorderedCopies m N) = 2 * k + 1) := by
  obtain ⟨q, hq⟩ : ∃ q, nilpotencyClass N = q + 1 :=
    ⟨nilpotencyClass N - 1, by have := pos_nilpotencyClass_iff.mpr hN; omega⟩
  have hpow := (nilpotencyClass_eq_succ_iff.mp hq).1
  have hz := upper_power (m := m) N hpow
  dsimp only
  rw [hq]
  refine ⟨⟨_, hz⟩, Nat.sInf_le (s := {j : ℕ | bvtBorderedCopies m N ^ j = 0}) hz, ?_⟩
  intro hr hc
  exact nilpotencyClass_eq_succ_iff.mpr ⟨hz, star_last_pow_ne_zero hm N q hr hc
    (fun x i ↦ (last_power N hpow x).2 i)⟩

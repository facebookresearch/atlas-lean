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
import Mathlib.Tactic.Linarith

/-!
# Potential nilpotence for directly coupled block patterns

A distinguished block is coupled to the remaining blocks through their first coordinates. The
return weights sum to zero. Under iteration the outer-block sum, then the distinguished vector,
then each outer vector separately dies in at most the input nilpotency index many steps.
-/

open Matrix

namespace Matrix

/-- **Directly coupled copies of a square matrix.**
There are $m$ copies of $N$ on the diagonal for $m\ge3$. Let $L=ee^{\mathsf T}$ for the first
coordinate vector $e$. The distinguished block row has $L$ in every off-diagonal position. In
the distinguished block column the first outer block is $(2-m)L$ and all others are $L$. No
two distinct outer blocks are coupled.

Source: H. Bergsma, K. N. Vander Meulen and A. Van Tuyl, *Potentially nilpotent patterns and the
Nilpotent-Jacobian method*, Linear Algebra Appl. 436 (2012), no. 12, 4433–4445
(https://doi.org/10.1016/j.laa.2011.05.017), read in
[arXiv:1010.0018v1](https://arxiv.org/pdf/1010.0018v1#page=5), §3, p. 5, second block display before
Lemma 3.1. -/
@[expose] public def bvtCoupledCopies (m : ℕ) {s : ℕ} [NeZero s] (N : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Option (Fin (m - 1)) × Fin s) (Option (Fin (m - 1)) × Fin s) ℝ
  | (none, a), (none, b) => N a b
  | (none, a), (some _, b) => if a = 0 ∧ b = 0 then 1 else 0
  | (some i, a), (none, b) =>
    if a = 0 ∧ b = 0 then (if i.val = 0 then 2 - (m : ℝ) else 1) else 0
  | (some i, a), (some j, b) => if i = j then N a b else 0

/-- **Zero–nonzero pattern of the directly coupled copies.**
Each diagonal block carries the input pattern. Between the distinguished block and an outer
block only the two first coordinates are joined, in both directions. There are no other edges.

Source: H. Bergsma, K. N. Vander Meulen and A. Van Tuyl, *Potentially nilpotent patterns and the
Nilpotent-Jacobian method*, Linear Algebra Appl. 436 (2012), no. 12, 4433–4445
(https://doi.org/10.1016/j.laa.2011.05.017), read in
[arXiv:1010.0018v1](https://arxiv.org/pdf/1010.0018v1#page=5), §3, p. 5, first block display before
Lemma 3.1. -/
@[expose] public def bvtCoupledPattern (m : ℕ) {s : ℕ} [NeZero s] (P : Fin s → Fin s → Prop) :
    (Option (Fin (m - 1)) × Fin s) → (Option (Fin (m - 1)) × Fin s) → Prop
  | (none, a), (none, b) => P a b
  | (none, a), (some _, b) => a = 0 ∧ b = 0
  | (some _, a), (none, b) => a = 0 ∧ b = 0
  | (some i, a), (some j, b) => i = j ∧ P a b

end Matrix

namespace CoupledCopies

private abbrev Idx (m s : ℕ) := Option (Fin (m - 1)) × Fin s
private abbrev Vec (m s : ℕ) := Idx m s → ℝ

private def wt (m : ℕ) (i : Fin (m - 1)) : ℝ := if i.val = 0 then 2 - (m : ℝ) else 1

private def hub {m s : ℕ} (x : Vec m s) : Fin s → ℝ := fun a ↦ x (none, a)

private def leaf {m s : ℕ} (x : Vec m s) (i : Fin (m - 1)) : Fin s → ℝ := fun a ↦ x (some i, a)

private def total {m s : ℕ} (x : Vec m s) : Fin s → ℝ := ∑ i : Fin (m - 1), leaf x i

private def tip (s : ℕ) [NeZero s] : Fin s → ℝ := Pi.single 0 1

section Coordinates

variable {m s : ℕ} [NeZero s] (N : Matrix (Fin s) (Fin s) ℝ)

private lemma hub_step (x : Vec m s) :
    hub (m := m) (bvtCoupledCopies m N *ᵥ x) =
      N *ᵥ hub (m := m) x + (total (m := m) x 0) • tip s := by
  classical
  funext a
  by_cases ha : a = 0 <;>
    simp [hub, total, leaf, tip, Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type,
      Fintype.sum_option, bvtCoupledCopies, ha, Finset.sum_apply, ite_mul]

private lemma leaf_step (x : Vec m s) (i : Fin (m - 1)) :
    leaf (m := m) (bvtCoupledCopies m N *ᵥ x) i =
      N *ᵥ leaf (m := m) x i + (wt m i * hub (m := m) x 0) • tip s := by
  classical
  funext a
  by_cases ha : a = 0 <;> by_cases hi : i.val = 0 <;>
    simp [hub, leaf, tip, wt, Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type,
      Fintype.sum_option, bvtCoupledCopies, ha, hi, ite_mul, Finset.sum_ite_irrel, add_comm]

private lemma sum_wt (m : ℕ) (hm : 3 ≤ m) : ∑ i : Fin (m - 1), wt m i = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 3 := ⟨m - 3, by omega⟩
  change (∑ i : Fin ((t + 1) + 1), wt (t + 3) i) = 0
  rw [Fin.sum_univ_succ]
  simp [wt]
  ring

private lemma total_step (x : Vec m s) (hm : 3 ≤ m) :
    total (m := m) (bvtCoupledCopies m N *ᵥ x) = N *ᵥ total (m := m) x := by
  classical
  simp only [total, leaf_step, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
    sum_wt m hm, zero_mul, zero_smul, add_zero]
  funext a
  simp only [Finset.sum_apply, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

end Coordinates

/- Iterating the recurrence `v (t + 1) = N *ᵥ v t` gives the action of `N ^ t`. -/
private theorem eq_pow_mulVec_of_succ {s : ℕ} (N : Matrix (Fin s) (Fin s) ℝ)
    (v : ℕ → Fin s → ℝ) (step : ∀ t, v (t + 1) = N *ᵥ v t) (t : ℕ) :
    v t = N ^ t *ᵥ v 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [step, ih, pow_succ', mulVec_mulVec]

private lemma support_iff {m s : ℕ} [NeZero s] (hm : 3 ≤ m)
    (N : Matrix (Fin s) (Fin s) ℝ) (P : Fin s → Fin s → Prop)
    (hP : ∀ a b, N a b ≠ 0 ↔ P a b) (u v : Option (Fin (m - 1)) × Fin s) :
    Matrix.bvtCoupledCopies m N u v ≠ 0 ↔ Matrix.bvtCoupledPattern m P u v := by
  have hweight : 2 - (m : ℝ) ≠ 0 := by
    have h : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rcases u with ⟨_ | i, a⟩ <;> rcases v with ⟨_ | j, b⟩
  · exact hP _ _
  · by_cases h : a = 0 ∧ b = 0 <;> simp [Matrix.bvtCoupledCopies, Matrix.bvtCoupledPattern, h]
  · by_cases h : a = 0 ∧ b = 0 <;> by_cases hi : i.val = 0 <;>
      simp [Matrix.bvtCoupledCopies, Matrix.bvtCoupledPattern, h, hi, hweight]
  · by_cases hij : i = j <;> simp [Matrix.bvtCoupledCopies, Matrix.bvtCoupledPattern, hij, hP]

end CoupledCopies

open CoupledCopies in
/-- **Vanishing power of a matrix of directly coupled copies.**
If $N^k=0$ and $m\ge3$, then $C_m(N)^{3k}=0$.

Source: H. Bergsma, K. N. Vander Meulen and A. Van Tuyl, *Potentially nilpotent patterns and the
Nilpotent-Jacobian method*, Linear Algebra Appl. 436 (2012), no. 12, 4433–4445
(https://doi.org/10.1016/j.laa.2011.05.017), read in
[arXiv:1010.0018v1](https://arxiv.org/pdf/1010.0018v1#page=5), §3, p. 5, proof of Theorem 3.2 for
$k$ the nilpotency index. The formulation for an arbitrary vanishing exponent is derived here. -/
public theorem Matrix.bvtCoupledCopies_pow_three_mul {m s k : ℕ} [NeZero s] (hm : 3 ≤ m)
    (N : Matrix (Fin s) (Fin s) ℝ) (hN : N ^ k = 0) : bvtCoupledCopies m N ^ (3 * k) = 0 := by
  apply ext_iff_mulVec.mpr
  intro x
  rw [zero_mulVec]
  let w (t : ℕ) : Vec m s := bvtCoupledCopies m N ^ t *ᵥ x
  have step (t : ℕ) : w (t + 1) = bvtCoupledCopies m N *ᵥ w t := by
    simp only [w, pow_succ', mulVec_mulVec]
  have kill (t : ℕ) (v : Fin s → ℝ) : N ^ (k + t) *ᵥ v = 0 := by
    rw [pow_add, hN, zero_mul, zero_mulVec]
  have total_pow := eq_pow_mulVec_of_succ N (fun t ↦ total (m := m) (w t))
    (fun t ↦ by rw [step, total_step N _ hm])
  have total_zero (t : ℕ) : total (m := m) (w (k + t)) = 0 :=
    (total_pow (k + t)).trans (kill t _)
  have hub_pow (t : ℕ) : hub (m := m) (w (k + t)) = N ^ t *ᵥ hub (m := m) (w k) := by
    apply eq_pow_mulVec_of_succ N (fun u ↦ hub (m := m) (w (k + u))) _ t
    intro u
    rw [Nat.add_succ, step, hub_step, total_zero]
    simp
  have hub_zero (t : ℕ) : hub (m := m) (w (k + k + t)) = 0 := by
    rw [Nat.add_assoc, hub_pow, kill]
  have leaf_pow (i : Fin (m - 1)) (t : ℕ) : leaf (m := m) (w (k + k + t)) i =
      N ^ t *ᵥ leaf (m := m) (w (k + k)) i := by
    apply eq_pow_mulVec_of_succ N (fun u ↦ leaf (m := m) (w (k + k + u)) i) _ t
    intro u
    rw [Nat.add_succ, step, leaf_step, hub_zero]
    simp
  change w (3 * k) = 0
  rw [show 3 * k = k + k + k by omega]
  funext ⟨b, a⟩
  cases b with
  | none => exact congrFun (hub_zero k) a
  | some i =>
    have h : leaf (m := m) (w (k + k + k)) i = 0 := by
      simpa only [hN, zero_mulVec] using leaf_pow i k
    exact congrFun h a

open CoupledCopies in
/-- **Potential nilpotence of the directly coupled block pattern.**
If a real zero–nonzero pattern has a nilpotent realization of index $k$, the directly coupled
pattern on $m\ge3$ copies has a nilpotent realization of index at most $3k$.

Source: H. Bergsma, K. N. Vander Meulen and A. Van Tuyl, *Potentially nilpotent patterns and the
Nilpotent-Jacobian method*, Linear Algebra Appl. 436 (2012), no. 12, 4433–4445
(https://doi.org/10.1016/j.laa.2011.05.017), read in
[arXiv:1010.0018v1](https://arxiv.org/pdf/1010.0018v1#page=5), §3, p. 5, Theorem 3.2. -/
public theorem Matrix.exists_isNilpotent_bvtCoupledPattern {m s k : ℕ} [NeZero s]
    (hm : 3 ≤ m) (P : Fin s → Fin s → Prop)
    (hP : ∃ N : Matrix (Fin s) (Fin s) ℝ, (∀ a b, N a b ≠ 0 ↔ P a b) ∧
      IsNilpotent N ∧ nilpotencyClass N = k) :
    ∃ C : Matrix (Option (Fin (m - 1)) × Fin s) (Option (Fin (m - 1)) × Fin s) ℝ,
      (∀ u v, C u v ≠ 0 ↔ bvtCoupledPattern m P u v) ∧
      IsNilpotent C ∧ nilpotencyClass C ≤ 3 * k := by
  obtain ⟨N, hsupport, hN, rfl⟩ := hP
  have hz := bvtCoupledCopies_pow_three_mul hm N (pow_nilpotencyClass hN)
  exact ⟨_, support_iff hm N P hsupport, ⟨_, hz⟩, Nat.sInf_le (s := {j : ℕ |
    bvtCoupledCopies m N ^ j = 0}) hz⟩

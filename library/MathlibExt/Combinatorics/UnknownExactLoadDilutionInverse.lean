/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Threshold and inventory identification from exact-load readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, pp. 66–67. Vadhan analyzes collisions in a static directory. The
exact-load thinning experiment with an unknown threshold is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.UnknownExactLoadDilutionInverse
open Polynomial Finset

/-- **Inventory polynomial indexed by the surplus above the detection threshold.** A
bucket of load $j+k$ contributes its inventory weight times the number of ways to
choose exactly $k$ retained keys. Loads below threshold have no coefficient.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, pp. 66–67. Vadhan models keys assigned to buckets. The weighted
surplus inventory is defined here. -/
noncomputable def invPoly (D k : ℕ) (w : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (D-k+1), C (w (j+k)*(j+k).choose k)*X^j

/-- **Expected number of exactly full buckets after independent key retention.** The
threshold $k$ is common across buckets and the original loads are at most $D$. At
retention $x$ a load-$n$ bucket with $n\ge k$ contributes a binomial mass. Multiplying
by its inventory weight and summing gives this polynomial. For $k\le D$ only weights with
$k\le n\le D$ enter; for $k>D$ natural subtraction leaves the single term $w(k)X^k$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, pp. 66–67. Vadhan studies colliding keys in a static directory.
The exact-threshold dilution polynomial is defined here. -/
noncomputable def curve (D k : ℕ) (w : ℕ → ℝ) : ℝ[X] := X^k*(invPoly D k w).comp (1-X)

/-- **The response identifies both its threshold and every load visible above it.** For
two nonnegative inventories, thresholds not exceeding the common load bound, and
positive total weight at or above each respective threshold, agreement at more than
$D$ distinct retention settings determines the threshold and every weight between it
and $D$. Conversely these parameters suffice. For $D\ge1$ a completely silent inventory would
not identify the threshold. The polynomial identity also permits zero as a threshold and
any real evaluation settings, although genuine retention lies in the unit interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, pp. 66–67. Vadhan motivates hashing with bucket collisions.
Identification of the unknown load gate from its order at zero and inversion of its visible
histogram are proved here. -/
theorem identify (D k l : ℕ) (u v : ℕ → ℝ) (hk : k ≤ D) (hl : l ≤ D) (S : Finset ℝ)
    (many : D < S.card) (nu : ∀ n, 0 ≤ u n) (nv : ∀ n, 0 ≤ v n)
    (pu : ∃ j ≤ D - k, 0 < u (j + k)) (pv : ∃ j ≤ D - l, 0 < v (j + l)) :
    (∀ x∈S,(curve D k u).eval x=(curve D l v).eval x) ↔ k=l ∧ ∀ n,k≤n → n≤D → u n=v n := by
  classical
  have deg t (h : t≤D) w : (curve D t w).natDegree ≤ D := by
    have invdeg : (invPoly D t w).natDegree ≤ D-t := by
      apply natDegree_sum_le_of_forall_le; intro j hj
      apply (natDegree_C_mul_le ..).trans; rw [natDegree_X_pow]
      exact Nat.le_of_lt_succ (mem_range.mp hj)
    have lin : (1-X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
    have b : ((invPoly D t w).comp (1-X)).natDegree ≤ D-t :=
      natDegree_comp_le.trans (by nlinarith)
    apply natDegree_mul_le.trans; rw [natDegree_X_pow]; omega
  have vis t w (nn : ∀ n,0≤w n) (pos : ∃ j≤D-t,0<w (j+t)) : 0 < (invPoly D t w).eval 1 := by
    simp only [invPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
    apply sum_pos'; · intro j _; exact mul_nonneg (nn _) (by positivity)
    obtain ⟨j,h,p⟩ := pos
    exact ⟨j,mem_range.mpr (by omega),mul_pos p
      (by exact_mod_cast Nat.choose_pos (by omega : t≤j+t))⟩
  have order (t h : ℕ) (w z : ℕ → ℝ) (lt : t<h) (p : 0<(invPoly D t w).eval 1) :
      curve D t w≠curve D h z := by
    intro eq; obtain ⟨j,jh⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
    have hh : h=t+(j+1) := by omega
    rw [hh] at eq
    dsimp only [curve] at eq; rw [pow_add] at eq
    have e : (invPoly D t w).comp (1-X)=X^(j+1)*(invPoly D (t+(j+1)) z).comp (1-X) :=
      mul_left_cancel₀ (pow_ne_zero t X_ne_zero) (by simpa only [mul_assoc] using eq)
    have zero := congrArg (Polynomial.eval 0) e; simp [eval_comp] at zero; linarith
  constructor
  · intro all; have e := eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun x : S ↦ (x:ℝ))
        Subtype.val_injective (fun x ↦ all _ x.property)
        (by simpa using (max_le (deg k hk u) (deg l hl v)).trans_lt many)
    have kl : k=l := by rcases lt_trichotomy k l with h|h|h
                        · exact (order _ _ _ _ h (vis _ _ nu pu) e).elim
                        · exact h
                        · exact (order _ _ _ _ h (vis _ _ nv pv) e.symm).elim
    subst l; have h := mul_left_cancel₀ (pow_ne_zero k (X_ne_zero (R := ℝ))) e
    have unfoldBack (w : ℕ → ℝ) : ((invPoly D k w).comp (1-X)).comp (1-X)=invPoly D k w := by
      rw [comp_assoc,sub_comp,one_comp,X_comp,sub_sub_cancel,comp_X]
    have r := congrArg (fun p : ℝ[X] ↦ p.comp (1-X)) h; rw [unfoldBack,unfoldBack] at r
    refine ⟨rfl,?_⟩; intro n lo hi; let j := n-k; have jj : j+k=n := Nat.sub_add_cancel lo
    have coeffAt w : (invPoly D k w).coeff j=w (j+k)*(j+k).choose k := by
      simp only [invPoly,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
      rw [Finset.sum_ite_eq,ite_eq_left (mem_range.mpr (by dsimp [j]; omega))]
    have eq := congrArg (fun p : ℝ[X] ↦ p.coeff j) r; rw [coeffAt,coeffAt,jj] at eq
    exact mul_right_cancel₀ (by exact_mod_cast (Nat.choose_pos lo).ne') eq
  · rintro ⟨rfl,eq⟩ x _; have h : invPoly D k u=invPoly D k v := by
      apply sum_congr rfl; intro j hj; rw [eq _ (by omega) (by have := mem_range.mp hj; omega)]
    rw [curve,curve,h]

end MathlibExt.Combinatorics.UnknownExactLoadDilutionInverse

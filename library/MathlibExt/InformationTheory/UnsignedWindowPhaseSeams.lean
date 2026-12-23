/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Seams of sign ambiguity in unsigned window scans

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan describes relative Hamming agreement for symbols. The
two-width unsigned-scan compatibility theorem is local.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.UnsignedWindowPhaseSeams

/-- **Signed window total on a one-sided infinite tape.**
Starting at $i$, add the next $k$ integer entries. For a tape of signs the magnitude
of this total is the unordered excess of one symbol over the other; the identity of
the more frequent symbol is lost separately at every start.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan compares finite binary words by their symbols. The unsigned
moving-window observation is local. -/
def scan (x : ℕ → ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => scan x i k + x (i+k)

private theorem front (x : ℕ → ℤ) (i k) : scan x i (k+1)=x i+scan x (i+1) k := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    change scan x i (k+1)+x (i+(k+1)) = x i+(scan x (i+1) k+x (i+1+k))
    rw [ih,show i+(k+1)=i+1+k by omega]; ring

private theorem parity (x : ℕ → ℤ) (sg : ∀ i, x i = 1 ∨ x i = -1) (i k) :
    scan x i k % 2=(k:ℤ)%2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [scan,Nat.cast_succ]; rcases sg (i+k) with h|h <;> rw [h] <;> omega

private theorem orient (a b x y : ℤ) (sx : x = 1 ∨ x = -1) (sy : y = 1 ∨ y = -1)
    (full : a ^ 2 = b ^ 2) (short : (a - x) ^ 2 = (b - y) ^ 2) : b = x * y * a := by
  rcases sx with rfl|rfl <;> rcases sy with rfl|rfl <;> nlinarith only [full,short]

/-- **Adjacent unsigned scans allow only stride-periodic sign changes at balanced seams.**
Consider two tapes taking only the values $-1,1$, with an even width $k=2m$ and the
next odd width $k+1$. Let $e_i=x_i y_i$ say whether the rival reverses the sign at
site $i$. All the separately unsigned readings agree exactly when three conditions
hold: $e$ repeats after $k$ sites; it can change between $i$ and $i+1$ only if the
shorter window beginning at $i+1$ is balanced; and the very first short window of
the rival equals the original signed total times $e_0$. Checking the seam restriction
alone does not impose that initial weighted balance. The unknown signs are unrelated
to any common rotation or assumed periodicity of the tapes themselves.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan discusses agreement between binary strings. The full
compatibility criterion for two unsigned window widths is proved here. -/
theorem seams (m : ℕ) (x y : ℕ → ℤ)
    (sx : ∀ i, x i = 1 ∨ x i = -1) (sy : ∀ i, y i = 1 ∨ y i = -1) :
    let k := 2*m; let e := fun i ↦ x i*y i
    (∀ i, |scan x i k|=|scan y i k| ∧ |scan x i (k+1)|=|scan y i (k+1)|) ↔
      (∀ i,e (i+k)=e i) ∧ (∀ i,scan x (i+1) k≠0 → e (i+1)=e i) ∧
      scan y 0 k=e 0*scan x 0 k := by
  intro k e
  have sign (i) : e i=1 ∨ e i= -1 := by
    dsimp [e]
    rcases sx i with h|h <;> rcases sy i with z|z <;> simp [h,z]
  have val (i) : y i=e i*x i := by dsimp [e]; rcases sx i with h|h <;> rw [h] <;> ring
  have slide (f : ℕ → ℤ) (i) : scan f (i+1) k=scan f i k+f (i+k)-f i := by
    have eq := front f i k; rw [scan] at eq; linarith only [eq]
  constructor
  · intro obs
    have sq {a b : ℤ} (eq : |a|=|b|) : a^2=b^2 := by
      rcases abs_eq_abs.mp eq with h|h <;> rw [h]; ring
    have odd (i) : scan x i (k+1)≠0 := by
      intro z; have h := parity x sx i (k+1); rw [z] at h; dsimp [k] at h; omega
    have left (i) : scan y i (k+1)=e i*scan x i (k+1) := by
      apply orient _ _ _ _ (sx _) (sy _) (sq (obs i).2)
      rw [front x i k,front y i k]; simpa using sq (obs (i+1)).1
    have right (i) : scan y i (k+1)=e (i+k)*scan x i (k+1) := by
      apply orient _ _ _ _ (sx _) (sy _) (sq (obs i).2)
      rw [scan,scan]; simpa using sq (obs i).1
    have period (i) : e (i+k)=e i := mul_right_cancel₀ (odd i) ((right i).symm.trans (left i))
    have short (i) : scan y i k=e i*scan x i k := by
      have l := left i; rw [scan,scan,val (i+k),period] at l; linear_combination l
    refine ⟨period,fun i ne ↦ ?_,short 0⟩; apply mul_right_cancel₀ ne
    have l := left i; rw [front x,front y,val i] at l; rw [← short]; linear_combination l
  · rintro ⟨period,seam,initial⟩
    have short (i) : scan y i k=e i*scan x i k := by
      induction i with
      | zero => exact initial
      | succ i ih =>
        have h : scan y (i+1) k=e i*scan x (i+1) k := by
          rw [slide y,slide x,ih,val i,val (i+k),period]; ring
        by_cases z : scan x (i+1) k=0
        · simpa only [z,mul_zero] using h
        · rwa [seam i z]
    intro i; have big : scan y i (k+1)=e i*scan x i (k+1) := by
      rw [scan,scan,short,val (i+k),period]; ring
    rw [short,big]; rcases sign i with h|h <;> simp [h]

end MathlibExt.InformationTheory.UnsignedWindowPhaseSeams

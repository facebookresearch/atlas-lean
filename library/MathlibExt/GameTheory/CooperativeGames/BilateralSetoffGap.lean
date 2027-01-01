/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Bilateral debt setoff and recoveries paid to outsiders -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BilateralSetoffGap

/-- **Recovery comparison after bilateral setoff.** Estate A owes outside face $D$ and
owes B face $x$; B owes outside face $E$ and owes A face $y$. Cash assets are $a,b$.
Canceling $z$ from both cross claims does not change the outside face amounts. All
remaining creditors of one debtor share the same recovery rate, capped at one. Setoff
is in face units and does not itself introduce or remove cash.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, describes claims
against limited assets. The comparison after netting reciprocal faces is defined here. -/
def clears (D E x y a b z p q : ℝ) :=
  p=min 1 ((a + (y - z) * q) / (D + (x - z))) ∧ q=min 1 ((b + (x - z) * p) / (E + (y - z)))

/-- **Setoff amplifies the difference between two defaulting recovery rates.** Suppose
$D,E>0$, $b≥0$, $0≤z≤\min(x,y)$, and the original uncapped balance equations hold at
$0≤q≤p<1$. Write $H=(D+x-z)(E+y-z)-(x-z)(y-z)$. Before capping, the new A rate is
$P=p+zE(p-q)/H$ and the B rate is $Q=q-zD(p-q)/H$. If $P≤1$, these are the actual
rates and the *total* outside payout is unchanged. If $P>1$, A pays in full and B's
outside rate $(b+x-z)/(E+(y-z))$ is at most $Q$, strictly below $Q$ if $x>z$.
In all cases the stronger estate's
outside recovery weakly rises, the weaker one's weakly falls, and for positive setoff
and unequal original rates both comparisons are strict. No assertion that the initial
rates are unique or that netting always benefits outsiders is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, concerns division
among creditors. The recovery changes and cap transition under setoff are derived here. -/
theorem effect (D E x y a b z p q : ℝ) (left : 0 < D) (right : 0 < E)
    (size : z ∈ Set.Icc 0 (min x y)) (cashB : 0 ≤ b)
    (q0 : 0 ≤ q) (order : q ≤ p) (defaultA : p < 1)
    (oldA : (D + x) * p = a + y * q) (oldB : (E + y) * q = b + x * p) :
    let u := x - z; let v := y - z; let H := (D + u) * (E + v) - u * v
    let P := p + z * E * (p - q) / H; let Q := q - z * D * (p - q) / H
    let A := min 1 P; let B := (b + u * A) / (E + v)
    clears D E x y a b z A B ∧ A ∈ Set.Icc p 1 ∧ B ∈ Set.Icc 0 q ∧
      (A=1 ↔ 1 ≤ P) ∧ (P ≤ 1 → B=Q ∧ D * A + E * B=D * p + E * q) ∧
      (1 < P → A=1 ∧ B=(b + u) / (E + v) ∧ D * A + E * B < D * p + E * q) ∧
      (0 < z → q < p → p < A ∧ B < q) ∧ (z=0 ∨ p=q → A=p ∧ B=q) := by
  intro u v H P Q A B
  obtain ⟨zx, zy⟩ := le_min_iff.mp size.2
  have un : 0 ≤ u := sub_nonneg.mpr zx; have vn : 0 ≤ v := sub_nonneg.mpr zy
  have L := add_pos_of_pos_of_nonneg left un; have R := add_pos_of_pos_of_nonneg right vn
  have hp : 0 < H := by
    dsimp [H]; nlinarith only [mul_pos left right, mul_nonneg left.le vn, mul_nonneg right.le un]
  have dP : (P - p) * H=z * E * (p - q) := by
    dsimp only [P]; rw [add_sub_cancel_left, div_mul_cancel₀ _ hp.ne']
  have dQ : (q - Q) * H=z * D * (p - q) := by
    dsimp only [Q]; rw [sub_sub_cancel, div_mul_cancel₀ _ hp.ne']
  have nz := size.1; have spread := sub_nonneg.mpr order
  have posP : p ≤ P := by dsimp [P]; exact le_add_of_nonneg_right (div_nonneg (by positivity) hp.le)
  have lessQ : Q ≤ q := by dsimp [Q]; exact sub_le_self _ (div_nonneg (by positivity) hp.le)
  have newA : (D + u) * P=a + v * Q := by
    apply mul_right_cancel₀ hp.ne'
    dsimp only [H, u, v] at dP dQ ⊢
    linear_combination (D + x - z) * dP + (y - z) * dQ+
      ((D + x - z) * (E + y - z) - (x - z) * (y - z)) * oldA
  have newB : (E + v) * Q=b + u * P := by
    apply mul_right_cancel₀ hp.ne'
    dsimp only [H, u, v] at dP dQ ⊢
    linear_combination -(E + y - z) * dQ - (x - z) * dP+
      ((D + x - z) * (E + y - z) - (x - z) * (y - z)) * oldB
  have keep : D * P + E * Q=D * p + E * q := by
    apply mul_right_cancel₀ hp.ne'; linear_combination D * dP - E * dQ
  have ap : p ≤ A := le_min defaultA.le posP; have capA : A ≤ P := min_le_right ..
  have bval : B * (E + v)=b + u * A := div_mul_cancel₀ _ R.ne'
  have bq : B ≤ Q := (div_le_iff₀ R).2 (by linarith only [newB, mul_le_mul_of_nonneg_left capA un])
  have nb : 0 ≤ B := div_nonneg (add_nonneg cashB (mul_nonneg un (q0.trans (order.trans ap)))) R.le
  have debt : (D + u) * A ≤ a + v * B := by
    apply (mul_le_mul_iff_left₀ R).1
    have w := mul_nonneg hp.le (sub_nonneg.mpr capA)
    dsimp [H] at w
    nlinarith only [w, show (E + v) * ((D + u) * P - a - v * Q)=0 by rw [newA]; ring,
      show v * (B * (E + v) - (b + u * A))=0 by rw [bval]; ring,
      show v * ((E + v) * Q - (b + u * P))=0 by rw [newB]; ring]
  have atQ (h : P ≤ 1) : B=Q := by
    apply mul_right_cancel₀ R.ne'; rw [bval, show A=P from min_eq_right h]; linarith only [newB]
  have fixed : clears D E x y a b z A B := by
    change A=min 1 ((a + v * B) / (D + u)) ∧ B=min 1 ((b + u * A) / (E + v))
    refine ⟨?_, (min_eq_right (bq.trans (lessQ.trans (order.trans defaultA.le)))).symm⟩
    rcases le_or_gt P 1 with h | h
    · rw [atQ h,← newA]; dsimp [A]; field_simp [L.ne']
    · rw [show A=1 from min_eq_left h.le] at debt ⊢; rw [min_eq_left]
      exact (le_div_iff₀ L).2 (by linarith only [debt])
  refine ⟨fixed,⟨ap, min_le_left ..⟩,⟨nb, bq.trans lessQ⟩, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [A]; grind
  · intro h; rw [atQ h, show A=P from min_eq_right h]; exact ⟨rfl, keep⟩
  · intro h; have eq : A=1 := min_eq_left h.le; refine ⟨eq, by simp [B, eq], ?_⟩
    rw [eq]
    nlinarith only [keep, mul_pos left (sub_pos.mpr h), mul_nonneg right.le (sub_nonneg.mpr bq)]
  · intro zp gap; have t := sub_pos.mpr gap
    have plus : p < P := lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos zp right) t) hp)
    have minus : Q < q := sub_lt_self _ (div_pos (mul_pos (mul_pos zp left) t) hp)
    exact ⟨lt_min defaultA plus, bq.trans_lt minus⟩
  · intro close; have eq : P=p ∧ Q=q := by rcases close with h | h <;> simp [P, Q, h]
    have small := eq.1.trans_le defaultA.le
    exact ⟨(min_eq_right small).trans eq.1, (atQ small).trans eq.2⟩

end MathlibExt.GameTheory.BilateralSetoffGap

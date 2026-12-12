/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Robust bargaining with one common transfer -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SharedTransferGuarantee

/-- **Bargaining guarantee relative to state surplus.** In a state with initial gains
$a,b$ above disagreement and $a+b>0$, a common payment $t$ to the first party leaves
gains $a+t,b-t$. Normalize their product by the product at an equal split of that state's
surplus. The normalized value can be negative if an agreement violates one party's
participation constraint. A nonnegative guarantee rules that out because joint surplus
is positive. The same $t$ must apply in every state.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, uses the product
of gains over disagreement. This relative common-transfer guarantee is defined here. -/
def relative (a b t : ℝ) := (a + t) * (b - t) / ((a + b) / 2) ^ 2

private theorem gap (a b t : ℝ) (pos : 0 < a + b) :
    relative a b t=1 - ((t - (b - a) / 2) / ((a + b) / 2)) ^ 2 := by
  dsimp [relative]; field_simp; ring

/-- **A binding pair of states and the unique robust transfer.** Let a nonempty finite family of
states have positive joint surplus and put $w_i=(a_i+b_i)/2$, $m_i=(b_i-a_i)/2$. The least worst
normalized displacement is the largest $(m_i-m_j)/(w_i+w_j)$ over ordered state pairs. Call it $R$.
For a maximizing pair $i,j$, the unique best common transfer is $t=m_i-Rw_i=m_j+Rw_j$. It guarantees
the fraction $1-R^2$ of the balanced Nash product in every state. Both entries of that pair,
possibly the same state, attain the guarantee; every different transfer gives strictly less in at
least one state. Individual rationality in every state is therefore possible exactly when $R≤1$. No
probability law on states is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, defines the single
problem's Nash product. The cross-state transfer and binding-pair guarantee are proved here. -/
theorem robust {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℝ) (joint : ∀ i, 0 < a i + b i) :
    let w := fun i => (a i + b i) / 2; let m := fun i => (b i - a i) / 2
    let ratio := fun ij : I × I => (m ij.1 - m ij.2) / (w ij.1 + w ij.2)
    let R := Finset.univ.sup' Finset.univ_nonempty ratio
    ∃ i j t, ratio (i, j)=R ∧ t=m i - R * w i ∧ t=m j + R * w j ∧
      (∀ k, 1 - R ^ 2 ≤ relative (a k) (b k) t) ∧ relative (a i) (b i) t=1 - R ^ 2 ∧
      relative (a j) (b j) t=1 - R ^ 2 ∧ ∀ z, z ≠ t → ∃ k, relative (a k) (b k) z<1 - R ^ 2 := by
  classical
  intro w m ratio R
  have wp (i) : 0 < w i := half_pos (joint i)
  obtain ⟨⟨i, j⟩, _, hit⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty ratio
  have le (k l) : m k - m l ≤ R * (w k + w l) := by
    exact (div_le_iff₀ (add_pos (wp k) (wp l))).1 (Finset.le_sup' ratio (Finset.mem_univ (k, l)))
  have rpos : 0 ≤ R := by
    have e := le i i; by_contra! neg; linarith [mul_neg_of_neg_of_pos neg (add_pos (wp i) (wp i))]
  have h : m i - m j=R * (w i + w j) := (div_eq_iff (add_pos (wp i) (wp j)).ne').1 hit.symm
  let t := m i - R * w i
  have tj : t=m j + R * w j := by dsimp [t]; linarith
  have norm (s k) : relative (a k) (b k) s=1 - ((s - m k) / w k) ^ 2 := gap _ _ _ (joint k)
  have v (k) : (t - m k) / w k ∈ Set.Icc (-R) R := by
    constructor
    · apply (le_div_iff₀ (wp k)).2; linarith [le k j]
    · apply (div_le_iff₀ (wp k)).2; dsimp [t]; linarith [le i k]
  have ti' : (t - m i) / w i = -R := by apply (div_eq_iff (wp i).ne').2; dsimp [t]; ring
  have tj' : (t - m j) / w j = R := by apply (div_eq_iff (wp j).ne').2; linarith
  refine ⟨i, j, t, hit.symm, rfl, tj, ?_, ?_, ?_, ?_⟩
  · intro k; rw [norm]; obtain ⟨l, u⟩ := v k
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]
  · rw [norm, ti']; ring
  · rw [norm, tj']
  · intro z ne; rcases lt_or_gt_of_ne ne with small|big
    · refine ⟨i, ?_⟩; rw [norm]; have strict : (z - m i) / w i < -R := by
        apply (div_lt_iff₀ (wp i)).2; dsimp [t] at small; linarith
      have gt : R < -((z - m i) / w i) := by linarith
      nlinarith [sq_lt_sq' (by linarith : -(-((z - m i) / w i))<R) gt]
    · refine ⟨j, ?_⟩; rw [norm]; have strict : R < (z - m j) / w j := by
        apply (lt_div_iff₀ (wp j)).2; linarith
      nlinarith [sq_lt_sq' (by linarith : -((z - m j) / w j)<R) strict]

end MathlibExt.GameTheory.SharedTransferGuarantee

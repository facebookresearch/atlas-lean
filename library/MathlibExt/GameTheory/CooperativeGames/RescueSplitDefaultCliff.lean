/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Randomizing a fixed-mean rescue across two insolvency thresholds -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RescueSplitDefaultCliff
open Finset

/-- **Receipts after a transfer between two indebted firms.** Each owes $D$; initial
assets are $D+s$ and $D-d$. A guarantee transfer $x$ is actually made before the two
estates settle separately. Solvent firms, including at equality, pay face. An insolvent
firm pays fraction $q$ of its remaining assets, losing the rest in resolution. Thus a
transfer redistributes existing resources and neither creates cash nor changes face.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, defines an estate
and its claims. The transfer and default-cost settlement are defined here. -/
def receipts (D s d q x : ℝ) :=
  let pay := fun z => if D≤z then D else q * z
  pay (D + s - x) + pay (D - d + x)

/-- **A genuine rescue lottery can outperform its mean transfer.** Suppose $0<s<d≤D$,
$0<q<1$ and $0≤x≤d$. Total receipts attain their maximum only at transfers $s$ and $d$:
one estate is just solvent and the other has the same shortfall in either case. Any
strictly intermediate transfer leaves both insolvent and loses an extra $(1-q)D$.
For prescribed mean $s<t<d$, a finite positive-mass lottery is optimal exactly if every
transfer is an endpoint. Its probability of choosing $d$ must then be $(t-s)/(d-s)$;
the corresponding two-point lottery realizes the bound without changing expected assets.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, describes limited
assets. The two-peak recovery and the sharp lottery improvement are proved here. -/
theorem rescue {I : Type*} [Fintype I] (D s d q t : ℝ) (surplus : 0 < s) (short : s < d)
    (asset : d ≤ D) (rate : q ∈ Set.Ioo 0 1) (mean : t ∈ Set.Ioo s d) :
    let R := receipts D s d q; let M := D + q * (D + s - d); let v := (t - s) / (d - s)
    (∀ x ∈ Set.Icc 0 d, R x ≤ M ∧ (R x=M ↔ x=s ∨ x=d)) ∧ M - R t=(1 - q) * D ∧
      0 < M - R t ∧ v ∈ Set.Ioo 0 1 ∧ (1 - v) * s + v * d=t ∧ (1 - v) * R s + v * R d=M ∧
      ∀ (p x : I → ℝ), (∀ i, 0<p i) → (∑ i, p i)=1 → (∀ i, x i ∈ Set.Icc 0 d) →
        (∑ i, p i * x i)=t → (∑ i, p i * R (x i)) ≤ M ∧
          ((∑ i, p i * R (x i))=M ↔ ∀ i, x i=s ∨ x i=d) ∧
          ((∑ i, p i * R (x i))=M → (∑ i, if x i=d then p i else 0)=v) := by
  classical
  intro R M v
  have Dp := (surplus.trans short).trans_le asset
  have loss := mul_pos (sub_pos.mpr rate.2) Dp
  have law x (hx : x ∈ Set.Icc 0 d) : R x ≤ M ∧ (R x=M ↔ x=s ∨ x=d) := by
    by_cases lo : x<s
    · have z : R x<M := by
        dsimp [R, receipts, M]; rw [ite_eq_left (by linarith only [lo]),
          ite_eq_right (by linarith only [lo, short])]
        nlinarith only [mul_pos rate.1 (sub_pos.mpr lo)]
      exact ⟨z.le, iff_of_false z.ne (by rintro (rfl|rfl) <;> linarith)⟩
    · rcases eq_or_lt_of_le (le_of_not_gt lo) with eq|lt
      · subst x; dsimp [R, receipts, M]; split_ifs <;> grind
      · rcases lt_or_eq_of_le hx.2 with sm|eq
        · have z : R x<M := by
            dsimp [R, receipts, M]; rw [ite_eq_right (by linarith only [lt]),
              ite_eq_right (by linarith only [sm])]; linarith only [loss]
          exact ⟨z.le, iff_of_false z.ne (by rintro (rfl|rfl) <;> linarith)⟩
        · subst x; dsimp [R, receipts, M]; split_ifs <;> grind
  have rs := (law s ⟨surplus.le, short.le⟩).2.2 (Or.inl rfl)
  have rd := (law d ⟨(surplus.trans short).le, le_rfl⟩).2.2 (Or.inr rfl)
  have diff : M - R t=(1 - q) * D := by
    dsimp [M, R, receipts]; rw [ite_eq_right (by linarith only [mean.1]),
      ite_eq_right (by linarith only [mean.2])]; ring
  have den := sub_pos.mpr short
  have mix : v * (d - s)=t - s := div_mul_cancel₀ _ den.ne'
  refine ⟨law, diff, diff ▸ loss,⟨div_pos (sub_pos.mpr mean.1) den,
    (div_lt_one den).2 (by linarith only [mean.2])⟩, by linarith only [mix], ?_, ?_⟩
  · rw [rs, rd]; ring
  · intro p x hp mass box avg
    have total : (∑ i, p i * M)=M := by rw [← sum_mul, mass, one_mul]
    have le i : p i * R (x i) ≤ p i * M := mul_le_mul_of_nonneg_left (law _ (box i)).1 (hp i).le
    have equal : (∑ i, p i * R (x i))=M ↔ ∀ i, x i=s ∨ x i=d := by
      rw [← total]; constructor
      · intro h i; have z := (sum_eq_sum_iff_of_le (fun i _ => le i)).1 h i (mem_univ i)
        exact (law _ (box i)).2.1 (mul_left_cancel₀ (hp i).ne' z)
      · intro h; apply sum_congr rfl; intro i _; rw [(law _ (box i)).2.2 (h i)]
    refine ⟨total ▸ sum_le_sum (fun i _ => le i), equal, ?_⟩; intro h
    apply (eq_div_iff den.ne').2
    have item i : (if x i=d then p i else 0) * (d - s)=p i * x i - p i * s := by
      rcases equal.1 h i with l|l
      · simp [l, short.ne]
      · simp [l]; ring
    rw [sum_mul]; simp_rw [item]; rw [sum_sub_distrib, avg,← sum_mul, mass, one_mul]

end MathlibExt.GameTheory.RescueSplitDefaultCliff

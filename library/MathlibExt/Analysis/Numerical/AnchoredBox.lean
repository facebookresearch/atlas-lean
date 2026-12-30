/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.Algebra.BigOperators.Fin

/-! # Signed splitting of an anchored box -/

@[expose] public section

open MeasureTheory Set

namespace QuasiMonteCarlo

/-- **Half-open boxes in the unit cube.** The sides are $[a_i,b_i)$ with
$0\le a_i\le b_i\le 1$. A side of length zero makes the box empty.

Source: H. Faure and C. Lemieux, Low-discrepancy sequences: Atanassov's methods revisited,
*Mathematics and Computers in Simulation* 132 (2017), 236–256,
[publisher's in-press version on the author's page](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf):
§2, Definition 1 and Lemma 2, p. 3 (not read; unverified). -/
def unitBoxes (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  {S | ∃ a b : Fin d → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) ∧
    S = Set.univ.pi fun i ↦ Ico (a i) (b i)}

variable {d : ℕ}

/-- A set is a half-open box in the unit cube exactly when it is the preimage under
$x\mapsto -x$ of Mathlib's right-closed box with corners $-b,-a$ for some
$0\le a_i\le b_i\le 1$ in every coordinate. Empty sides are allowed. Derived here. -/
lemma mem_unitBoxes_iff {S : Set (Fin d → ℝ)} :
    S ∈ unitBoxes d ↔ ∃ a b : Fin d → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) ∧
      S = (fun x ↦ -x) ⁻¹' (BoxIntegral.Box.mk' (-b) (-a) : Set (Fin d → ℝ)) := by
  have reflect (a b : Fin d → ℝ) :
      (fun x ↦ -x) ⁻¹' (BoxIntegral.Box.mk' (-b) (-a) : Set (Fin d → ℝ)) =
        Set.univ.pi fun i ↦ Ico (a i) (b i) := by
    ext x
    simp only [BoxIntegral.Box.coe_mk', mem_preimage, mem_univ_pi, mem_Ioc, Pi.neg_apply,
      neg_lt_neg_iff, neg_le_neg_iff, mem_Ico, and_comm]
  simp_rw [reflect]
  rfl

private def prepend (I : Set ℝ) (S : Set (Fin d → ℝ)) : Set (Fin (d + 1) → ℝ) :=
  (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℝ)).symm ⁻¹' (I ×ˢ S)

private lemma pi_eq_prepend (I : Fin (d + 1) → Set ℝ) :
    Set.univ.pi I = prepend (I 0) (Set.univ.pi fun i : Fin d ↦ I i.succ) := by
  ext x
  rw [mem_univ_pi, Fin.forall_fin_succ]
  change _ ↔ x 0 ∈ I 0 ∧ (fun i : Fin d ↦ x i.succ) ∈ Set.univ.pi fun i ↦ I i.succ
  rw [mem_univ_pi]

private lemma prepend_mem {S : Set (Fin d → ℝ)} (hS : S ∈ unitBoxes d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    prepend (Ico a b) S ∈ unitBoxes (d + 1) := by
  obtain ⟨x, y, h, rfl⟩ := hS
  refine ⟨Fin.cons a x, Fin.cons b y, ?_, ?_⟩
  · simp [Fin.forall_fin_succ, ha, hab, hb, h]
  · rw [pi_eq_prepend]
    simp

private lemma add_slice (ν : Set (Fin (d + 1) → ℝ) → ℝ)
    (h : ∀ A ∈ unitBoxes (d + 1), ∀ B ∈ unitBoxes (d + 1), Disjoint A B →
      ν (A ∪ B) = ν A + ν B) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (A : Set (Fin d → ℝ)) (hA : A ∈ unitBoxes d) (B : Set (Fin d → ℝ)) (hB : B ∈ unitBoxes d)
    (hd : Disjoint A B) :
    ν (prepend (Ico a b) (A ∪ B)) = ν (prepend (Ico a b) A) + ν (prepend (Ico a b) B) := by
  have hd' : Disjoint (prepend (Ico a b) A) (prepend (Ico a b) B) :=
    Set.disjoint_left.mpr fun _ u v ↦ Set.disjoint_left.mp hd u.2 v.2
  rw [← h _ (prepend_mem hA ha hab hb) _ (prepend_mem hB ha hab hb) hd']
  simp [prepend, Set.prod_union]

private lemma split_first (ν : Set (Fin (d + 1) → ℝ) → ℝ) (hν : ν ∅ = 0)
    (h : ∀ A ∈ unitBoxes (d + 1), ∀ B ∈ unitBoxes (d + 1), Disjoint A B →
      ν (A ∪ B) = ν A + ν B) {S : Set (Fin d → ℝ)} (hS : S ∈ unitBoxes d)
    {n : ℕ} (z : Fin (n + 1) → ℝ) (h₀ : z 0 = 0) (hz : ∀ k, z k ∈ Icc (0 : ℝ) 1) :
    ν (prepend (Ico 0 (z (Fin.last n))) S) = ∑ j : Fin n,
      Real.sign (z j.succ - z j.castSucc) *
        ν (prepend (Ico (min (z j.castSucc) (z j.succ)) (max (z j.castSucc) (z j.succ))) S) := by
  let F (r : ℝ) := ν (prepend (Ico 0 r) S)
  have step (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      F b = F a + ν (prepend (Ico a b) S) := by
    have hd : Disjoint (prepend (Ico 0 a) S) (prepend (Ico a b) S) :=
      Set.disjoint_left.mpr fun _ u v ↦ (not_lt.mpr v.1.1) u.1.2
    rw [← h _ (prepend_mem hS le_rfl ha (hab.trans hb)) _ (prepend_mem hS ha hab hb) hd]
    simp only [F, prepend, ← preimage_union, ← union_prod, Ico_union_Ico_eq_Ico ha hab]
  have diff (i j : Fin (n + 1)) :
      Real.sign (z j - z i) * ν (prepend (Ico (min (z i) (z j)) (max (z i) (z j))) S) =
        F (z j) - F (z i) := by
    rcases lt_trichotomy (z i) (z j) with lt | eq | gt
    · rw [Real.sign_of_pos (sub_pos.mpr lt), min_eq_left lt.le, max_eq_right lt.le,
        step _ _ (hz i).1 lt.le (hz j).2, add_sub_cancel_left, one_mul]
    · simp [eq]
    · rw [Real.sign_of_neg (sub_neg.mpr gt), min_eq_right gt.le, max_eq_left gt.le,
        ← neg_sub, step _ _ (hz j).1 gt.le (hz i).2, add_sub_cancel_left, neg_one_mul]
  have empty : F 0 = 0 := by simp [F, prepend, hν]
  have total := (Fin.sum_univ_succ (fun j ↦ F (z j))).symm.trans (Fin.sum_univ_castSucc _)
  rw [h₀, empty, zero_add] at total
  simp_rw [diff]
  rw [Finset.sum_sub_distrib, total, add_sub_cancel_left]

private lemma split_boxes (ν : Set (Fin d → ℝ) → ℝ) (hν : ν ∅ = 0)
    (h : ∀ A ∈ unitBoxes d, ∀ B ∈ unitBoxes d, Disjoint A B → ν (A ∪ B) = ν A + ν B)
    (m : Fin d → ℕ) (z : ∀ i, Fin (m i + 2) → ℝ) (h₀ : ∀ i, z i 0 = 0)
    (hz : ∀ i k, z i k ∈ Icc (0 : ℝ) 1) :
    ν (Set.univ.pi fun i ↦ Ico 0 (z i (Fin.last (m i + 1)))) =
      ∑ j : ∀ i, Fin (m i + 1), (∏ i, Real.sign (z i (j i).succ - z i (j i).castSucc)) *
        ν (Set.univ.pi fun i ↦ Ico (min (z i (j i).castSucc) (z i (j i).succ))
          (max (z i (j i).castSucc) (z i (j i).succ))) := by
  induction d with
  | zero =>
    rw [Fintype.sum_unique, Fintype.prod_empty, one_mul]
    congr 2
    exact Subsingleton.elim _ _
  | succ d ih =>
    have tail : (Set.univ.pi fun i : Fin d ↦ Ico 0 (z i.succ (Fin.last (m i.succ + 1)))) ∈
        unitBoxes d := ⟨0, fun i ↦ z i.succ (Fin.last _), fun i ↦ ⟨le_rfl, hz _ _⟩, rfl⟩
    rw [pi_eq_prepend, split_first ν hν h tail (z 0) (h₀ 0) (hz 0),
      ← Equiv.sum_comp (Fin.consEquiv fun i ↦ Fin (m i + 1)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let a := min (z 0 j.castSucc) (z 0 j.succ)
    let b := max (z 0 j.castSucc) (z 0 j.succ)
    have hslice := add_slice ν h (a := a) (b := b) (le_min (hz _ _).1 (hz _ _).1) min_le_max
      (max_le (hz _ _).2 (hz _ _).2)
    have recStep := ih (fun S ↦ ν (prepend (Ico a b) S)) (by simp [prepend, hν]) hslice
      (fun i ↦ m i.succ) (fun i ↦ z i.succ) (fun i ↦ h₀ _) (fun i ↦ hz _)
    rw [recStep, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.prod_univ_succ, pi_eq_prepend]
    simp [a, b, mul_assoc]

/-- **Signed splitting of an anchored box.** In each of $d$ coordinates fix a nonnegative
integer $m_i$ and take $m_i+2$ points of $[0,1]$, beginning at zero. The final points form
the opposite corner of a box anchored at zero. The points need not increase or be distinct.
For any real-valued function finitely additive on the finite unions of half-open boxes in
$[0,1)^d$, its value on the anchored box is the signed sum of its values on the boxes
obtained by choosing one consecutive pair per coordinate.
Use the smaller endpoint on the closed left and the larger on the open right. Multiply
the signs of the coordinate increments, with sign zero for a repeated point.
The empty union is included even in dimension zero.

Source: H. Faure and C. Lemieux, Low-discrepancy sequences: Atanassov's methods revisited,
*Mathematics and Computers in Simulation* 132 (2017), 236–256,
[publisher's in-press version on the author's page](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf):
§2, Definition 1 and Lemma 2, p. 3 (not read; unverified). -/
lemma signed_split (ν : AddContent ℝ (supClosure (insert ∅ (unitBoxes d))))
    (m : Fin d → ℕ) (z : ∀ i, Fin (m i + 2) → ℝ) (h₀ : ∀ i, z i 0 = 0)
    (hz : ∀ i k, z i k ∈ Icc (0 : ℝ) 1) :
    ν (Set.univ.pi fun i ↦ Ico 0 (z i (Fin.last (m i + 1)))) =
      ∑ j : ∀ i, Fin (m i + 1), (∏ i, Real.sign (z i (j i).succ - z i (j i).castSucc)) *
        ν (Set.univ.pi fun i ↦ Ico (min (z i (j i).castSucc) (z i (j i).succ))
          (max (z i (j i).castSucc) (z i (j i).succ))) := by
  apply split_boxes ν addContent_empty _ m z h₀ hz
  intro A hA B hB hd
  have incl : unitBoxes d ⊆ supClosure (insert ∅ (unitBoxes d)) :=
    (Set.subset_insert _ _).trans subset_supClosure
  exact addContent_union' (incl hA) (incl hB) (supClosed_supClosure (incl hA) (incl hB)) hd

end QuasiMonteCarlo

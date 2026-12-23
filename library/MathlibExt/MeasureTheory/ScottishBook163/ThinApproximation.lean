/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.UniformCover

/-!
# Finding a large hole with small intersections with a disjoint sequence

For any pairwise disjoint sequence of clopens `E`, layer `k`, rank `m`, and tolerance `δ > 0`,
there are a rank `n > m` and a clopen `C` such that `cost k (E i \ C) ≤ δ` eventually. Every
rank-`m` atom contains a hole of rank at most `n` disjoint from `C`; its pullback under that
atom's prefix retraction costs at least `4` at layer `k`.

## References

* [M. Talagrand, *Maharam's problem* (§6, Lemma 6.6; §3, Lemma 3.8)][talagrand2006maharam]
-/

@[expose] public section

open Finset TopologicalSpace Filter
open scoped NNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- Prefix replacement produces a point in the prescribed atom. -/
theorem pin_agrees (m : ℕ) (z x : Point) : Agree m (pin m z x) z :=
  fun i hi ↦ by simp [pin, hi]

/-- A point already in the prescribed atom is fixed by its prefix retraction. -/
theorem pin_eq_self {m : ℕ} {z x : Point} (h : Agree m x z) : pin m z x = x := by
  funext i
  by_cases hi : i ≤ m
  · simpa [pin, hi] using (h i hi).symm
  · simp [pin, hi]

/-- A point lies in the given atom exactly when its prefix agrees with the defining prefix. -/
theorem mem_atom {m : ℕ} {z x : Point} : x ∈ atom m z ↔ Agree m x z := prefix_eq_iff

/-- Pulling back through prefix replacement gives an event independent of that prefix. -/
theorem pin_preimage_free (m : ℕ) (z : Point) (X : Event) : Free m (pinPreimage m z X) := by
  intro a b h
  have e : pin m z a = pin m z b := by
    funext i; by_cases hi : i ≤ m
    · simp [pin, hi]
    · simp [pin, hi, h i (Nat.lt_of_not_ge hi)]
  change pin m z a ∈ X ↔ pin m z b ∈ X
  rw [e]

/-- A hole above a single prefix, large when pulled back, with small eventual intersections. -/
theorem hole_above_prefix (k m : ℕ) (u : Point) (E : ℕ → Event)
    (hd : Pairwise fun i j ↦ Disjoint (E i) (E j))
    {δ : ℝ≥0} (hδ : 0 < δ) : ∃ D : Event, D ≤ atom m u ∧ 4 ≤ cost k (pinPreimage m u D) ∧
      ∀ᶠ i in atTop, cost k (E i ⊓ D) ≤ δ := by
  classical
  let P (i : ℕ) := pinPreimage m u (E i)
  by_cases h : ∃ N, 4 ≤ cost k ((range N).sup P)
  · obtain ⟨N, hN⟩ := h
    let S := (range N).sup E
    let D := atom m u ⊓ S
    have he : pinPreimage m u D = (range N).sup P := by
      apply SetLike.ext
      intro a
      change (pin m u a ∈ atom m u ∧ pin m u a ∈ (↑S : Set Point)) ↔
        a ∈ (↑((range N).sup P) : Set Point)
      simp only [mem_atom, pin_agrees, true_and, S, Clopens.coe_finset_sup, Set.mem_iUnion]
      rfl
    refine ⟨D, inf_le_left, he ▸ hN, (eventually_ge_atTop N).mono fun i hi ↦ ?_⟩
    have hdis : Disjoint (E i) S := Finset.disjoint_sup_right.mpr fun j hj ↦
      hd (Nat.ne_of_gt ((mem_range.mp hj).trans_le hi))
    rw [disjoint_iff.mp (hdis.mono_right (inf_le_right : D ≤ S)), cost_bot]
    exact zero_le
  · have hl (N : ℕ) : cost k ((range N).sup P) < 4 := lt_of_not_ge fun hh ↦ h ⟨N,hh⟩
    obtain ⟨C, hfree, hC, htail⟩ := uniform_cover k m P (fun _ ↦ pin_preimage_free _ _ _) hl hδ
    let D := atom m u ⊓ Cᶜ
    have he : pinPreimage m u D = Cᶜ := by
      apply SetLike.ext
      intro a
      change (pin m u a ∈ atom m u ∧ pin m u a ∉ C) ↔ a ∉ C
      simp only [mem_atom, pin_agrees, true_and, hfree.mem_pin]
    have hc : (16 : ℝ≥0) ≤ cost k C + cost k Cᶜ := (sixteen_le_cost k).trans
      (by simpa only [sup_compl_eq_top] using cost_sup_le k C Cᶜ)
    refine ⟨D, inf_le_left, ?_, Eventually.of_forall fun i ↦ (cost_mono k ?_).trans (htail i)⟩
    · rw [he]
      apply NNReal.coe_le_coe.mp
      have h1 := NNReal.coe_le_coe.mpr hc
      have h2 := NNReal.coe_le_coe.mpr hC
      push_cast at h1 h2 ⊢; linarith
    · intro a ha
      obtain ⟨hai, hau, haC⟩ := (show a ∈ E i ∧ a ∈ atom m u ∧ a ∉ C from ha)
      exact ⟨(show pin m u a ∈ E i by rw [pin_eq_self (mem_atom.mp hau)]; exact hai), haC⟩

/-- All atoms at a fixed rank simultaneously have large holes outside one clopen `C`,
while `E i \ C` has arbitrarily small cost eventually. -/
theorem thin_approximation (k m : ℕ) (E : ℕ → Event) (hd : Pairwise fun i j ↦ Disjoint (E i) (E j))
    {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (n : ℕ) (C : Event), m < n ∧
      (∀ z : Point, ∃ D : Event, AtRank n D ∧ (∀ y ∈ D, Agree m y z) ∧ Disjoint D C ∧
        4 ≤ cost k (pinPreimage m z D)) ∧ ∀ᶠ i in atTop, cost k (E i \ C) ≤ δ := by
  classical
  let d : ℝ≥0 := δ / (Fintype.card (Prefix m) + 1)
  have hd' : 0 < d := by dsimp [d]; positivity
  choose D hA hmass htail using fun p : Prefix m ↦ hole_above_prefix k m (extendPrefix p) E hd hd'
  choose r hr using fun p ↦ exists_rank (D p)
  let n := max (m + 1) (univ.sup r)
  let C := (univ.sup D)ᶜ
  refine ⟨n, C, Nat.lt_of_lt_of_le m.lt_succ_self (le_max_left _ _), ?_, ?_⟩
  · intro z
    let p := restrictPrefix m z
    have hag := agree_extendPrefix m z
    refine ⟨D p, (hr p).mono ((le_sup (f := r) (mem_univ p)).trans (le_max_right _ _)), ?_,
      disjoint_compl_right.mono_left (le_sup (f := D) (mem_univ p)), ?_⟩
    · intro y hy i hi; exact ((mem_atom.mp (hA p hy)) i hi).trans (hag i hi)
    · have he : pinPreimage m z (D p) = pinPreimage m (extendPrefix p) (D p) := by
        apply SetLike.ext
        intro y
        have eq : pin m z y = pin m (extendPrefix p) y := by
          funext i; by_cases hi : i ≤ m
          · simp [pin, hi, p, extendPrefix, restrictPrefix]
          · simp [pin, hi]
        change pin m z y ∈ D p ↔ pin m (extendPrefix p) y ∈ D p
        rw [eq]
      exact he ▸ hmass p
  · refine (eventually_all.mpr htail).mono fun i hi ↦ ?_
    have hle : E i \ C ≤ univ.sup (fun p ↦ E i ⊓ D p) := by
      intro a ha
      obtain ⟨hai, hac⟩ := (show a ∈ E i ∧ ¬ a ∉ (↑(univ.sup D) : Set Point) from ha)
      have hmem := not_not.mp hac
      simp only [Clopens.coe_finset_sup, Set.mem_iUnion] at hmem
      obtain ⟨p, _, hap⟩ := hmem
      exact (le_sup (f := fun p ↦ E i ⊓ D p) (mem_univ p)) (show a ∈ E i ⊓ D p from ⟨hai,hap⟩)
    refine ((cost_mono _ hle).trans (cost_sup_finset _ _ _)).trans
      ((sum_le_sum (fun p _ ↦ hi p)).trans ?_)
    simp only [sum_const, card_univ, nsmul_eq_mul]
    dsimp [d]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_add, mul_one, mul_comm δ]
    exact le_self_add

end MathlibExt.MeasureTheory.Talagrand

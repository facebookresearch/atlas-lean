/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Pruning divisibility classes under a mass budget

Each divisor class removed pays for its discarded elements only once. The weights and
thresholds are independent of the factorization of the denominators.

See [E. S. Croot III, *On a coloring conjecture about unit fractions* (Lemma 4 and
Proposition 2)][croot2003unitfractions].
-/

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- Every family `S` with real weights has a subfamily `T` on which each divisor `p ∈ P`
that occurs has weight at least its nonnegative threshold `b p` on the multiples of `p`.
The total weight lost is at most the sum of the thresholds. -/
public theorem exists_regular_subfamily (S P : Finset ℕ) (w b : ℕ → ℝ)
    (hb : ∀ p ∈ P, 0 ≤ b p) :
    ∃ T ⊆ S, (∑ n ∈ S, w n) - ∑ p ∈ P, b p ≤ ∑ n ∈ T, w n ∧
      ∀ p ∈ P, (∃ n ∈ T, p ∣ n) → b p ≤ ∑ n ∈ T with p ∣ n, w n := by
  classical
  induction P using Finset.strongInductionOn generalizing S with
  | _ P ih =>
    by_cases h : ∀ p ∈ P, (∃ n ∈ S, p ∣ n) → b p ≤ ∑ n ∈ S with p ∣ n, w n
    · exact ⟨S, Finset.Subset.rfl, sub_le_self _ (Finset.sum_nonneg hb), h⟩
    push Not at h
    obtain ⟨p, hp, _, hlt⟩ := h
    let R := S.filter fun n ↦ ¬p ∣ n
    obtain ⟨T, hT, hmass, hreg⟩ := ih (P.erase p) (Finset.erase_ssubset hp) R
      (fun u hu ↦ hb u (Finset.mem_of_mem_erase hu))
    refine ⟨T, hT.trans (Finset.filter_subset _ _), ?_, ?_⟩
    · have hsplit := S.sum_filter_add_sum_filter_not (p ∣ ·) w
      have hcost := P.sum_erase_add b hp
      dsimp only [R] at hmass
      linarith
    · intro u hu hex
      have hne : u ≠ p := by
        obtain ⟨n, hn, hud⟩ := hex
        exact fun he ↦ (Finset.mem_filter.mp (hT hn)).2 (he ▸ hud)
      exact hreg u (Finset.mem_erase.mpr ⟨hne, hu⟩) hex

private abbrev Regular (T P : Finset ℕ) (w b : ℕ → ℝ) : Prop :=
  ∀ p ∈ P, (∃ n ∈ T, p ∣ n) → b p ≤ ∑ n ∈ T with p ∣ n, w n

private theorem regular_erase_of_margin {T P : Finset ℕ} {w b : ℕ → ℝ} {a : ℕ}
    (ha : a ∈ T) (hreg : Regular T P w b)
    (hmargin : ∀ p ∈ P, p ∣ a → b p + w a ≤ ∑ n ∈ T with p ∣ n, w n) :
    Regular (T.erase a) P w b := by
  intro p hp hex
  rw [Finset.filter_erase]
  by_cases hpa : p ∣ a
  · rw [Finset.sum_erase_eq_sub (Finset.mem_filter.mpr ⟨ha, hpa⟩)]
    exact le_sub_iff_add_le.mpr (hmargin p hp hpa)
  · rw [Finset.erase_eq_of_notMem (fun h ↦ hpa (Finset.mem_filter.mp h).2)]
    obtain ⟨n, hn, hpn⟩ := hex
    exact hreg p hp ⟨n, Finset.mem_of_mem_erase hn, hpn⟩

/-- Let the weights on `S` lie in `[0,η]` with `η ≥ 0`, and let `b` be nonnegative on `P`.
If the total weight is at least `ν + ∑ p ∈ P, b p` and `∑ p ∈ P, (b p + η) < ν`, there is a
subfamily of weight in `[ν-η,ν)` in which every occurring `p ∈ P` has fiber weight at least
`b p`. -/
public theorem exists_regular_subfamily_in_interval {S P : Finset ℕ} {w b : ℕ → ℝ} {η ν : ℝ}
    (hη : 0 ≤ η) (hw : ∀ n ∈ S, 0 ≤ w n ∧ w n ≤ η) (hb : ∀ p ∈ P, 0 ≤ b p)
    (hbudget : (∑ p ∈ P, (b p + η)) < ν) (hstart : ν + ∑ p ∈ P, b p ≤ ∑ n ∈ S, w n) :
    ∃ E ⊆ S, (ν - η ≤ ∑ n ∈ E, w n) ∧ (∑ n ∈ E, w n) < ν ∧
      ∀ p ∈ P, (∃ n ∈ E, p ∣ n) → b p ≤ ∑ n ∈ E with p ∣ n, w n := by
  classical
  let C := S.powerset.filter fun T ↦ ν ≤ ∑ n ∈ T, w n ∧ Regular T P w b
  have hC : C.Nonempty := by
    obtain ⟨U, hU, hmass, hreg⟩ := exists_regular_subfamily S P w b hb
    exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU, by linarith, hreg⟩⟩
  obtain ⟨T, hT, hmin⟩ := C.exists_min_image Finset.card hC
  obtain ⟨hTS, hTν, hreg⟩ := Finset.mem_filter.mp hT
  have hsub := Finset.mem_powerset.mp hTS
  obtain ⟨R, hR, hRm, hRr⟩ := exists_regular_subfamily T P w (fun p ↦ b p + η)
    (fun p hp ↦ add_nonneg (hb p hp) hη)
  have hRpos : 0 < ∑ n ∈ R, w n := by linarith
  obtain ⟨a, ha, _⟩ := (Finset.sum_pos_iff_of_nonneg fun n hn ↦ (hw n (hsub (hR hn))).1).mp hRpos
  have haT := hR ha
  have hsize := (hw a (hsub haT)).2
  have hnew : Regular (T.erase a) P w b := by
    apply regular_erase_of_margin haT hreg
    intro p hp hpa
    exact ((add_le_add_right hsize (b p)).trans (hRr p hp ⟨a, ha, hpa⟩)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hR)
        fun n hn _ ↦ (hw n (hsub (Finset.mem_filter.mp hn).1)).1)
  have hES := (T.erase_subset a).trans hsub
  refine ⟨T.erase a, hES, ?_, ?_, hnew⟩
  · have hsum := T.sum_erase_add w haT
    linarith
  · apply lt_of_not_ge
    intro h
    have hm := hmin (T.erase a) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hES, h, hnew⟩)
    exact (Finset.card_erase_lt_of_mem haT).not_ge hm

end MathlibExt.NumberTheory.CrootUnitFractions

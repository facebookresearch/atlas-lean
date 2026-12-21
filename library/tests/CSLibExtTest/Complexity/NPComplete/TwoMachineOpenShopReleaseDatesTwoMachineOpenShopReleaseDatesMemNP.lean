/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDatesTwoMachineOpenShopReleaseDatesMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates

open TwoMachineFlowShopReleaseDates (TwoMachineFlowShopReleaseDatesInstance WellFormed)
open BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private abbrev crossed : TwoMachineFlowShopReleaseDatesInstance :=
  ((2, [[1, 2], [2, 1]], 5), [1, 2])

private theorem crossed_accepts : twoMachineOpenShopReleaseDatesDec (bitEncode crossed) = true := by
  have hw : WellFormed crossed := by unfold WellFormed; decide
  have hf : TwoMachineOpenShopReleaseDatesFeasible crossed :=
    ⟨fun p j => if p.val = j.val then 1 + j.val else 3, by decide, by decide, by decide, by decide⟩
  simp [twoMachineOpenShopReleaseDatesDec, bitDecode_bitEncode, hw, hf]

private abbrev crowded : TwoMachineFlowShopReleaseDatesInstance :=
  ((2, [[2, 1], [2, 1]], 4), [1, 1])

private theorem crowded_rejects :
    twoMachineOpenShopReleaseDatesDec (bitEncode crowded) = false := by
  have hf : ¬ TwoMachineOpenShopReleaseDatesFeasible crowded := by
    rintro ⟨σ, hd, hm, _, hr⟩
    have d₀ := hd 0 0
    have d₁ := hd 0 1
    have r₀ := hr 0 0
    have r₁ := hr 0 1
    have h := hm 0 0 1 (by decide)
    change σ 0 0 + 2 ≤ 4 at d₀
    change σ 0 1 + 2 ≤ 4 at d₁
    change 1 ≤ σ 0 0 at r₀
    change 1 ≤ σ 0 1 at r₁
    change σ 0 0 + 2 ≤ σ 0 1 ∨ σ 0 1 + 2 ≤ σ 0 0 at h
    omega
  simp [twoMachineOpenShopReleaseDatesDec, bitDecode_bitEncode, hf]

private abbrev short : TwoMachineFlowShopReleaseDatesInstance :=
  ((2, [[1, 1]], 2), [1])

private theorem short_rejects :
    twoMachineOpenShopReleaseDatesDec (bitEncode short) = false := by
  have hf : ¬ TwoMachineOpenShopReleaseDatesFeasible short := by
    rintro ⟨σ, hd, _, hs, hr⟩
    have d₀ := hd 0 0
    have d₁ := hd 1 0
    have r₀ := hr 0 0
    have r₁ := hr 1 0
    have h := hs 0 0 1 (by decide)
    change σ 0 0 + 1 ≤ 2 at d₀
    change σ 1 0 + 1 ≤ 2 at d₁
    change 1 ≤ σ 0 0 at r₀
    change 1 ≤ σ 1 0 at r₁
    change σ 0 0 + 1 ≤ σ 1 0 ∨ σ 1 0 + 1 ≤ σ 0 0 at h
    omega
  simp [twoMachineOpenShopReleaseDatesDec, bitDecode_bitEncode, hf]

private abbrev late : TwoMachineFlowShopReleaseDatesInstance :=
  ((2, [[1, 1]], 3), [3])

private theorem late_rejects :
    twoMachineOpenShopReleaseDatesDec (bitEncode late) = false := by
  have hf : ¬ TwoMachineOpenShopReleaseDatesFeasible late := by
    rintro ⟨σ, hd, _, _, hr⟩
    have h := hd 0 0
    have r := hr 0 0
    change σ 0 0 + 1 ≤ 3 at h
    change 3 ≤ σ 0 0 at r
    omega
  simp [twoMachineOpenShopReleaseDatesDec, bitDecode_bitEncode, hf]

private abbrev extraRelease : TwoMachineFlowShopReleaseDatesInstance :=
  ((2, [[1, 2], [2, 1]], 5), [1, 2, 0])

private theorem extraRelease_rejects :
    twoMachineOpenShopReleaseDatesDec (bitEncode extraRelease) = false := by
  have hw : ¬ WellFormed extraRelease := by unfold WellFormed; decide
  simp [twoMachineOpenShopReleaseDatesDec, bitDecode_bitEncode, hw]

example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode crossed).length ∧ R (bitEncode crossed, w)) ∧
    (∀ x ∈ [bitEncode crowded, bitEncode short, bitEncode late, bitEncode extraRelease, [true]],
      ¬ (∃ w, w.length ≤ p.eval x.length ∧ R (x, w))) := by
  obtain ⟨p, R, hR, h⟩ := twoMachineOpenShopReleaseDates_mem_NP
  refine ⟨p, R, hR, (h _).mp crossed_accepts, ?_⟩
  have hd : bitDecode (α := TwoMachineFlowShopReleaseDatesInstance) [true] = none := rfl
  have truncated_rejects : twoMachineOpenShopReleaseDatesDec [true] = false := by
    simp [twoMachineOpenShopReleaseDatesDec, hd]
  intro x hx hw
  have ha := (h x).mpr hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · simp only [crowded_rejects, Bool.false_eq_true] at ha
  · simp only [short_rejects, Bool.false_eq_true] at ha
  · simp only [late_rejects, Bool.false_eq_true] at ha
  · simp only [extraRelease_rejects, Bool.false_eq_true] at ha
  · simp only [truncated_rejects, Bool.false_eq_true] at ha

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates

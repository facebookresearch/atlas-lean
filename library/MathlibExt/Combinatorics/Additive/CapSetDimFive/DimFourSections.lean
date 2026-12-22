/-
Copyright (c) 2026 Katsutoshi Hashimoto

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

MIT License. This file is adapted from Katsutoshi Hashimoto's cap-set-flag-lean4
at commit 9aca1739840709fe9da9b51a40950cd1f8bd6851:
CapSetFlag/Basic.lean, CapSetFlag/HyperplaneIdentities.lean,
CapSetFlag/CodimTwoFlag.lean, CapSetFlag/GridSymmetry.lean,
CapSetFlag/ExactSmallCaps.lean, and CapSetFlag/ExactDim5.lean.

ATLAS retains only the dependency closure for dimension five, adjusts it to the
pinned toolchain, and connects it to Mathlib's progression-free sets and the
existing dimension-three and dimension-four bounds.
-/

module

public import MathlibExt.Combinatorics.Additive.CapSetDimFive.Basic

/-!
# Largest cap set in dimension five: sections of four-dimensional caps

No cap of 19 or 20 points in dimension four has hyperplane sections of the sizes that
`forb4_19` and `forb4_20` list, so the hyperplane sections of every cap in dimension four
satisfy `validLine4Clean`. Both exclusions are certificates checked in Lean's kernel.
-/

public section

namespace MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted
namespace CapSetDimFive.Internal

set_option maxHeartbeats 1600000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma no_forb4_19 : ∀ (s : Finset (Point 4)), IsCap s → s.card = 19 →
    ∀ γ₀ : Point 4, γ₀ ≠ 0 →
      forb4_19 (fiber s γ₀ 0).card (fiber s γ₀ 1).card (fiber s γ₀ 2).card = false :=
  exclude_via_sym (n := 2) (R₁ := 9) (R₂ := 4) (M := 19)
    upperBound_2 upperBound_3 validLine3Clean validLine3Clean_sym validLine3Clean_holds
    forb4_19 forb4_19_swap (by decide) cert4_f19_sortedPencils vl3Clean_sortedRows vl3Clean_rows
    (by
      simp only [← List.contains_iff_mem]
      decide +kernel)
    (by
      simp only [← List.contains_iff_mem]
      decide +kernel)
    (by
      simp only [← List.contains_iff_mem]
      decide +kernel)
    10000 (-10000) (-52964160) (-51609984) 712532
    cert4_f19_wCnt cert4_f19_wPC cert4_f19_wQ cert4_f19_wC
    (coupled_forb_of_check forb4_19_sym12 forb4_19_swap rfl) rfl (by decide)

set_option maxHeartbeats 400000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma no_forb4_20 : ∀ (s : Finset (Point 4)), IsCap s → s.card = 20 →
    ∀ γ₀ : Point 4, γ₀ ≠ 0 →
      forb4_20 (fiber s γ₀ 0).card (fiber s γ₀ 1).card (fiber s γ₀ 2).card = false :=
  exclude_via_sym (n := 2) (R₁ := 9) (R₂ := 4) (M := 20)
    upperBound_2 upperBound_3 validLine3Clean validLine3Clean_sym validLine3Clean_holds
    forb4_20 forb4_20_swap (by decide) cert4_f20_sortedPencils vl3Clean_sortedRows vl3Clean_rows
    (by
      simp only [← List.contains_iff_mem]
      decide +kernel)
    (by
      simp only [← List.contains_iff_mem]
      decide +kernel)
    (by
      simp only [← List.contains_iff_mem]
      decide +kernel)
    1000 1000 (-13088800) (-9318496) 167358
    cert4_f20_wCnt cert4_f20_wPC cert4_f20_wQ cert4_f20_wC
    (coupled_forb_of_check forb4_20_sym12 forb4_20_swap rfl) rfl (by decide)

lemma validLine4Clean_holds (s' : Finset (Point 4)) (hs' : IsCap s')
    (γ' : Point 4) (hγ' : γ' ≠ 0) :
    validLine4Clean (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true := by
  unfold validLine4Clean
  have h0 := fiber_upperBound upperBound_3 hs' hγ' 0
  have h1 := fiber_upperBound upperBound_3 hs' hγ' 1
  have h2 := fiber_upperBound upperBound_3 hs' hγ' 2
  have hsum := fiber_card_sum s' γ'
  have hle20 := upperBound_4 s' hs'
  have hb : (Nat.ble (fiber s' γ' 0).card 9 && Nat.ble (fiber s' γ' 1).card 9 &&
      Nat.ble (fiber s' γ' 2).card 9 && Nat.ble ((fiber s' γ' 0).card + (fiber s' γ' 1).card +
        (fiber s' γ' 2).card) 20) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq]; omega
  rw [hb, Bool.true_and]
  have hn19 : (Nat.beq ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 19 &&
      forb4_19 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card) = false := by
    by_cases hc19 : s'.card = 19
    · rw [no_forb4_19 s' hs' hc19 γ' hγ', Bool.and_false]
    · have : Nat.beq ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 19 =
      false :=
        nat_beq_false_of_ne (by omega)
      rw [this, Bool.false_and]
  have hn20 : (Nat.beq ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 20 &&
      forb4_20 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card) = false := by
    by_cases hc20 : s'.card = 20
    · rw [no_forb4_20 s' hs' hc20 γ' hγ', Bool.and_false]
    · have : Nat.beq ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 20 =
      false :=
        nat_beq_false_of_ne (by omega)
      rw [this, Bool.false_and]
  simp [hn19, hn20]

end CapSetDimFive.Internal

end MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Elbow
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Hairpin
import Mathlib.Tactic.FinCases

/-!
# Coordinates of the replacements

The origin is the first bend. The approach heads up in the frame and
the next segment heads right. The eight private vertices fit in the
tube because each coordinate differs by at most one unit from the
scaled bend or from the scaled middle segment.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

private theorem slide_zero (u : ℤ × ℤ) (i : Fin 4) : slide u i 0 = u := by
  fin_cases i <;> simp [slide]

private theorem Axes.bounds (F : Axes) {a b l : ℤ}
    (ha : -1 ≤ a) (hb : a ≤ l + 1) (hc : -1 ≤ b) (hd : b ≤ 1) :
    let z := F.point a b
    let w := slide F.o F.i l
    (min F.o.1 w.1 - 1 ≤ z.1 ∧ z.1 ≤ max F.o.1 w.1 + 1) ∧
    (min F.o.2 w.2 - 1 ≤ z.2 ∧ z.2 ≤ max F.o.2 w.2 + 1) := by
  rcases F with ⟨o, i, j, hi, hj⟩
  fin_cases i <;> fin_cases j <;>
    first | exact (hi rfl).elim | exact (hj rfl).elim |
      simp [point, slide]; omega

namespace Tube

variable {x y b c : ℤ × ℤ} {i j : Fin 4} {I S : Set (ℤ × ℤ)}

/-- Replace an approach and perpendicular departure by the one-turn
device after scaling by three. Both endpoints must lie on the route
`S`, the bend and both open segments in the designated interior `I ⊆ S`. -/
theorem elbow (e : Link) (h₁ : Goes x b j) (h₂ : Goes b y i) (hne : i ≠ j)
    (hp : i ≠ j + 2) (hs : I ⊆ S) (hx : x ∈ S) (hy : y ∈ S) (hb : b ∈ I)
    (ha : ∀ z, Between x b z j → z ∈ I) (hd : ∀ z, Between b y z i → z ∈ I) :
    ∃ p, Patch e 1 (triple x) (triple y) (Tube I S) p := by
  let F : Axes := ⟨triple b, i, j, hne, hp⟩
  obtain ⟨r, hr, hu⟩ := h₁.rev.forward
  obtain ⟨s, ht, hv⟩ := h₂.forward
  rw [slide_flip] at hu
  have h₀ : F.point 0 0 = triple b := by simp [F, Axes.point, slide_zero]
  have h₃ : triple x = F.point 0 (-r) := by simpa [F, Axes.point, slide_zero] using hu
  have h₄ : triple y = F.point s 0 := by simpa [F, Axes.point, slide_zero] using hv
  rw [h₃, h₄]
  apply F.elbow e r s hr ht
  · intro a d h₅ h₆ h₇ h₈
    refine ⟨b, ?_, .inl hb⟩
    have h := F.bounds (l := 0) h₅ h₆ h₇ h₈
    simpa [F, slide_zero, Near, triple, and_assoc] using h
  · intro t ht₁ ht₂
    apply segment hx (hs hb) hs ha
    rw [h₃, ← h₀]
    exact ⟨F.up ht₁ _, F.up ht₂ _⟩
  · intro t ht₁ ht₂
    apply segment (hs hb) hy hs hd
    rw [h₄, ← h₀]
    exact ⟨F.right ht₁ _, F.right ht₂ _⟩

/-- Replace a path with two equal turns by the weight-two device after
scaling by three. The two leads run toward the two bends with the
same heading, perpendicular to the middle segment. Both outer endpoints
must lie on the route `S`, both open leads and the entire middle
segment in the designated interior `I ⊆ S`. -/
theorem hairpin (e : Link) (h₁ : Goes x b j) (h₂ : Goes b c i) (h₃ : Goes y c j)
    (hne : i ≠ j) (hp : i ≠ j + 2) (hs : I ⊆ S) (hx : x ∈ S) (hy : y ∈ S)
    (hm : Span b c i ⊆ I) (ha : ∀ z, Between x b z j → z ∈ I)
    (hd : ∀ z, Between y c z j → z ∈ I) :
    ∃ p, Patch e 2 (triple x) (triple y) (Tube I S) p := by
  let F : Axes := ⟨triple b, i, j, hne, hp⟩
  obtain ⟨r, hr, hu⟩ := h₁.rev.forward
  obtain ⟨l, hl, hw⟩ := h₂.forward
  obtain ⟨s, ht, hv⟩ := h₃.rev.forward
  rw [slide_flip] at hu hv
  have h₀ : F.point 0 0 = triple b := by simp [F, Axes.point, slide_zero]
  have h₄ : triple x = F.point 0 (-r) := by simpa [F, Axes.point, slide_zero] using hu
  have h₅ : triple c = F.point l 0 := by simpa [F, Axes.point, slide_zero] using hw
  have h₆ : triple y = F.point l (-s) := by rw [hw] at hv; exact hv
  rw [h₄, h₆]
  apply F.hairpin e r l s hr hl ht
  · intro a d h₇ h₈ h₉ h₁₀
    have h := F.bounds (l := l) h₇ h₈ (by omega) h₁₀
    apply strip h₂ hm <;> rw [hw]
    · exact h.1
    · exact h.2
  · intro t ht₁ ht₂
    apply segment hx (hs (hm (.inl rfl))) hs ha
    rw [h₄, ← h₀]
    exact ⟨F.up ht₁ _, F.up ht₂ _⟩
  · intro t ht₁ ht₂
    apply segment hy (hs (hm (.inr (.inl rfl)))) hs hd
    rw [h₆, h₅]
    exact ⟨F.up ht₁ _, F.up ht₂ _⟩

end Tube

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Coordinates

/-!
# Prefix hulls and restriction of thinness to a coordinate interval

If a clopen `X` is thin for `ν` at the indices in `I`, the rank-`n` hull of its pullback under
any rank-`m` prefix retraction is thin for the same `ν` at the indices in `I ∩ (m,n]`.

## References

* [M. Talagrand, *Maharam's problem* (§2, (2.8); §5, Lemma 5.2)][talagrand2006maharam]
-/

@[expose] public section

open TopologicalSpace

namespace MathlibExt.MeasureTheory.Talagrand

/-- Finite prefixes through rank `n`. -/
abbrev Prefix (n : ℕ) := (i : Fin (n + 1)) → Fin (2 ^ i.val)

/-- Retain the coordinates through rank `n`. -/
def restrictPrefix (n : ℕ) (x : Point) : Prefix n := fun i ↦ x i.val

/-- Two prefixes are equal precisely when the points agree through their last rank. -/
theorem prefix_eq_iff {n : ℕ} {x y : Point} :
    restrictPrefix n x = restrictPrefix n y ↔ Agree n x y := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, Nat.lt_succ_of_le hi⟩
  · exact fun h ↦ funext fun i ↦ h i.val (Nat.lt_succ_iff.mp i.isLt)

/-- The atom of rank `n` containing `z`. -/
def atom (n : ℕ) (z : Point) : Event :=
  ⟨restrictPrefix n ⁻¹' {restrictPrefix n z}, (isClopen_discrete _).preimage
    (continuous_pi fun i ↦ continuous_apply i.val)⟩

/-- The union of the atoms of rank `n` that meet `X`. -/
def hull (n : ℕ) (X : Event) : Event :=
  ⟨restrictPrefix n ⁻¹' (restrictPrefix n '' (X : Set Point)), (isClopen_discrete _).preimage
    (continuous_pi fun i ↦ continuous_apply i.val)⟩

/-- Membership in a hull is witnessed by a point of the event with the given prefix. -/
theorem mem_hull {n : ℕ} {X : Event} {x : Point} :
    x ∈ hull n X ↔ ∃ y ∈ X, Agree n y x := by
  change (∃ y ∈ X, restrictPrefix n y = restrictPrefix n x) ↔ _
  simp only [prefix_eq_iff]

/-- Prefix replacement preserves agreement between two points at any fixed rank. -/
theorem Agree.pin {n : ℕ} {x y : Point} (h : Agree n x y) (m : ℕ) (z : Point) :
    Agree n (pin m z x) (pin m z y) := by
  intro i hi
  simp only [Talagrand.pin, h i hi]

/-- Freezing the same length of prefix twice discards the first prefix. -/
theorem pin_pin (m : ℕ) (u v x : Point) : pin m u (pin m v x) = pin m u x := by
  funext i
  by_cases h : i ≤ m <;> simp [pin, h]

/-- Within an atom on the longer prefix, the two prefix replacements coincide. -/
theorem pin_splice {m₀ m : ℕ} (hm : m₀ ≤ m) (z y x : Point) (ha : Agree m x y) :
    pin m (pin m₀ z y) x = pin m₀ z x := by
  funext i
  by_cases hi : i ≤ m₀
  · simp [pin, hi, hi.trans hm]
  · by_cases him : i ≤ m
    · simp [pin, hi, him, ha i him]
    · simp [pin, hi, him]

/-- Freezing the prefix at the left endpoint and taking the hull at the right endpoint
preserves all the thinness tests indexed within that interval. -/
theorem Thin.restrict_interval {ν : Event → ENNReal} {I : Finset ℕ} {X : Event} (h : Thin ν I X)
    (m₀ n₀ : ℕ) (z : Point) : Thin ν (I.filter (fun i ↦ m₀ < i ∧ i ≤ n₀))
      (hull n₀ (pinPreimage m₀ z X)) := by
  intro m hm n hn hmn u
  obtain ⟨hmI, hm₀, _⟩ := Finset.mem_filter.mp hm
  obtain ⟨hnI, _, hn₀⟩ := Finset.mem_filter.mp hn
  let v := pin m₀ z u
  obtain ⟨C, hrank, _, hhole, hmass⟩ := h m hmI n hnI hmn v
  let D := atom m u ⊓ pinPreimage m v C
  have memD (x : Point) : x ∈ D ↔ Agree m x u ∧ pin m v x ∈ C := by
    change (restrictPrefix m x = restrictPrefix m u ∧ _) ↔ _
    rw [prefix_eq_iff]
    rfl
  have hD : AtRank n D := by
    intro x y hxy
    rw [memD, memD, hrank _ _ (hxy.pin m v)]
    have he : restrictPrefix m x = restrictPrefix m y := prefix_eq_iff.mpr
      (fun i hi ↦ hxy i (hi.trans hmn.le))
    simp only [← prefix_eq_iff, he]
  refine ⟨D, hD, fun x hx ↦ ((memD x).mp hx).1, ?_, ?_⟩
  · apply Clopens.coe_disjoint.mp
    refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
    obtain ⟨y, hy, hag⟩ := mem_hull.mp hx'
    have hyD := (hD y x (fun i hi ↦ hag i (hi.trans hn₀))).mpr hx
    obtain ⟨hyu, hCy⟩ := (memD y).mp hyD
    rw [show pin m v y = pin m₀ z y from pin_splice hm₀.le z u y hyu] at hCy
    exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr hhole) hCy hy
  · suffices pinPreimage m u D = pinPreimage m v C by rwa [this]
    apply SetLike.ext
    intro x
    change pin m u x ∈ D ↔ pin m v x ∈ C
    rw [memD, pin_pin]
    exact and_iff_right (fun i hi ↦ by simp [pin, hi])

end MathlibExt.MeasureTheory.Talagrand

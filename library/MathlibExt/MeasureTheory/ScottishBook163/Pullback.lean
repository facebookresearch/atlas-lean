/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Interval

/-!
# Pulling thin marks back across unchanged coordinate intervals

Let `ν` be monotone and `m ≤ n`. If a clopen is thin at `(m,n)` for `ν`, its preimage under
any continuous prefix-preserving map that fixes every coordinate in `(m,n]` is thin there too.

## References

* [M. Talagrand, *Maharam's problem* (§5, Lemma 5.5, (5.11))][talagrand2006maharam]
-/

@[expose] public section

open TopologicalSpace

namespace MathlibExt.MeasureTheory.Talagrand

/-- Agreement through each rank in the source implies agreement through that rank in the image. -/
def PreservesPrefixes (f : Point → Point) : Prop := ∀ n x y, Agree n x y → Agree n (f x) (f y)

/-- Preimage of a clopen event under a continuous self-map. -/
def pull (f : Point → Point) (hf : Continuous f) (c : Event) : Event :=
  ⟨f ⁻¹' c, c.isClopen.preimage hf⟩

/-- Enlarging the last rank of a hole does not change its eligibility. -/
theorem ThinAt.mono_right {ν : Event → ENNReal} {m n r : ℕ} {X : Event} (h : ThinAt ν m n X)
    (hnr : n ≤ r) : ThinAt ν m r X := by
  intro z
  obtain ⟨C, ha, hc, hd, hs⟩ := h z
  exact ⟨C, fun x y hxy ↦ ha x y (fun i hi ↦ hxy i (hi.trans hnr)), hc, hd, hs⟩

/-- A prefix-preserving map fixing the coordinates in `(m,n]` preserves the thinness test
for `(m,n)` under preimage. -/
theorem ThinAt.pull_fixed {ν : Event → ENNReal} (hν : Monotone ν) {m n : ℕ} (hmn : m ≤ n)
    {X : Event} (hX : ThinAt ν m n X) {f : Point → Point} (hf : Continuous f)
    (hp : PreservesPrefixes f) (hfix : ∀ x i, m < i → i ≤ n → f x i = x i) :
    ThinAt ν m n (pull f hf X) := by
  intro u
  obtain ⟨C, hrank, _, hdis, hmass⟩ := hX (f u)
  let D := atom m u ⊓ pull f hf C
  have hd (x : Point) : x ∈ D ↔ Agree m x u ∧ f x ∈ C := by
    change (restrictPrefix m x = restrictPrefix m u ∧ _) ↔ _
    rw [prefix_eq_iff]
    rfl
  refine ⟨D, ?_, fun x hx ↦ ((hd x).mp hx).1, ?_, hmass.trans (hν ?_)⟩
  · intro x y hxy
    have he : restrictPrefix m x = restrictPrefix m y :=
      prefix_eq_iff.mpr (fun i hi ↦ hxy i (hi.trans hmn))
    simp only [hd, ← prefix_eq_iff, he, hrank _ _ (hp _ _ _ hxy)]
  · exact Clopens.coe_disjoint.mp (Set.disjoint_left.mpr fun x hx hy ↦
      Set.disjoint_left.mp (Clopens.coe_disjoint.mpr hdis) ((hd x).mp hx).2 hy)
  · intro y hy
    change pin m u y ∈ D
    have hag : Agree m (pin m u y) u := fun i hi ↦ by simp [pin, hi]
    refine (hd _).mpr ⟨hag, (hrank _ _ ?_).mp (show pin m (f u) y ∈ C from hy)⟩
    intro i hi
    by_cases him : i ≤ m
    · simpa [pin, him] using (hp m _ _ hag i him).symm
    · rw [hfix _ i (Nat.lt_of_not_ge him) hi]
      simp [pin, him]

end MathlibExt.MeasureTheory.Talagrand

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.GuardSeparator

/-!
# Placing guard groups between the retained middle groups

Even positions are retained and odd positions provide guards immediately before and after each
retained group. The extra initial guard isolates one middle group from all the others.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Form" => Space →ᵃ[ℝ] ℝ

/-- **Main group index.** In a list of $2N+3$ groups, the $r$th main group occupies position
$2r+2$, with indices starting at zero. -/
@[expose] public def mainIndex {N : ℕ} (r : Fin N) : Fin (2 * N + 3) := ⟨2 * r + 2, by omega⟩

private def beforeIndex {N : ℕ} (r : Fin N) : Fin (2 * N + 3) := ⟨2 * r + 1, by omega⟩
private def afterIndex {N : ℕ} (r : Fin N) : Fin (2 * N + 3) := ⟨2 * r + 3, by omega⟩

/-- **Guards for a triple of main groups.** In a list of $2N+3$ nonempty groups whose increasing
four-point transversals all have the same strict orientation, take main indices $a<b<c$. Three
functionals have signs $(+,-,+)$ on main group $b$, $(-,+,+)$ on groups $r<a$ or $b<r\le c$,
and $(-,-,-)$ on all remaining main groups. -/
public theorem exists_cluster_separators {N : ℕ} (C : Fin (2 * N + 3) → Set Space)
    (hC : ∀ i, (C i).Nonempty) (pos : Bool) (hor : ∀ t : Fin 4 → Fin (2 * N + 3), StrictMono t →
      ∀ q : Fin 4 → Space, (∀ i, q i ∈ C (t i)) →
      if pos then 0 < augmentedDet q else augmentedDet q < 0)
    {a b c : Fin N} (hab : a < b) (hbc : b < c) :
    ∃ F : Fin 3 → Form, ∀ r z, z ∈ C (mainIndex r) →
      if r = b then 0 < F 0 z ∧ F 1 z < 0 ∧ 0 < F 2 z
      else if r < a ∨ b < r ∧ r ≤ c then F 0 z < 0 ∧ 0 < F 1 z ∧ 0 < F 2 z
      else F 0 z < 0 ∧ F 1 z < 0 ∧ F 2 z < 0 := by
  choose x hx using hC
  have guard (i j k : Fin (2 * N + 3)) (hij : i < j) (hjk : j < k) :=
    alternating_guard_separator C pos hor hij hjk (hx i) (hx j) (hx k)
  have lt_bef (r s : Fin N) : mainIndex r < beforeIndex s ↔ r < s := by
    change 2 * r.val + 2 < 2 * s.val + 1 ↔ r.val < s.val; omega
  have bef_lt (r s : Fin N) : beforeIndex s < mainIndex r ↔ s ≤ r := by
    change 2 * s.val + 1 < 2 * r.val + 2 ↔ s.val ≤ r.val; omega
  have lt_aft (r s : Fin N) : mainIndex r < afterIndex s ↔ r ≤ s := by
    change 2 * r.val + 2 < 2 * s.val + 3 ↔ r.val ≤ s.val; omega
  have aft_lt (r s : Fin N) : afterIndex s < mainIndex r ↔ s < r := by
    change 2 * s.val + 3 < 2 * r.val + 2 ↔ s.val < r.val; omega
  have hneB (r s : Fin N) : mainIndex r ≠ beforeIndex s := by
    intro he; have hv := congrArg Fin.val he; change 2 * r.val + 2 = 2 * s.val + 1 at hv; omega
  have hneA (r s : Fin N) : mainIndex r ≠ afterIndex s := by
    intro he; have hv := congrArg Fin.val he; change 2 * r.val + 2 = 2 * s.val + 3 at hv; omega
  let zero : Fin (2 * N + 3) := ⟨0, by omega⟩
  obtain ⟨f, hf⟩ := guard zero (beforeIndex b) (afterIndex b)
    (by change 0 < 2 * b.val + 1; omega) (by change 2 * b.val + 1 < 2 * b.val + 3; omega)
  obtain ⟨g, hg⟩ := guard (beforeIndex a) (afterIndex b) (afterIndex c)
    (by change 2 * a.val + 1 < 2 * b.val + 3; omega)
    (by change 2 * b.val + 3 < 2 * c.val + 3; omega)
  obtain ⟨h, hh⟩ := guard (beforeIndex a) (beforeIndex b) (afterIndex c)
    (by change 2 * a.val + 1 < 2 * b.val + 1; omega)
    (by change 2 * b.val + 1 < 2 * c.val + 3; omega)
  refine ⟨![f,g,h], ?_⟩
  intro r z hz
  have hzero : mainIndex r ≠ zero := fun he ↦ by
    have hv := congrArg Fin.val he; change 2 * r.val + 2 = 0 at hv; omega
  have fz := hf _ hzero (hneB r b) (hneA r b) z hz
  have gz := hg _ (hneB r a) (hneA r b) (hneA r c) z hz
  have hz' := hh _ (hneB r a) (hneB r b) (hneA r c) z hz
  have hlt : ¬ mainIndex r < zero := Nat.not_lt_zero _
  simp only [hlt, false_or, lt_bef, bef_lt, lt_aft, aft_lt] at fz gz hz'
  by_cases hr : r = b
  · subst r
    simpa [hab.not_gt, hbc.le] using And.intro (by simpa using fz : 0 < f z)
      (And.intro (by simpa [hab.not_gt] using gz : g z < 0) (by simpa [hbc.le] using hz' : 0 < h z))
  · have he : ¬ (b ≤ r ∧ r ≤ b) := fun h ↦ hr (le_antisymm h.2 h.1)
    have he' : (r < a ∨ b ≤ r ∧ r ≤ c) ↔ r < a ∨ b < r ∧ r ≤ c := by omega
    simp only [he, ite_false] at fz
    simp only [he'] at hz'
    by_cases left : r < a ∨ b < r ∧ r ≤ c <;> simp_all

end MathlibExt.Combinatorics.ConvexPosition3D

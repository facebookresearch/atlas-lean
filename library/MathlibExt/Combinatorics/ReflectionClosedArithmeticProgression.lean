/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Ring

/-!
# Reflection-closed subsets of an interval are arithmetic progressions

A finite set `S ⊆ {0, …, r}` is closed under the reflections `z = 2x - y` and `z = 2y - x` (whenever the
result lies in `{0, …, r}`) if and only if `S` is empty or is the trace on `{0, …, r}` of a full arithmetic
progression `{c + q d : q ∈ ℤ}` with `c < d ≤ r + 1`.

## Main declarations

* `Finset.reflection_closed_iff_eq_empty_or_arithmeticProgression`
-/

@[expose] public section

namespace Finset

/-- For `S ⊆ {0, …, r}`: closure under `z = 2x - y`, `z = 2y - x` (within `{0, …, r}`) holds iff `S = ∅` or
`S = {z ≤ r | z ≡ c mod d}` for some `c < d ≤ r + 1`. -/
theorem reflection_closed_iff_eq_empty_or_arithmeticProgression
    (r : ℕ) (S : Finset ℕ)
    (hbound : ∀ z, z ∈ S → z ≤ r) :
    ((∀ x, x ∈ S → ∀ y, y ∈ S → ∀ z, z ≤ r →
        ((z : ℤ) = 2 * (x : ℤ) - (y : ℤ) ∨
         (z : ℤ) = 2 * (y : ℤ) - (x : ℤ)) → z ∈ S) ↔
      S = ∅ ∨
        ∃ c d : ℕ, c ≤ r ∧ 0 < d ∧ d ≤ r + 1 ∧ c < d ∧
          ∀ z, z ≤ r →
            (z ∈ S ↔ ∃ q : ℤ, (z : ℤ) = (c : ℤ) + q * (d : ℤ))) := by
  constructor
  · intro hperiodic
    refine S.eq_empty_or_nonempty.imp_right fun hne ↦ ?_
    have hreflect : ∀ {x y z : ℕ}, x ∈ S → y ∈ S → z ≤ r → z + y = 2 * x → z ∈ S :=
      fun {x y z} hx hy hz h ↦ hperiodic x hx y hy z hz (.inl (by omega))
    -- `c` is the least element of `S`, and `c + d` the next one (`d = r + 1` if there is none).
    obtain ⟨c, hc, hcmin⟩ := Nat.findX hne
    have hcr := hbound c hc
    have hex : ∃ d, 0 < d ∧ (c + d ∈ S ∨ d = r + 1) := ⟨r + 1, by omega, .inr rfl⟩
    have hdr : Nat.find hex ≤ r + 1 := Nat.find_min' hex ⟨by omega, .inr rfl⟩
    obtain ⟨hdpos, hd⟩ := Nat.find_spec hex
    have hdmin : ∀ e, 0 < e → e < Nat.find hex → c + e ∉ S :=
      fun e he hed hmem ↦ Nat.find_min hex hed ⟨he, .inl hmem⟩
    generalize Nat.find hex = d at hdr hdpos hd hdmin
    have hcd : c < d := by
      by_contra! hdc
      have hmem : c + d ∈ S := hd.resolve_right (by omega)
      exact hcmin (c - d) (by omega) (hreflect hc hmem (by omega) (by omega))
    have hmul : ∀ q, c + q * d ≤ r → c + q * d ∈ S := by
      intro q
      induction q using Nat.twoStepInduction with
      | zero => simp [hc]
      | one => exact fun h ↦ by simpa using hd.resolve_right (by omega)
      | more q ih₀ ih₁ =>
        intro h
        simp only [Nat.add_mul] at h ih₁ ⊢
        exact hreflect (ih₁ (by omega)) (ih₀ (by omega)) h (by omega)
    have hgap : ∀ q e, 0 < e → e < d → c + q * d + e ∉ S := by
      intro q
      induction q with
      | zero => simpa using hdmin
      | succ q ih =>
        intro e he hed hmem
        have hle := hbound _ hmem
        have hq := hmul (q + 1) (by omega)
        rw [Nat.succ_mul] at hle hmem hq
        exact ih (d - e) (by omega) (by omega) (hreflect hq hmem (by omega) (by omega))
    refine ⟨c, d, hcr, hdpos, hdr, hcd, fun z hz ↦ ⟨fun hzS ↦ ?_, ?_⟩⟩
    · have hcz : c ≤ z := not_lt.mp fun h ↦ hcmin z h hzS
      have hdiv := Nat.div_add_mod' (z - c) d
      have hmod : (z - c) % d = 0 := by
        by_contra hmod
        refine hgap ((z - c) / d) _ (Nat.pos_of_ne_zero hmod) (Nat.mod_lt _ hdpos) ?_
        rwa [add_assoc, hdiv, Nat.add_sub_of_le hcz]
      exact ⟨((z - c) / d : ℕ), by exact_mod_cast (by omega : z = c + (z - c) / d * d)⟩
    · rintro ⟨q, hq⟩
      have hpos : 0 < (q + 1) * (d : ℤ) := by
        rw [add_mul]
        omega
      have hq0 := pos_of_mul_pos_left hpos (by omega)
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
      obtain rfl : z = c + n * d := by exact_mod_cast hq
      exact hmul n hz
  · rintro (rfl | ⟨c, d, hc, hdpos, hdr, hcd, hprogression⟩)
    · simp
    · intro x hx y hy z hz hreflect
      have hxrep := (hprogression x (hbound x hx)).mp hx
      have hyrep := (hprogression y (hbound y hy)).mp hy
      rcases hxrep with ⟨qx, hx⟩
      rcases hyrep with ⟨qy, hy⟩
      apply (hprogression z hz).mpr
      rcases hreflect with hreflect | hreflect
      · refine ⟨2 * qx - qy, ?_⟩
        rw [hreflect, hx, hy]
        ring
      · refine ⟨2 * qy - qx, ?_⟩
        rw [hreflect, hx, hy]
        ring

end Finset

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Steinhaus.GridCoordinates
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Finite transversals of rational lattices

A feasible set fits inside a net after clearing denominators. For a missing
rational lattice of unit direction, first refine this net until the scaled
lattice has integral coordinates.
The index calculation gives a representative in the desired class. Only this
representative needs to move, and it can move through a whole square grid.
-/

noncomputable section

namespace MathlibExt.Geometry.Steinhaus

local notation "cj" => starRingEnd ℂ

variable {m : ℕ} {A : Finset (ℤ × ℤ)} {S : Set ℂ}

private theorem refine_multiple (hA : Net m A) (hm : 0 < m) (k : ℕ) (hk : 0 < k) :
    ∃ B, Net (m * k) B ∧ ∀ x ∈ A, (k : ℤ) • x ∈ B := by
  induction k using Nat.recOnMul generalizing m A with
  | zero => omega
  | one => exact ⟨A, by simpa, by simp⟩
  | prime p hp => exact hA.refine_prime hm hp
  | mul a b ha hb =>
    have ha' : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h] at hk
    have hb' : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at hk
    obtain ⟨B, hB, h⟩ := ha hA hm ha'
    obtain ⟨C, hC, g⟩ := hb hB (Nat.mul_pos hm ha') hb'
    refine ⟨C, by rwa [← mul_assoc], fun x hx => ?_⟩
    rw [Nat.cast_mul, mul_comm, mul_smul]
    exact g _ (h x hx)

private theorem shift_net (hA : Net m A) (t : ℤ × ℤ) (d : ℤ × ℤ → ℤ × ℤ) :
    Net m (A.image fun x => x + t + (m : ℤ) ^ 2 • d x) := by
  let g (x : ℤ × ℤ) := x + t + (m : ℤ) ^ 2 • d x
  have hi : ∀ x ∈ A, ∀ y ∈ A, (m : ℤ) ^ 2 ∣ sqLen (g x - g y) → x = y := by
    intro x hx y hy hd
    dsimp only [g] at hd
    rw [add_sub_add_comm, add_sub_add_right_eq_sub, ← smul_sub] at hd
    exact hA.2 _ hx _ hy ((sqLen_mod _ _ _).dvd_iff.mp hd)
  refine ⟨(Finset.card_image_iff.mpr ?_).trans hA.1, ?_⟩
  · exact fun x hx y hy h => hi x hx y hy (by change g x = g y at h; simp [h, sqLen])
  · intro x hx y hy hd
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg g (hi _ hu _ hv hd)

private theorem hit_coset (hA : Net m A) (hm : 0 < m) (b w : ℤ × ℤ)
    (hw : sqLen w = (m : ℤ) ^ 2) :
    ∃ x ∈ A, ∃ z, grid x = grid b + grid w * grid z := by
  let M := LinearMap.range (gridMul w)
  have hn : grid w ≠ 0 := by
    apply Complex.normSq_pos.mp
    rw [normSq_grid, hw]
    positivity
  have hc : Nat.card ((ℤ × ℤ) ⧸ M) = m ^ 2 := by
    rw [grid_index hn, hw]
    simp
  have : Finite ((ℤ × ℤ) ⧸ M) := (Nat.card_pos_iff.mp (by rw [hc]; positivity)).2
  let f : A → (ℤ × ℤ) ⧸ M := fun a => Submodule.Quotient.mk a.val
  have hi : Function.Injective f := by
    intro a a' h
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq M).mp h
    apply Subtype.ext
    apply hA.2 _ a.property _ a'.property
    refine ⟨sqLen z, ?_⟩
    have he := congrArg (fun x => Complex.normSq (grid x)) hz
    simp only [grid_mul, map_mul, normSq_grid, hw] at he
    exact_mod_cast he.symm
  have hb := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi, by rw [Nat.card_eq_finsetCard, hA.1, hc]⟩
  obtain ⟨a, ha⟩ := hb.surjective (Submodule.Quotient.mk b)
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq M).mp ha
  refine ⟨a, a.property, z, ?_⟩
  rw [← grid_mul, hz, map_sub, add_sub_cancel]

/-- A set of complex points is feasible if, at one common positive integer
denominator, its numerators belong to a net at that denominator. -/
@[expose] public def Feasible (S : Set ℂ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ A, Net m A ∧ ∀ x ∈ S, ∃ z ∈ A, (m : ℂ) * x = grid z

/-- Any subsingleton set of rational grid points is feasible. -/
public theorem feasible_subsingleton (hS : S.Subsingleton) (h : S ⊆ rationalGrid) :
    Feasible S := by
  have hA : Net 1 {0} := by simp [Net]
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨1, by decide, _, hA, by simp⟩
  obtain ⟨m, hm, z, hz⟩ := h hx
  obtain ⟨B, hB, h0⟩ := refine_multiple hA (by decide) m hm
  rw [one_mul] at hB
  refine ⟨m, hm, _, shift_net hB z (fun _ => 0), fun y hy => ⟨z, ?_, hS hx hy ▸ hz⟩⟩
  simpa using Finset.mem_image_of_mem (fun x => x + z + (m : ℤ) ^ 2 • (0 : ℤ × ℤ))
    (h0 0 (by simp))

/-- In a feasible set, two points with integer squared distance coincide. -/
public theorem Feasible.eq_of_integer (hS : Feasible S) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S)
    (n : ℤ) (h : (x - y) * cj (x - y) = n) : x = y := by
  obtain ⟨m, hm, A, hA, hf⟩ := hS
  obtain ⟨a, ha, ha'⟩ := hf x hx
  obtain ⟨b, hb, hb'⟩ := hf y hy
  have hd : (m : ℤ) ^ 2 ∣ sqLen (a - b) := by
    refine ⟨n, ?_⟩
    have he := Complex.mul_conj (grid (a - b))
    rw [normSq_grid, Complex.ofReal_intCast, map_sub, ← ha', ← hb', ← mul_sub, map_mul,
      map_natCast] at he
    have hc : (sqLen (a - b) : ℂ) = m ^ 2 * (n : ℂ) := by rw [← he, ← h]; ring
    exact_mod_cast hc
  apply mul_left_cancel₀ (show (m : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne')
  rw [ha', hb', hA.2 _ ha _ hb hd]

private theorem clear_denominators (hS : Feasible S) {b w : ℂ}
    (hb : b ∈ rationalGrid) (hw : w ∈ rationalGrid) :
    ∃ m : ℕ, 0 < m ∧ ∃ A, Net m A ∧
      (∀ x ∈ S, ∃ z ∈ A, (m : ℂ) * x = grid z) ∧
      (∃ a, (m : ℂ) * b = grid a) ∧ ∃ c, (m : ℂ) * w = grid c := by
  obtain ⟨m, hm, A, hA, h⟩ := hS
  obtain ⟨r, hr, a, ha⟩ := hb
  obtain ⟨s, hs, c, hc⟩ := hw
  obtain ⟨B, hB, h'⟩ := refine_multiple hA hm (r * s) (by positivity)
  refine ⟨_, by exact Nat.mul_pos hm (Nat.mul_pos hr hs), B, hB, ?_,
    ⟨(m * s) • a, ?_⟩, ⟨(m * r) • c, ?_⟩⟩
  · intro x hx
    obtain ⟨z, hz, he⟩ := h _ hx
    refine ⟨_, h' _ hz, ?_⟩
    rw [map_zsmul, zsmul_eq_mul, ← he, Int.cast_natCast, Nat.cast_mul m]
    ring
  · rw [map_nsmul, nsmul_eq_mul, ← ha]
    push_cast
    ring
  · rw [map_nsmul, nsmul_eq_mul, ← hc]
    push_cast
    ring

/-- If a feasible set misses a rational lattice with unit direction, there
are a point with rational coordinates and a positive integer step such that
every grid translate of that point with that step belongs to the lattice
and can be adjoined feasibly. -/
public theorem Feasible.extend (hS : Feasible S) {b w : ℂ}
    (hb : b ∈ rationalGrid) (hw : w ∈ rationalGrid) (hu : w * cj w = 1)
    (hmiss : ∀ x ∈ S, x ∉ lattice b w) :
    ∃ x ∈ rationalGrid, ∃ m : ℕ, 0 < m ∧ ∀ z : ℤ × ℤ,
      x + m * grid z ∈ lattice b w ∧ Feasible (insert (x + m * grid z) S) := by
  obtain ⟨m, hm, A, hA, h, ⟨a, ha⟩, c, hc⟩ := clear_denominators hS hb hw
  have h0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hlen : sqLen c = (m : ℤ) ^ 2 := by
    have he := Complex.mul_conj (grid c)
    rw [normSq_grid, Complex.ofReal_intCast, ← hc, map_mul, map_natCast,
      mul_mul_mul_comm, hu, mul_one] at he
    rw [← sq] at he
    exact_mod_cast he.symm
  obtain ⟨q, hq, d, hd⟩ := hit_coset hA hm a c hlen
  let x := b + w * grid d
  have hx : (m : ℂ) * x = grid q := by rw [hd, ← ha, ← hc]; dsimp [x]; ring
  refine ⟨x, ⟨m, hm, q, hx⟩, m, hm, fun z => ⟨?_, ?_⟩⟩
  · refine ⟨d + gridMul (c.1, -c.2) z, ?_⟩
    dsimp only
    rw [map_add, grid_mul, ← conj_grid, ← hc, map_mul, map_natCast]
    dsimp only [x]
    linear_combination ((m : ℂ) * grid z) * hu
  · let f (t : ℤ × ℤ) := if t = q then z else 0
    let g (t : ℤ × ℤ) := t + 0 + (m : ℤ) ^ 2 • f t
    refine ⟨m, hm, _, shift_net hA 0 f, ?_⟩
    intro y hy
    rcases hy with rfl | hy
    · refine ⟨g q, Finset.mem_image_of_mem g hq, ?_⟩
      simp only [g, f, ↓reduceIte, add_zero, map_add, map_zsmul, mul_add, hx]
      rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast]
      ring
    obtain ⟨t, ht, he⟩ := h _ hy
    have htq : t ≠ q := by
      rintro rfl
      exact hmiss y hy ⟨d, mul_left_cancel₀ h0 (hx.trans he.symm)⟩
    exact ⟨g t, Finset.mem_image_of_mem g ht, by simpa [g, f, htq] using he⟩

end MathlibExt.Geometry.Steinhaus

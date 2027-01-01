/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # Hilbert basis of a planar lattice cone -/

namespace PlanarCone

private def latticePoints (a b : ℤ × ℤ) : AddSubmonoid (ℤ × ℤ) where
  carrier := {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
    ((x.1 : ℝ), (x.2 : ℝ)) = (s * a.1 + t * b.1, s * a.2 + t * b.2)}
  zero_mem' := ⟨0, 0, le_rfl, le_rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨s, t, hs, ht, h⟩ ⟨u, v, hu, hv, k⟩
    refine ⟨s + u, t + v, add_nonneg hs hu, add_nonneg ht hv, ?_⟩
    rw [Prod.ext_iff] at h k ⊢
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add] at *
    rw [h.1, h.2, k.1, k.2]
    constructor <;> ring

private theorem exists_positive_weights {a b : ℤ × ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ r : ℝ, r < 0 → ((b.1 : ℝ), (b.2 : ℝ)) ≠ (r * a.1, r * a.2)) :
    ∃ u v : ℤ, 0 < u * a.1 + v * a.2 ∧ 0 < u * b.1 + v * b.2 := by
  let d := a.1 * b.2 - a.2 * b.1
  by_cases hd : d = 0
  · have hd' : (a.1 : ℝ) * b.2 - (a.2 : ℝ) * b.1 = 0 := by
      exact_mod_cast hd
    let A : ℝ := (a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2
    let B : ℝ := (a.1 : ℝ) * b.1 + (a.2 : ℝ) * b.2
    have hA : 0 < A := by
      have h : (a.1 : ℝ) ≠ 0 ∨ (a.2 : ℝ) ≠ 0 := by
        by_contra! h
        exact ha (Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2))
      obtain h | h := h <;> dsimp [A] <;> positivity
    have hmul : ((b.1 : ℝ), (b.2 : ℝ)) = (B / A * a.1, B / A * a.2) := by
      apply Prod.ext
      · change (b.1 : ℝ) = B / A * a.1
        field_simp [hA.ne']
        dsimp [A, B]
        linear_combination -(a.2 : ℝ) * hd'
      · change (b.2 : ℝ) = B / A * a.2
        field_simp [hA.ne']
        dsimp [A, B]
        linear_combination (a.1 : ℝ) * hd'
    have hB : 0 < B := by
      by_contra! h
      rcases lt_or_eq_of_le h with hneg | hz
      · exact hab _ (div_neg_of_neg_of_pos hneg hA) hmul
      · rw [hz, zero_div] at hmul
        exact hb (Prod.ext (by simpa using congrArg Prod.fst hmul)
          (by simpa using congrArg Prod.snd hmul))
    have ha' : 0 < (a.1 : ℝ) * a.1 + (a.2 : ℝ) * a.2 := by
      simpa only [A, pow_two] using hA
    dsimp [B] at hB
    exact ⟨a.1, a.2, by exact_mod_cast ha', by exact_mod_cast hB⟩
  · refine ⟨d * (b.2 - a.2), d * (a.1 - b.1), ?_, ?_⟩
    · calc
        _ = d ^ 2 := by dsimp [d]; ring
        _ > 0 := by positivity
    · calc
        _ = d ^ 2 := by dsimp [d]; ring
        _ > 0 := by positivity

private def atoms (M : AddSubmonoid (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {x ∈ M | x ≠ 0 ∧ ∀ y ∈ M, ∀ z ∈ M, y + z = x → y = 0 ∨ z = 0}

private theorem atoms_isLeast (M : AddSubmonoid (ℤ × ℤ)) (w : ℤ × ℤ →+ ℤ)
    (hw : ∀ x ∈ M, x ≠ 0 → 0 < w x) :
    IsLeast {S : Set (ℤ × ℤ) | AddSubmonoid.closure S = M} (atoms M) := by
  refine ⟨le_antisymm (AddSubmonoid.closure_le.mpr (fun _ hx ↦ hx.1)) ?_, ?_⟩
  · intro x hx
    suffices ∀ n : ℕ, ∀ x ∈ M, (w x).toNat = n → x ∈ AddSubmonoid.closure (atoms M) from
      this _ x hx rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx hn
      by_cases h0 : x = 0
      · simp [h0]
      by_cases h : x ∈ atoms M
      · exact AddSubmonoid.subset_closure h
      simp only [atoms, Set.mem_ofPred_eq, hx, true_and] at h
      push Not at h
      obtain ⟨y, hy, z, hz, rfl, hy0, hz0⟩ := h h0
      have hyw := hw y hy hy0
      have hzw := hw z hz hz0
      rw [map_add] at hn
      exact add_mem (ih _ (by omega) y hy rfl) (ih _ (by omega) z hz rfl)
  · intro S hS x hx
    change AddSubmonoid.closure S = M at hS
    have hx' : x ∈ AddSubmonoid.closure S := hS.symm ▸ hx.1
    refine AddSubmonoid.closure_induction (motive := fun y _ ↦ y ∈ atoms M → y ∈ S)
      (fun _ hy _ ↦ hy) (fun h ↦ (h.2.1 rfl).elim) ?_ hx' hx
    intro y z hy hz ihy ihz h
    rw [hS] at hy hz
    obtain hy0 | hz0 := h.2.2 y hy z hz rfl
    · simpa only [hy0, zero_add] using ihz (by simpa only [hy0, zero_add] using h)
    · simpa only [hz0, add_zero] using ihy (by simpa only [hz0, add_zero] using h)

/-- **Hilbert basis of a pointed planar lattice cone.** Take nonzero vectors $a,b\in\mathbb Z^2$
with $b$ not a negative real multiple of $a$. The Hilbert basis is the least, by inclusion,
set of lattice vectors whose additive closure is the set of lattice points of the cone
$\{sa+tb:s,t\in\mathbb R,\ s,t\ge 0\}$. Additive closure allows repeated summands and includes
$0$ as the empty sum.

Source: [S. Sullivant, *Strongly robust toric ideals in codimension 2* (arXiv:1610.07476v2,
§2, p. 4, paragraph before Theorem 2.3)][sullivant2019stronglyrobust] (not read; unverified). -/
public def hilbertBasis (a b : ℤ × ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ r : ℝ, r < 0 → ((b.1 : ℝ), (b.2 : ℝ)) ≠ (r * a.1, r * a.2)) :
    let M : Set (ℤ × ℤ) := {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
      ((x.1 : ℝ), (x.2 : ℝ)) = (s * a.1 + t * b.1, s * a.2 + t * b.2)}
    {S : Set (ℤ × ℤ) // IsLeast {T | (AddSubmonoid.closure T : Set (ℤ × ℤ)) = M} S} := by
  refine ⟨atoms (latticePoints a b), ?_⟩
  obtain ⟨u, v, hu, hv⟩ := exists_positive_weights ha hb hab
  let w : ℤ × ℤ →+ ℤ :=
    { toFun := fun x ↦ u * x.1 + v * x.2
      map_zero' := by simp
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring }
  have hw (x : ℤ × ℤ) (hx : x ∈ latticePoints a b) (hx0 : x ≠ 0) : 0 < w x := by
    obtain ⟨s, t, hs, ht, heq⟩ := hx
    rw [Prod.ext_iff] at heq
    dsimp only at heq
    have hst : 0 < s ∨ 0 < t := by
      by_contra! h
      rw [le_antisymm h.1 hs, le_antisymm h.2 ht] at heq
      exact hx0 (Prod.ext (by simpa using heq.1) (by simpa using heq.2))
    have hw_eq : ((w x : ℤ) : ℝ) = s * ((u : ℝ) * a.1 + (v : ℝ) * a.2) +
        t * ((u : ℝ) * b.1 + (v : ℝ) * b.2) := by
      simp only [w, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_add, Int.cast_mul]
      rw [heq.1, heq.2]
      ring
    have hu' : 0 < (u : ℝ) * a.1 + (v : ℝ) * a.2 := by exact_mod_cast hu
    have hv' : 0 < (u : ℝ) * b.1 + (v : ℝ) * b.2 := by exact_mod_cast hv
    have h : 0 < ((w x : ℤ) : ℝ) := by
      rw [hw_eq]
      obtain h | h := hst <;> positivity
    exact_mod_cast h
  change IsLeast {T : Set (ℤ × ℤ) | (AddSubmonoid.closure T : Set (ℤ × ℤ)) =
    ↑(latticePoints a b)} _
  simpa only [SetLike.coe_set_eq] using atoms_isLeast (latticePoints a b) w hw

end PlanarCone

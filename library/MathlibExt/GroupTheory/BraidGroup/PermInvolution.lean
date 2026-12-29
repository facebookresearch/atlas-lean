/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.PermHom
public import MathlibExt.GroupTheory.BraidGroup.PermSeven
public import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.Group

/-!
# The action of the differences of far generators on at most seven points

## Main statements

* `GHom.sq_eq_one_of_card_le_seven`: on at least five strands, a homomorphism from the braids of
  exponent sum zero to the permutations of at most seven points sends `s_0 s_2⁻¹` to an element of
  order at most two.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

/-! ### Conjugates of the difference of two far generators -/

section Words

variable {G : Type*} [Group G] {p q r : G}

/- Two relations between the generators of the free normal subgroup of the braid group on
four strands. -/
theorem words_rel (h1 : p * q * p = q * p * q) (h2 : q * r * q = r * q * r) (h3 : Commute p r) :
    p * (q * (p * r⁻¹) * q⁻¹) * p⁻¹ = q * (p * r⁻¹) * q⁻¹ * (p * r⁻¹)⁻¹ ∧
    q⁻¹ * (p * r⁻¹) * q = (p * r⁻¹) * (q * (p * r⁻¹) * q⁻¹)⁻¹ * (p * r⁻¹) := by
  have e1 : q * r⁻¹ * q⁻¹ = r⁻¹ * q⁻¹ * r := by
    rw [mul_inv_eq_iff_eq_mul]
    calc q * r⁻¹ = r⁻¹ * q⁻¹ * (q * r * q) * r⁻¹ := by group
      _ = _ := by rw [h2]; group
  have e2 : r⁻¹ * q * r = q * r * q⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    calc r⁻¹ * q * r * q = r⁻¹ * (q * r * q) := by group
      _ = _ := by rw [h2]; group
  have e3 : p⁻¹ * q⁻¹ * p = q * p⁻¹ * q⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    calc p⁻¹ * q⁻¹ * p * q = p⁻¹ * q⁻¹ * (p * q * p) * p⁻¹ := by group
      _ = _ := by rw [h1]; group
  have e4 : p * q * p⁻¹ = q⁻¹ * p * q := by
    rw [mul_inv_eq_iff_eq_mul]
    calc p * q = q⁻¹ * (q * p * q) := by group
      _ = _ := by rw [← h1]; group
  have e5 : r * q⁻¹ * r⁻¹ = q⁻¹ * r⁻¹ * q := by
    rw [mul_inv_eq_iff_eq_mul]
    calc r * q⁻¹ = q⁻¹ * r⁻¹ * (r * q * r) * q⁻¹ := by group
      _ = _ := by rw [← h2]; group
  constructor
  · calc p * (q * (p * r⁻¹) * q⁻¹) * p⁻¹ = (p * q * p) * r⁻¹ * q⁻¹ * p⁻¹ := by group
      _ = q * p * (q * r⁻¹ * q⁻¹) * p⁻¹ := by rw [h1]; group
      _ = _ := by rw [e1]; group
  · symm
    calc p * r⁻¹ * (q * (p * r⁻¹) * q⁻¹)⁻¹ * (p * r⁻¹)
        = p * (r⁻¹ * q * r) * (p⁻¹ * q⁻¹ * p) * r⁻¹ := by group
      _ = (p * q * r) * (p⁻¹ * q⁻¹ * r⁻¹) := by rw [e2, e3]; group
      _ = (p * q) * (r * p⁻¹) * q⁻¹ * r⁻¹ := by group
      _ = (p * q * p⁻¹) * (r * q⁻¹ * r⁻¹) := by rw [h3.symm.inv_right.eq]; group
      _ = _ := by rw [e4, e5]; group

end Words

namespace GHom

variable {m : ℕ} {A : Type*} [Group A] {h : Br m → A} (hh : GHom m h)

include hh

/- On at least five strands, the image of a conjugate of `s_0 s_2⁻¹` is conjugate to the image of
`s_0 s_2⁻¹`. -/
theorem isConj_of_eq (hm : 4 ≤ m) {w g : Br m}
    (hw : g * (s m 0 * (s m 2)⁻¹) * g⁻¹ = w) : IsConj (h (s m 0 * (s m 2)⁻¹)) (h w) := by
  have c02 : Commute (s m 0) (s m 2) := s_comm (by omega)
  obtain ⟨g', _, _, h1⟩ := hh.exists_conj
    (s_mul_inv_mem (show 0 < m by omega) (show 2 < m by omega))
    (expo_s (show 0 < m by omega)) ((Commute.refl _).mul_right c02.inv_right) g
  rw [hw] at h1
  exact isConj_iff.2 ⟨h g', h1.symm⟩

end GHom

/- **Differences of far generators on at most seven points.** On at least five strands, a
homomorphism from the braids of exponent sum zero to the permutations of at most seven points sends
`s_0 s_2⁻¹` to an element of order at most two. -/
theorem GHom.sq_eq_one_of_card_le_seven {m : ℕ} (hm : 4 ≤ m) {Ω : Type*} [Finite Ω]
    (hΩ : Nat.card Ω ≤ 7) {h : Br m → Equiv.Perm Ω} (hh : GHom m h) :
    h (s m 0 * (s m 2)⁻¹) * h (s m 0 * (s m 2)⁻¹) = 1 := by
  obtain ⟨ι⟩ : Nonempty (Ω ↪ Fin 7) := by
    have := Fintype.ofFinite Ω
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hΩ
  let V := Equiv.Perm.viaEmbeddingHom ι
  have hk : GHom m (fun g => V (h g)) := ⟨fun hg hg' => by rw [hh.mul hg hg', map_mul]⟩
  suffices hs : V (h (s m 0 * (s m 2)⁻¹)) * V (h (s m 0 * (s m 2)⁻¹)) = 1 by
    rw [← map_mul] at hs
    exact Equiv.Perm.viaEmbeddingHom_injective ι (by rw [hs, map_one])
  have c02 : Commute (s m 0) (s m 2) := s_comm (by omega)
  have r1 := s_braid (m := m) (k := 0) (by omega)
  have r2 := s_braid (m := m) (k := 1) (by omega)
  obtain ⟨w1, w3⟩ := words_rel r1 r2 c02
  rw [Nat.zero_add] at w1 w3
  have ga : s m 0 * (s m 2)⁻¹ ∈ Ga m := s_mul_inv_mem (by omega) (by omega)
  have gb : s m 1 * (s m 0 * (s m 2)⁻¹) * (s m 1)⁻¹ ∈ Ga m := (conj_mem_Ga _).2 ga
  have w0 : s m 0 * (s m 0 * (s m 2)⁻¹) * (s m 0)⁻¹ = s m 0 * (s m 2)⁻¹ := by
    rw [((Commute.refl _).mul_right c02.inv_right).eq, mul_inv_cancel_right]
  -- the difference is conjugate to its inverse
  have wi : (s m 1 * (s m 0 * s m 2) * s m 1) * (s m 0 * (s m 2)⁻¹) *
      (s m 1 * (s m 0 * s m 2) * s m 1)⁻¹ = (s m 0 * (s m 2)⁻¹)⁻¹ := by
    have i1 : s m 1 * (s m 0 * s m 2) * s m 1 * s m 0 =
        s m 2 * (s m 1 * (s m 0 * s m 2) * s m 1) := by
      calc _ = s m 1 * (s m 2 * s m 0) * s m 1 * s m 0 := by rw [c02.eq]
        _ = s m 1 * s m 2 * (s m 0 * s m 1 * s m 0) := by simp only [mul_assoc]
        _ = (s m 1 * s m 2 * s m 1) * s m 0 * s m 1 := by rw [r1]; simp only [mul_assoc]
        _ = s m 2 * s m 1 * (s m 2 * s m 0) * s m 1 := by rw [r2]; simp only [mul_assoc]
        _ = _ := by rw [← c02.eq]; simp only [mul_assoc]
    have i2 : s m 1 * (s m 0 * s m 2) * s m 1 * s m 2 =
        s m 0 * (s m 1 * (s m 0 * s m 2) * s m 1) := by
      calc _ = s m 1 * s m 0 * (s m 2 * s m 1 * s m 2) := by simp only [mul_assoc]
        _ = (s m 1 * s m 0 * s m 1) * s m 2 * s m 1 := by rw [← r2]; simp only [mul_assoc]
        _ = _ := by rw [← r1]; simp only [mul_assoc]
    generalize s m 1 * (s m 0 * s m 2) * s m 1 = ρ at i1 i2
    calc ρ * (s m 0 * (s m 2)⁻¹) * ρ⁻¹ = (ρ * s m 0) * (ρ * s m 2)⁻¹ := by group
      _ = _ := by rw [i1, i2]; group
  set a := s m 0 * (s m 2)⁻¹ with ha
  set b := s m 1 * a * (s m 1)⁻¹ with hb
  -- the action of the first two generators on `a` and `b`
  have w0' : (s m 0)⁻¹ * a * s m 0 = a := by
    conv_lhs => rw [← w0]
    group
  have w1' : (s m 0)⁻¹ * b * s m 0 = b * a := by
    have e : b = s m 0 * (b * a) * (s m 0)⁻¹ := by
      calc b = b * a⁻¹ * a := by group
        _ = (s m 0 * b * (s m 0)⁻¹) * (s m 0 * a * (s m 0)⁻¹) := by rw [w1, w0]
        _ = _ := by group
    conv_lhs => rw [e]
    group
  have w2 : s m 1 * b * (s m 1)⁻¹ = b * a⁻¹ * b := by
    have e : a = b * (s m 1 * b * (s m 1)⁻¹)⁻¹ * b := by
      calc a = s m 1 * ((s m 1)⁻¹ * a * s m 1) * (s m 1)⁻¹ := by group
        _ = s m 1 * (a * b⁻¹ * a) * (s m 1)⁻¹ := by rw [w3]
        _ = _ := by rw [hb]; group
    calc _ = b * (b * (s m 1 * b * (s m 1)⁻¹)⁻¹ * b)⁻¹ * b := by group
      _ = _ := by rw [← e]
  have hV : ∀ {u v : Br m}, u ∈ Ga m → v ∈ Ga m → V (h u) * V (h v) = V (h (u * v)) :=
    fun hu hv => (hk.mul hu hv).symm
  have hVi : ∀ {u : Br m}, u ∈ Ga m → (V (h u))⁻¹ = V (h u⁻¹) := fun hu => (hk.inv hu).symm
  have gba : b * a ∈ Ga m := mul_mem gb ga
  have hkc : ∀ {w g : Br m}, g * a * g⁻¹ = w → IsConj (V (h a)) (V (h w)) :=
    fun hw => hk.isConj_of_eq hm hw
  refine PermSeven.mul_self_eq_one (x := V (h b)) (y := V (h a)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hkc (g := s m 1) rfl
  · rw [hV gb ga]
    refine hkc (g := (s m 0)⁻¹ * s m 1) ?_
    rw [← w1', hb]; group
  · rw [hVi gb, hV (inv_mem gb) ga]
    refine hkc (g := b⁻¹ * s m 0 * s m 1 * (s m 1 * (s m 0 * s m 2) * s m 1)) ?_
    calc _ = b⁻¹ * (s m 0 * (s m 1 * ((s m 1 * (s m 0 * s m 2) * s m 1) * a *
          (s m 1 * (s m 0 * s m 2) * s m 1)⁻¹) * (s m 1)⁻¹) * (s m 0)⁻¹) * b := by group
      _ = b⁻¹ * (s m 0 * b * (s m 0)⁻¹)⁻¹ * b := by rw [wi, hb]; group
      _ = _ := by rw [w1]; group
  · rw [hV gb ga, hV gba gba, hV gb (mul_mem gba gba)]
    refine hkc (g := (s m 0)⁻¹ * s m 1 * (s m 0)⁻¹ * s m 1) ?_
    calc _ = (s m 0)⁻¹ * (s m 1 * ((s m 0)⁻¹ * b * s m 0) * (s m 1)⁻¹) * s m 0 := by rw [hb]; group
      _ = (s m 0)⁻¹ * ((s m 1 * b * (s m 1)⁻¹) * (s m 1 * a * (s m 1)⁻¹)) * s m 0 := by
          rw [w1']; group
      _ = (s m 0)⁻¹ * ((b * a⁻¹ * b) * b) * s m 0 := by rw [w2, ← hb]
      _ = ((s m 0)⁻¹ * b * s m 0) * ((s m 0)⁻¹ * a * s m 0)⁻¹ * ((s m 0)⁻¹ * b * s m 0) *
          ((s m 0)⁻¹ * b * s m 0) := by group
      _ = _ := by rw [w1', w0']; group
  · rw [hV gb ga, hV gb gba]
    refine hkc (g := (s m 0)⁻¹ * s m 1 * s m 1) ?_
    calc _ = (s m 0)⁻¹ * (s m 1 * b * (s m 1)⁻¹) * s m 0 := by rw [hb]; group
      _ = ((s m 0)⁻¹ * b * s m 0) * ((s m 0)⁻¹ * a * s m 0)⁻¹ * ((s m 0)⁻¹ * b * s m 0) := by
          rw [w2]; group
      _ = _ := by rw [w1', w0']; group
  · rw [hV gb ga, hV gba ga]
    refine hkc (g := (s m 0)⁻¹ * (s m 0)⁻¹ * s m 1) ?_
    calc _ = (s m 0)⁻¹ * ((s m 0)⁻¹ * b * s m 0) * s m 0 := by
          rw [hb]; simp only [mul_assoc, mul_inv_rev, inv_inv]
      _ = (s m 0)⁻¹ * (b * a) * s m 0 := by rw [w1']
      _ = ((s m 0)⁻¹ * b * s m 0) * ((s m 0)⁻¹ * a * s m 0) := by group
      _ = _ := by rw [w1', w0']
  · rw [hVi gb, hV (inv_mem gb) ga, hV ga (mul_mem (inv_mem gb) ga)]
    refine hkc (g := (s m 1)⁻¹) ?_
    rw [inv_inv, w3, mul_assoc]

end MathlibExt.GroupTheory.BraidGroup

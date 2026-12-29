/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.Inner
public import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Endomorphisms on at least five strands that keep the permutations

## Main definitions

* `mirror m`: the automorphism of the braid group that inverts the generators.

## Main statements

* `GEnd.exists_aut`: on at least five strands, an endomorphism of the braids of exponent sum zero
  that keeps the permutations is the restriction of an automorphism of the braid group.
* `commutator_eq_Ga`: on at least five strands, the commutator subgroup of the braid group is the
  group of braids of exponent sum zero.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open scoped commutatorElement

/-! ### The mirror automorphism -/

/- The mirror image of a braid. -/
def mirror (m : ℕ) : Br m →* Br m :=
  lift m (fun k => (s m k)⁻¹)
    (fun k h => by
      have := congrArg (·⁻¹) (s_braid h)
      simpa [mul_assoc] using this)
    (fun i j h _ => by
      have := congrArg (·⁻¹) (s_comm (m := m) h)
      simpa using this.symm)

theorem mirror_s {m k : ℕ} (h : k < m) : mirror m (s m k) = (s m k)⁻¹ := lift_s h

theorem mirror_mirror {m : ℕ} (g : Br m) : mirror m (mirror m g) = g := by
  have : (mirror m).comp (mirror m) = MonoidHom.id _ := hom_ext fun k hk => by
    rw [MonoidHom.comp_apply, mirror_s hk, map_inv, mirror_s hk, inv_inv]; rfl
  exact DFunLike.congr_fun this g

theorem nu_mirror {m : ℕ} (g : Br m) : nu m (mirror m g) = nu m g := by
  have : (nu m).comp (mirror m) = nu m := hom_ext fun k hk => by
    rw [MonoidHom.comp_apply, mirror_s hk, map_inv, nu_s hk, Equiv.swap_inv]
  exact DFunLike.congr_fun this g

theorem expo_mirror {m : ℕ} (g : Br m) : expo m (mirror m g) = (expo m g)⁻¹ := by
  have : (expo m).comp (mirror m) = (expo m)⁻¹ := hom_ext fun k hk => by
    rw [MonoidHom.comp_apply, mirror_s hk, map_inv]; rfl
  exact DFunLike.congr_fun this g

theorem mirror_mem_Ga {m : ℕ} {g : Br m} : mirror m g ∈ Ga m ↔ g ∈ Ga m := by
  rw [mem_Ga, mem_Ga, expo_mirror, inv_eq_one]

theorem mirror_mem_Pu {m : ℕ} {g : Br m} : mirror m g ∈ Pu m ↔ g ∈ Pu m := by
  rw [mem_Pu, mem_Pu, nu_mirror]

theorem mirror_zz {m : ℕ} (hm : 0 < m) : mirror m (zz m) = (zz m)⁻¹ := by
  obtain ⟨a, ha⟩ := center_Pu (mirror_mem_Pu.2 (zz_mem m)) fun q _ => by
    have h := (zz_comm (mirror m q)).map (mirror m)
    rwa [mirror_mirror] at h
  have h1 := congrArg (expo m) ha
  rw [expo_mirror, map_zpow, expo_zz, ← ofAdd_neg, ← ofAdd_zsmul] at h1
  have h2 : -((KK m : ℕ) : ℤ) = a • ((KK m : ℕ) : ℤ) := Multiplicative.ofAdd.injective h1
  have h3 := KK_pos hm
  have h4 : a = -1 := by
    simp only [smul_eq_mul] at h2
    have h5 : ((KK m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast h3.ne'
    exact mul_right_cancel₀ h5 (by linarith)
  rw [ha, h4, zpow_neg_one]

theorem mirror_sharp {m : ℕ} (hm : 0 < m) :
    mirror m (sharp m (s m 0 * s m 0)) = (sharp m (s m 0 * s m 0))⁻¹ := by
  have hc := ((zz_comm ((s m 0 * s m 0) ^ KK m)⁻¹).zpow_left 2).eq
  rw [sharp, map_mul, map_pow, map_zpow, mirror_zz hm, map_mul, mirror_s hm, ← mul_inv_rev,
    inv_pow, mul_inv_rev, ← zpow_neg, neg_neg, hc]
  congr 1
  rw [inv_zpow, ← zpow_neg, neg_neg]

/- The mirror image as an automorphism. -/
def mirrorAut (m : ℕ) : Br m ≃* Br m :=
  MonoidHom.toMulEquiv (mirror m) (mirror m) (MonoidHom.ext mirror_mirror)
    (MonoidHom.ext mirror_mirror)

/-! ### The classification -/

theorem conj_mem_Ga {m : ℕ} (g : Br m) {x : Br m} : g * x * g⁻¹ ∈ Ga m ↔ x ∈ Ga m := by
  rw [mem_Ga, mem_Ga, expo_conj]

namespace GEnd

variable {m : ℕ} {φ : Br m → Br m} (hφ : GEnd m φ)

include hφ

theorem conjBy {k : Br m} (hk : k ∈ Pu m) : GEnd m (fun x => k⁻¹ * φ x * k) where
  mul hg hh := by rw [hφ.mul hg hh]; group
  nu hg := by
    rw [map_mul, map_mul, map_inv, BraidGroup.mem_Pu.1 hk, hφ.nu hg]; simp
  mem {g} hg := by
    have := (conj_mem_Ga k⁻¹ (x := φ g)).2 (hφ.mem hg)
    rwa [inv_inv] at this

theorem compMirror : GEnd m (fun x => mirror m (φ x)) where
  mul hg hh := by rw [hφ.mul hg hh, map_mul]
  nu hg := by rw [nu_mirror, hφ.nu hg]
  mem hg := mirror_mem_Ga.2 (hφ.mem hg)

/- On at least five strands, an endomorphism that keeps the permutations and fixes the first
normalised twist is the restriction of an inner automorphism of the braid group. -/
theorem eq_conj (hm : 4 ≤ m) (h1 : φ (sharp m (s m 0 * s m 0)) = sharp m (s m 0 * s m 0)) :
    ∃ g : Br m, ∀ x ∈ Ga m, φ x = g * x * g⁻¹ := by
  obtain ⟨Φ, h2, h3, h4⟩ := hφ.exists_extension hm h1
  have hP : ∀ {x}, x ∈ Pu m → Φ x ∈ Pu m := fun hx => by
    rw [BraidGroup.mem_Pu, h3]; exact BraidGroup.mem_Pu.1 hx
  have hE : PEnd m Φ := by
    refine ⟨fun _ _ => map_mul _ _ _, hP, fun g => ⟨Φ g * g⁻¹, ?_, ?_⟩⟩
    · rw [BraidGroup.mem_Pu, map_mul, h3, map_inv, mul_inv_cancel]
    · rw [sq, map_mul, map_mul, map_mul, map_inv, h4]; group
  obtain ⟨g, hg, h5⟩ := hE.inner (by omega) Φ
  have h6 : Φ = (MulAut.conj g).toMonoidHom := by
    refine hom_ext fun k hk => ?_
    obtain ⟨a, ha⟩ := exists_conj_s hk
    have h7 : g⁻¹ * Φ (s m k) * g = a * s m 0 * a⁻¹ := by
      refine half_twist_ext (by omega) ?_ ?_
      · calc g⁻¹ * Φ (s m k) * g * (g⁻¹ * Φ (s m k) * g) = g⁻¹ * (Φ (s m k) * Φ (s m k)) * g := by
              group
          _ = g⁻¹ * Φ (s m k * s m k) * g := by rw [map_mul]
          _ = s m k * s m k := by rw [h5 _ (s_sq_mem m k)]; group
          _ = _ := by rw [ha]
      · rw [ha, map_mul, map_mul, map_inv, BraidGroup.mem_Pu.1 hg, h3]; simp
    rw [ha] at h7
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    calc Φ (s m k) = g * (g⁻¹ * Φ (s m k) * g) * g⁻¹ := by group
      _ = _ := by rw [h7]
  refine ⟨g, fun x hx => ?_⟩
  rw [h2 x hx, h6]; rfl

/- **Classification.** On at least five strands, an endomorphism of the braids of exponent sum zero
that keeps the permutations is the restriction of an automorphism of the braid group. -/
theorem exists_aut (hm : 4 ≤ m) :
    ∃ θ : Br m ≃* Br m, (∀ x ∈ Ga m, φ x = θ x) ∧ ∀ x, θ x ∈ Ga m ↔ x ∈ Ga m := by
  obtain ⟨k, hk, h | h⟩ := image_twist hφ hm
  · obtain ⟨g, hg⟩ := (hφ.conjBy hk).eq_conj hm (by
      rw [h, sharp_conj]; group)
    refine ⟨MulAut.conj (k * g), fun x hx => ?_, fun x => conj_mem_Ga _⟩
    have := hg x hx
    rw [MulAut.conj_apply]
    calc φ x = k * (k⁻¹ * φ x * k) * k⁻¹ := by group
      _ = _ := by rw [this]; group
  · obtain ⟨g, hg⟩ := (hφ.conjBy hk).compMirror.eq_conj hm (by
      have h1 : k⁻¹ * φ (sharp m (s m 0 * s m 0)) * k = (sharp m (s m 0 * s m 0))⁻¹ := by
        rw [h, sharp_conj]; group
      rw [h1, map_inv, mirror_sharp (by omega), inv_inv])
    refine ⟨((MulAut.conj g : Br m ≃* Br m).trans (mirrorAut m)).trans (MulAut.conj k),
      fun x hx => ?_, fun x => ?_⟩
    · have h1 := congrArg (mirror m) (hg x hx)
      rw [mirror_mirror] at h1
      change φ x = k * mirror m (g * x * g⁻¹) * k⁻¹
      rw [← h1]; group
    · change k * mirror m (g * x * g⁻¹) * k⁻¹ ∈ Ga m ↔ _
      rw [conj_mem_Ga, mirror_mem_Ga, conj_mem_Ga]

end GEnd

/-! ### The commutator subgroup -/

theorem commutator_eq_Ga {m : ℕ} (hm : 4 ≤ m) : commutator (Br m) = Ga m := by
  refine le_antisymm (Group.Abelianization.commutator_le_ker (expo m)) ?_
  rw [Ga_eq_closure hm, Subgroup.closure_le]
  rintro _ ⟨i, j, hi, hj, _, rfl⟩
  obtain ⟨a, ha⟩ := exists_conj_s hi
  obtain ⟨b, hb⟩ := exists_conj_s hj
  have h1 : s m i = (a * b⁻¹) * s m j * (a * b⁻¹)⁻¹ := by rw [← ha, ← hb]; group
  have h2 : s m i * (s m j)⁻¹ = ⁅a * b⁻¹, s m j⁆ := by
    rw [commutatorElement_def]; conv_lhs => rw [h1]
  rw [h2]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end MathlibExt.GroupTheory.BraidGroup

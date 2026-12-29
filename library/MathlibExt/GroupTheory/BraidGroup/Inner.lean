/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.PureEnd
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Endomorphisms of pure braid groups that conjugate every twist are inner

## Main statements

* `PEnd.inner`: on at least two strands, an endomorphism of the pure braid group that sends each
  full twist of two strands to a conjugate of itself by a pure braid is an inner automorphism.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open FreeGroup (of)
open SemidirectProduct (inl inr)
open MatrixGroups
open scoped CongruenceSubgroup

/-! ### More fixed elements in the free group -/

/- The endomorphism `X₀ ↦ X₁, X₁ ↦ X₁ X₂, X₂ ↦ X₀` that fixes the other generators. -/
def rotF : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift fun i => if i = 0 then of 1 else if i = 1 then of 1 * of 2 else
    if i = 2 then of 0 else of i

/- The inverse of `rotF`. -/
def rotInvF : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift fun i => if i = 0 then of 2 else if i = 1 then of 0 else
    if i = 2 then (of 0)⁻¹ * of 1 else of i

theorem rotF_zero : rotF (of 0) = of 1 := by simp [rotF]
theorem rotF_one : rotF (of 1) = of 1 * of 2 := by simp [rotF]
theorem rotF_two : rotF (of 2) = of 0 := by simp [rotF]
theorem rotF_ge (k : ℕ) : rotF (of (k + 3)) = of (k + 3) := by simp [rotF]
theorem rotInvF_zero : rotInvF (of 0) = of 2 := by simp [rotInvF]
theorem rotInvF_one : rotInvF (of 1) = of 0 := by simp [rotInvF]
theorem rotInvF_two : rotInvF (of 2) = (of 0)⁻¹ * of 1 := by simp [rotInvF]
theorem rotInvF_ge (k : ℕ) : rotInvF (of (k + 3)) = of (k + 3) := by simp [rotInvF]

theorem rotF_rotInvF (w : FreeGroup ℕ) : rotF (rotInvF w) = w := by
  have : rotF.comp rotInvF = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
    rcases i with _ | _ | _ | i
    · rw [MonoidHom.comp_apply, rotInvF_zero, rotF_two]; rfl
    · rw [MonoidHom.comp_apply, rotInvF_one, rotF_zero]; rfl
    · rw [MonoidHom.comp_apply, rotInvF_two, map_mul, map_inv, rotF_zero, rotF_one,
        inv_mul_cancel_left]; rfl
    · rw [MonoidHom.comp_apply, rotInvF_ge, rotF_ge]; rfl
  exact DFunLike.congr_fun this w

/- The elements fixed by the second twist are words in `X₁ X₂, X₀, X₃, …`. -/
theorem fixed_twist_one {w : FreeGroup ℕ} (h : artinAut 1 (artinAut 1 w) = w) :
    ∃ v, w = rotF (shF v) := by
  have a0 : artinAut 1 (of 0) = of 0 := artinAut_ne (by omega) (by omega)
  have a1 : artinAut 1 (of 1) = of 2 := artinAut_self 1
  have a2 : artinAut 1 (of 2) = (of 2)⁻¹ * of 1 * of 2 := artinAut_succ 1
  have a3 : ∀ k, artinAut 1 (of (k + 3)) = of (k + 3) := fun k =>
    artinAut_ne (by omega) (by omega)
  let f : FreeGroup ℕ →* FreeGroup ℕ := rotInvF.comp
    ((artinAut 1).toMonoidHom.comp ((artinAut 1).toMonoidHom.comp rotF))
  have hf : ∀ x, f x = rotInvF (artinAut 1 (artinAut 1 (rotF x))) := fun _ => rfl
  refine ⟨piF (rotInvF w), ?_⟩
  have key := fixed_eq_shF (f := f) (g := (of 0)⁻¹) (w := rotInvF w) (by
      rw [ne_eq, inv_eq_one]; exact FreeGroup.of_ne_one 0) ?_ ?_ ?_
  · rw [← key, rotF_rotInvF]
  · rw [hf, rotF_zero, a1, a2, map_mul, map_mul, map_inv, rotInvF_one, rotInvF_two, map_inv, shF_of]
    group
  · intro k
    rcases k with _ | _ | k
    · have a01 : artinAut 1 (of 1 * of 2) = of 1 * of 2 := by rw [map_mul, a1, a2]; group
      rw [hf, rotF_one, a01, a01, map_mul, rotInvF_one, rotInvF_two, mul_inv_cancel_left]
    · rw [hf, rotF_two, a0, a0, rotInvF_zero]
    · rw [hf, rotF_ge, a3, a3, rotInvF_ge]
  · rw [hf, rotF_rotInvF, h]

theorem piJ_addF_shF (v : FreeGroup ℕ) : piJ 1 (addF (shF v)) = v := by
  have : (piJ 1).comp (addF.comp shF) = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
    simp only [MonoidHom.comp_apply, shF_of]
    rcases i with _ | i
    · rw [addF_one, map_mul, piJ_self, piJ_lt (by omega), mul_one]; rfl
    · rw [addF_ge, piJ_gt (by omega)]; rfl
  exact DFunLike.congr_fun this v

/- Exchange the first two generators. -/
def exF : FreeGroup ℕ →* FreeGroup ℕ := FreeGroup.map (Equiv.swap 0 1)

theorem piJ_rotF_shF (v : FreeGroup ℕ) : piJ 1 (rotF (shF v)) = exF v := by
  have : (piJ 1).comp (rotF.comp shF) = exF := FreeGroup.ext_hom _ _ fun i => by
    simp only [MonoidHom.comp_apply, shF_of, exF, FreeGroup.map.of]
    rcases i with _ | _ | i
    · rw [rotF_one, map_mul, piJ_self, piJ_gt (by omega), one_mul, Equiv.swap_apply_left]
    · rw [rotF_two, piJ_lt (by omega), Equiv.swap_apply_right]
    · rw [rotF_ge, piJ_gt (by omega), Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; rfl
  exact DFunLike.congr_fun this v

theorem exF_exF (v : FreeGroup ℕ) : exF (exF v) = v := by
  have : exF.comp exF = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
    simp [exF, FreeGroup.map.of]
  exact DFunLike.congr_fun this v

theorem piJ_mem_FF {m j : ℕ} (hj : j ≤ m + 1) {w : FreeGroup ℕ} (hw : w ∈ FF (m + 1)) :
    piJ j w ∈ FF m := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' : i ≤ m + 1 := hi
    rcases lt_trichotomy i j with h | rfl | h
    · rw [piJ_lt h]; exact of_mem_FF (by omega)
    · rw [piJ_self]; exact one_mem _
    · rw [piJ_gt h]; exact of_mem_FF (by omega)
  | one => rw [map_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [map_inv]; exact inv_mem hx

/-! ### The first two normalisations -/

/- An endomorphism that conjugates every twist, induces the identity on the braids without the first
strand, and fixes the second twist. -/
structure Norm (m : ℕ) (χ : Br (m + 1) → Br (m + 1)) : Prop extends PEnd (m + 1) χ where
  del0 : ∀ x ∈ Pu (m + 1), BraidGroup.del m 0 (χ x) = BraidGroup.del m 0 x
  fix1 : χ (s (m + 1) 1 * s (m + 1) 1) = s (m + 1) 1 * s (m + 1) 1

theorem wind_eq_of_del {m : ℕ} {x : Br (m + 1)} (hx : x ∈ Pu (m + 1))
    (h : BraidGroup.del m 0 x = 1) :
    ∃ w ∈ FF m, x = wind (m + 1) w := ⟨_, coc_left_mem x 0, eq_wind hx h⟩

theorem exists_norm {m : ℕ} (hm : 0 < m) {χ : Br (m + 1) → Br (m + 1)} (hχ : PEnd (m + 1) χ)
    (ih : ∀ χ' : Br m → Br m, PEnd m χ' → ∃ g ∈ Pu m, ∀ x ∈ Pu m, χ' x = g * x * g⁻¹) :
    ∃ k ∈ Pu (m + 1), Norm m (fun x => k⁻¹ * χ x * k) := by
  obtain ⟨g, hg, h1⟩ := ih _ (hχ.del hm (j := 0) (by omega))
  have h2 : ∀ x ∈ Pu (m + 1), BraidGroup.del m 0 (χ x) = g * BraidGroup.del m 0 x * g⁻¹ :=
    fun x hx => by rw [hχ.del_image (by omega) hx, h1 _ (del_mem (by omega) hx)]
  have hG : sh m g ∈ Pu (m + 1) := sh_mem hg
  have hχ1 := hχ.conjBy hG
  have h3 : ∀ x ∈ Pu (m + 1), BraidGroup.del m 0 ((sh m g)⁻¹ * χ x * sh m g) =
      BraidGroup.del m 0 x := fun x hx => by
    rw [del_mul_pure (mul_mem (inv_mem hG) (hχ.mem hx)), del_mul_pure (inv_mem hG),
      del_inv_pure hG, del_zero_sh, h2 x hx]
    group
  -- the image of the second twist
  obtain ⟨a, ha⟩ := exists_sq_s (show 1 < m + 1 by omega)
  obtain ⟨k, hk, h4⟩ := hχ1.conj a
  rw [← ha] at h4
  have hs1 : s (m + 1) 1 * s (m + 1) 1 = sh m (s m 0 * s m 0) := by
    rw [map_mul, sh_s hm]
  have h5 : Commute (BraidGroup.del m 0 k) (s m 0 * s m 0) := by
    have h6 := h3 _ (s_sq_mem (m + 1) 1)
    rw [h4, del_mul_pure (mul_mem hk (s_sq_mem _ _)), del_mul_pure hk, del_inv_pure hk, hs1,
      del_zero_sh] at h6
    exact mul_inv_eq_iff_eq_mul.1 h6
  set u := (coc m k 0).left
  have hku : k = wind (m + 1) u * sh m (BraidGroup.del m 0 k) := eq_emb hk
  have hU : wind (m + 1) u ∈ Pu (m + 1) := wind_mem u
  have h7 : (sh m g)⁻¹ * χ (s (m + 1) 1 * s (m + 1) 1) * sh m g =
      wind (m + 1) u * (s (m + 1) 1 * s (m + 1) 1) * (wind (m + 1) u)⁻¹ := by
    rw [h4, hku]
    have h8 : Commute (sh m (BraidGroup.del m 0 k)) (s (m + 1) 1 * s (m + 1) 1) := by
      rw [hs1]; exact h5.map (sh m)
    rw [← hku]
    nth_rewrite 1 [hku]
    nth_rewrite 2 [hku]
    calc _ = wind (m + 1) u * (sh m (BraidGroup.del m 0 k) * (s (m + 1) 1 * s (m + 1) 1)) *
          (sh m (BraidGroup.del m 0 k))⁻¹ * (wind (m + 1) u)⁻¹ := by group
      _ = _ := by rw [h8.eq]; group
  refine ⟨sh m g * wind (m + 1) u, mul_mem hG hU, ?_⟩
  have e : (fun x => (sh m g * wind (m + 1) u)⁻¹ * χ x * (sh m g * wind (m + 1) u)) =
      fun x => (wind (m + 1) u)⁻¹ * ((sh m g)⁻¹ * χ x * sh m g) * wind (m + 1) u := by
    funext x; group
  rw [e]
  refine ⟨hχ1.conjBy hU, fun x hx => ?_, ?_⟩
  · have h9 := hχ1.mem hx
    rw [del_mul_pure (mul_mem (inv_mem hU) h9), del_mul_pure (inv_mem hU), del_inv_pure hU,
      del_zero_wind, h3 x hx, inv_one, one_mul, mul_one]
  · rw [h7]; group

namespace Norm

variable {m : ℕ} {χ : Br (m + 1) → Br (m + 1)} (hχ : Norm m χ)

include hχ

/- The image of the winding part is a winding part. -/
theorem image_wind (w : FreeGroup ℕ) : ∃ v ∈ FF m, χ (wind (m + 1) w) = wind (m + 1) v :=
  wind_eq_of_del (hχ.mem (wind_mem w)) (by rw [hχ.del0 _ (wind_mem w), del_zero_wind])

/- The images of winding parts fixed by the second twist. -/
theorem image_wind_fixed (hm : 0 < m) {w : FreeGroup ℕ} (hw : artinAut 0 (artinAut 0 w) = w) :
    ∃ v, addF (shF v) ∈ FF m ∧ χ (wind (m + 1) w) = wind (m + 1) (addF (shF v)) := by
  obtain ⟨v, hv, h1⟩ := hχ.image_wind w
  have hs1 : s (m + 1) 1 * s (m + 1) 1 = sh m (s m 0 * s m 0) := by rw [map_mul, sh_s hm]
  have hr : ∀ x, rho m (s m 0 * s m 0) x = artinAut 0 (artinAut 0 x) := fun x => by
    rw [map_mul, MulAut.mul_apply, rho_s hm]
  have h2 : wind (m + 1) (rho m (s m 0 * s m 0) v) = wind (m + 1) v := by
    rw [wind_rho, ← hs1, ← h1]
    conv_lhs => rw [← hχ.fix1]
    rw [← hχ.inv (s_sq_mem _ _), ← hχ.mul (s_sq_mem _ _) (wind_mem _),
      ← hχ.mul (mul_mem (s_sq_mem _ _) (wind_mem _)) (inv_mem (s_sq_mem _ _)), hs1, ← wind_rho, hr,
      hw]
  have h3 := wind_injOn (rho_mem_FF _ hv) hv h2
  rw [hr] at h3
  obtain ⟨v', rfl⟩ := fixed_twist h3
  exact ⟨v', hv, h1⟩

end Norm

theorem eq_one_of_commute_two {u : FreeGroup ℕ} (h0 : Commute (of 0) u) (h1 : Commute (of 1) u) :
    u = 1 := by
  obtain ⟨b, hb⟩ := FreeGroup.commute_of_iff.1 h0
  obtain ⟨c, hc⟩ := FreeGroup.commute_of_iff.1 h1
  have h3 : (of 0 : FreeGroup ℕ) ^ b = of 1 ^ c := hb.trans hc.symm
  have h4 := congrArg (FreeGroup.lift fun i : ℕ =>
    if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1) h3
  simp only [map_zpow, FreeGroup.lift_apply_of, ite_true, one_ne_zero, ite_false, one_zpow] at h4
  have h5 : b = 0 := by simpa [← ofAdd_zsmul] using h4
  rw [← hb, h5]
  simp

theorem expo_wind_of {m k : ℕ} (hk : k < m) : expo m (wind m (of k)) = Multiplicative.ofAdd 2 := by
  obtain ⟨g, hg⟩ := exists_sq_wind hk (1 : Br m)
  rw [one_mul, inv_one, mul_one] at hg
  rw [hg, expo_sq (by omega)]

theorem wind_commute_sh {m : ℕ} {b : Br m} {w : FreeGroup ℕ} (h : rho m b w = w) :
    Commute (sh m b) (wind (m + 1) w) := by
  have h1 := wind_rho b w
  rw [h] at h1
  exact (eq_mul_inv_iff_mul_eq.1 h1).symm

/- On at least four strands, if an endomorphism is normalised with respect to the first strand and
induces the identity after the third strand is forgotten, it is the identity. -/
theorem Norm.eq_id {m : ℕ} (hm : 0 < m) {χ : Br (m + 1 + 1) → Br (m + 1 + 1)}
    (hχ : Norm (m + 1) χ)
    (h2 : ∀ x ∈ Pu (m + 1 + 1), BraidGroup.del (m + 1) 2 (χ x) = BraidGroup.del (m + 1) 2 x) :
    ∀ x ∈ Pu (m + 1 + 1), χ x = x := by
  have hdel2 : ∀ w, BraidGroup.del (m + 1) 2 (wind (m + 1 + 1) w) = wind (m + 1) (piJ 1 w) :=
    fun w => del_succ_wind (by omega) w
  -- words fixed by the second twist
  have hA : ∀ w ∈ FF (m + 1), artinAut 0 (artinAut 0 w) = w →
      χ (wind (m + 1 + 1) w) = wind (m + 1 + 1) w := by
    intro w hwF hw
    obtain ⟨v, hv, h⟩ := hχ.image_wind_fixed (by omega) hw
    obtain ⟨v', rfl⟩ := fixed_twist hw
    have h3 := h2 _ (wind_mem (addF (shF v')))
    rw [h, hdel2, hdel2] at h3
    have h4 := wind_injOn (piJ_mem_FF (by omega) hv) (piJ_mem_FF (by omega) hwF) h3
    rw [piJ_addF_shF, piJ_addF_shF] at h4
    rw [h, h4]
  -- the third twist
  have a0 : artinAut 0 (of 0) = of 1 := artinAut_self 0
  have a1 : artinAut 0 (of 1) = (of 1)⁻¹ * of 0 * of 1 := artinAut_succ 0
  have a2 : ∀ k, artinAut 0 (of (k + 2)) = of (k + 2) := fun k =>
    artinAut_ne (by omega) (by omega)
  have b0 : artinAut 1 (of 0) = of 0 := artinAut_ne (by omega) (by omega)
  have b1 : artinAut 1 (of 1) = of 2 := artinAut_self 1
  have b2 : artinAut 1 (of 2) = (of 2)⁻¹ * of 1 * of 2 := artinAut_succ 1
  have ht : s (m + 1 + 1) 2 * s (m + 1 + 1) 2 = sh (m + 1) (s (m + 1) 1 * s (m + 1) 1) := by
    rw [map_mul, sh_s (by omega)]
  have hrt : ∀ w, rho (m + 1) (s (m + 1) 1 * s (m + 1) 1) w = artinAut 1 (artinAut 1 w) :=
    fun w => by rw [map_mul, MulAut.mul_apply, rho_s (by omega)]
  have tP : s (m + 1 + 1) 2 * s (m + 1 + 1) 2 ∈ Pu (m + 1 + 1) := s_sq_mem _ _
  have hB : χ (s (m + 1 + 1) 2 * s (m + 1 + 1) 2) = s (m + 1 + 1) 2 * s (m + 1 + 1) 2 := by
    have h3 := eq_emb (hχ.mem tP)
    have h4 : (coc (m + 1) (χ (s (m + 1 + 1) 2 * s (m + 1 + 1) 2)) 0).right =
        s (m + 1) 1 * s (m + 1) 1 := by
      have h5 := hχ.del0 _ tP
      rw [ht, del_zero_sh, ← ht] at h5
      exact h5
    have huF : (coc (m + 1) (χ (s (m + 1 + 1) 2 * s (m + 1 + 1) 2)) 0).left ∈ FF (m + 1) :=
      coc_left_mem _ 0
    rw [h4, ← ht] at h3
    set u := (coc (m + 1) (χ (s (m + 1 + 1) 2 * s (m + 1 + 1) 2)) 0).left
    have hz0 : artinAut 0 (of 0 * of 1 * of 2) = of 0 * of 1 * of 2 := by
      rw [map_mul, map_mul, a0, a1, a2 0]; group
    have hz1 : artinAut 1 (of 0 * of 1 * of 2) = of 0 * of 1 * of 2 := by
      rw [map_mul, map_mul, b0, b1, b2]; group
    have hzF : of 0 * of 1 * of 2 ∈ FF (m + 1) :=
      mul_mem (mul_mem (of_mem_FF (by omega)) (of_mem_FF (by omega))) (of_mem_FF (by omega))
    have c1 : Commute (s (m + 1 + 1) 2 * s (m + 1 + 1) 2)
        (wind (m + 1 + 1) (of 0 * of 1 * of 2)) := by
      rw [ht]; exact wind_commute_sh (by rw [hrt, hz1, hz1])
    have c2 : Commute (χ (s (m + 1 + 1) 2 * s (m + 1 + 1) 2))
        (wind (m + 1 + 1) (of 0 * of 1 * of 2)) := by
      have h5 : Commute (χ (s (m + 1 + 1) 2 * s (m + 1 + 1) 2))
          (χ (wind (m + 1 + 1) (of 0 * of 1 * of 2))) := by
        rw [Commute, SemiconjBy, ← hχ.mul tP (wind_mem _), ← hχ.mul (wind_mem _) tP, c1.eq]
      rwa [hA _ hzF (by rw [hz0, hz0])] at h5
    have c3 : Commute (wind (m + 1 + 1) u) (wind (m + 1 + 1) (of 0 * of 1 * of 2)) := by
      have h5 : wind (m + 1 + 1) u = χ (s (m + 1 + 1) 2 * s (m + 1 + 1) 2) *
          (s (m + 1 + 1) 2 * s (m + 1 + 1) 2)⁻¹ := eq_mul_inv_of_mul_eq h3.symm
      rw [h5]; exact c2.mul_left c1.inv_left
    have c4 : Commute u (of 0 * of 1 * of 2) := by
      refine wind_injOn (mul_mem huF hzF) (mul_mem hzF huF) ?_
      rw [map_mul _ u, map_mul _ _ u]; exact c3.eq
    obtain ⟨c, n, k, hn, hk⟩ := IsFreeGroup.commute_iff_exists_zpow.1 c4
    have e1 : k * (expo (m + 1 + 1) (wind (m + 1 + 1) c)).toAdd = 6 := by
      have h5 := congrArg (fun x => (expo (m + 1 + 1) (wind (m + 1 + 1) x)).toAdd) hk
      simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul] at h5
      rw [expo_wind_of (by omega), expo_wind_of (by omega), expo_wind_of (by omega)] at h5
      rw [← h5]; rfl
    have e2 : n * (expo (m + 1 + 1) (wind (m + 1 + 1) c)).toAdd = 0 := by
      obtain ⟨g, hg⟩ := exists_sq_s (show 2 < m + 1 + 1 by omega)
      have h5 := hχ.expo_sq_image (by omega) g
      rw [← hg, h3, map_mul, expo_s_sq (by omega), hn, map_zpow, map_zpow] at h5
      have h6 := congrArg Multiplicative.toAdd (mul_eq_right.1 h5)
      simpa using h6
    have e3 : n = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact h
      · rw [h, mul_zero] at e1; omega
    rw [h3, hn, e3, zpow_zero, map_one, one_mul]
  -- the first free generator
  have hF0 : (of 0 : FreeGroup ℕ) ∈ FF (m + 1) := of_mem_FF (by omega)
  have hC : χ (wind (m + 1 + 1) (of 0)) = wind (m + 1 + 1) (of 0) := by
    obtain ⟨v, hv, h3⟩ := hχ.image_wind (of 0)
    have c1 : Commute (s (m + 1 + 1) 2 * s (m + 1 + 1) 2) (wind (m + 1 + 1) (of 0)) := by
      rw [ht]; exact wind_commute_sh (by rw [hrt, b0, b0])
    have c2 : Commute (s (m + 1 + 1) 2 * s (m + 1 + 1) 2) (wind (m + 1 + 1) v) := by
      rw [← h3]
      conv_lhs => rw [← hB]
      rw [Commute, SemiconjBy, ← hχ.mul tP (wind_mem _), ← hχ.mul (wind_mem _) tP, c1.eq]
    have h4 : artinAut 1 (artinAut 1 v) = v := by
      rw [← hrt]
      refine wind_injOn (rho_mem_FF _ hv) hv ?_
      rw [wind_rho, ← ht, c2.eq, mul_inv_cancel_right]
    obtain ⟨v', rfl⟩ := fixed_twist_one h4
    have h5 := h2 _ (wind_mem (of 0))
    rw [h3, hdel2, hdel2, piJ_lt (by omega)] at h5
    have h6 := wind_injOn (piJ_mem_FF (by omega) hv) (of_mem_FF (by omega)) h5
    rw [piJ_rotF_shF] at h6
    have h7 : v' = of 1 := by
      rw [← exF_exF v', h6, exF, FreeGroup.map.of, Equiv.swap_apply_left]
    rw [h3, h7, shF_of, rotF_two]
  -- all free generators
  have hD : ∀ w, χ (wind (m + 1 + 1) w) = wind (m + 1 + 1) w := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => rw [map_one, hχ.one]
    | of k =>
      rcases k with _ | _ | k
      · exact hC
      · have h3 := hA (of 0 * of 1) (mul_mem hF0 (of_mem_FF (by omega))) (by
          have : artinAut 0 (of 0 * of 1) = of 0 * of 1 := by rw [map_mul, a0, a1]; group
          rw [this, this])
        rw [map_mul, hχ.mul (wind_mem _) (wind_mem _), hC] at h3
        exact mul_left_cancel h3
      · rcases le_or_gt (k + 2) (m + 1) with hk | hk
        · exact hA _ (of_mem_FF hk) (by rw [a2, a2])
        · have : wind (m + 1 + 1) (of (k + 2)) = 1 := by
            rw [wind_of, s_of_le (by omega)]; group
          rw [show k + 1 + 1 = k + 2 from rfl, this, hχ.one]
    | inv_of i ih => rw [map_inv, hχ.inv (wind_mem _), ih]
    | mul x y hx hy => rw [map_mul, hχ.mul (wind_mem _) (wind_mem _), hx, hy]
  -- the braids without the first strand
  have hE : ∀ y ∈ Pu (m + 1), χ (sh (m + 1) y) = sh (m + 1) y := by
    intro y hy
    have hyP : sh (m + 1) y ∈ Pu (m + 1 + 1) := sh_mem hy
    have h3 := eq_emb (hχ.mem hyP)
    have h4 : (coc (m + 1) (χ (sh (m + 1) y)) 0).right = y := by
      have h5 := hχ.del0 _ hyP
      rwa [del_zero_sh] at h5
    have huF := coc_left_mem (χ (sh (m + 1) y)) 0
    rw [h4] at h3
    set u := (coc (m + 1) (χ (sh (m + 1) y)) 0).left
    have key : ∀ w ∈ FF (m + 1), Commute w u := by
      intro w hw
      have hw' : rho (m + 1) y⁻¹ w ∈ FF (m + 1) := rho_mem_FF _ hw
      have h5 : sh (m + 1) y * wind (m + 1 + 1) (rho (m + 1) y⁻¹ w) * (sh (m + 1) y)⁻¹ =
          wind (m + 1 + 1) w := by
        rw [← wind_rho, map_inv, MulAut.apply_inv_self]
      have h6 := congrArg χ h5
      rw [hχ.mul (mul_mem hyP (wind_mem _)) (inv_mem hyP), hχ.mul hyP (wind_mem _), hχ.inv hyP, hD,
        hD, h3] at h6
      have h7 : wind (m + 1 + 1) u * wind (m + 1 + 1) w * (wind (m + 1 + 1) u)⁻¹ =
          wind (m + 1 + 1) w := by
        conv_rhs => rw [← h6]
        conv_lhs => rw [← h5]
        group
      refine wind_injOn (mul_mem hw huF) (mul_mem huF hw) ?_
      rw [map_mul, map_mul]
      exact (mul_inv_eq_iff_eq_mul.1 h7).symm
    rw [h3, eq_one_of_commute_two (key _ hF0) (key _ (of_mem_FF (by omega))), map_one, one_mul]
  intro x hx
  have h3 := eq_emb hx
  have hy : (coc (m + 1) x 0).right ∈ Pu (m + 1) := del_mem (j := 0) (by omega) hx
  conv_lhs => rw [h3]
  rw [hχ.mul (wind_mem _) (sh_mem hy), hD, hE _ hy, ← h3]

/- The induction step, for at least four strands. -/
theorem Norm.exists_inner {m : ℕ} (hm : 0 < m) {χ : Br (m + 1 + 1) → Br (m + 1 + 1)}
    (hχ : Norm (m + 1) χ)
    (ih : ∀ χ' : Br (m + 1) → Br (m + 1), PEnd (m + 1) χ' →
      ∃ g ∈ Pu (m + 1), ∀ x ∈ Pu (m + 1), χ' x = g * x * g⁻¹) :
    ∃ g ∈ Pu (m + 1 + 1), ∀ x ∈ Pu (m + 1 + 1), χ x = g * x * g⁻¹ := by
  obtain ⟨h, hh, h1⟩ := ih _ (hχ.toPEnd.del (by omega) (j := 2) (by omega))
  have h2 : ∀ x ∈ Pu (m + 1 + 1), BraidGroup.del (m + 1) 2 (χ x) =
      h * BraidGroup.del (m + 1) 2 x * h⁻¹ := fun x hx => by
    rw [hχ.toPEnd.del_image (by omega) hx, h1 _ (del_mem (by omega) hx)]
  have hdel2 : ∀ w, BraidGroup.del (m + 1) 2 (wind (m + 1 + 1) w) = wind (m + 1) (piJ 1 w) :=
    fun w => del_succ_wind (by omega) w
  have h0P : BraidGroup.del m 0 h ∈ Pu m := del_mem (by omega) hh
  -- the conjugating element is central after the first strand is forgotten
  have hcen : ∀ q ∈ Pu m, Commute (BraidGroup.del m 0 h) q := by
    intro q hq
    have hy : ins m 1 q ∈ Pu (m + 1) := ins_mem hq
    have hyP : sh (m + 1) (ins m 1 q) ∈ Pu (m + 1 + 1) := sh_mem hy
    have h3 := eq_emb (hχ.mem hyP)
    have h4 : (coc (m + 1) (χ (sh (m + 1) (ins m 1 q))) 0).right = ins m 1 q := by
      have h5 := hχ.del0 _ hyP
      rwa [del_zero_sh] at h5
    rw [h4] at h3
    have h6 : BraidGroup.del (m + 1) 2 (sh (m + 1) (ins m 1 q)) = sh m q := by
      have := del_succ_sh (ins m 1 q) 1 (by omega)
      rwa [del_ins (by omega)] at this
    have h5 := h2 _ hyP
    rw [h3, del_mul_pure (wind_mem _), hdel2, h6] at h5
    have h7 := congrArg (BraidGroup.del m 0) h5
    rw [del_mul_pure (wind_mem _), del_zero_wind, del_zero_sh, one_mul,
      del_mul_pure (mul_mem hh (sh_mem hq)), del_mul_pure hh, del_zero_sh, del_inv_pure hh] at h7
    exact (eq_mul_inv_iff_mul_eq.1 h7).symm
  obtain ⟨a, ha⟩ := center_Pu h0P hcen
  have hh' : h * zz (m + 1) ^ (-a) ∈ Pu (m + 1) := mul_mem hh (zpow_mem (zz_mem _) _)
  obtain ⟨w, _, hw⟩ := wind_eq_of_del hh' (by
    rw [del_mul_zz (by omega) hh, ha, ← zpow_add, add_neg_cancel, zpow_zero])
  have hK : wind (m + 1 + 1) (addF (shF w)) ∈ Pu (m + 1 + 1) := wind_mem _
  have hKd : BraidGroup.del (m + 1) 2 (wind (m + 1 + 1) (addF (shF w))) =
      h * zz (m + 1) ^ (-a) := by
    rw [hdel2, piJ_addF_shF, hw]
  have hKc : Commute (s (m + 1 + 1) 1 * s (m + 1 + 1) 1) (wind (m + 1 + 1) (addF (shF w))) := by
    have h3 : s (m + 1 + 1) 1 * s (m + 1 + 1) 1 = sh (m + 1) (s (m + 1) 0 * s (m + 1) 0) := by
      rw [map_mul, sh_s (by omega)]
    rw [h3]
    exact wind_commute_sh (by
      rw [map_mul, MulAut.mul_apply, rho_s (by omega), artin_addF_shF, artin_addF_shF])
  have hN : Norm (m + 1) (fun x => (wind (m + 1 + 1) (addF (shF w)))⁻¹ * χ x *
      wind (m + 1 + 1) (addF (shF w))) := by
    refine ⟨hχ.toPEnd.conjBy hK, fun x hx => ?_, ?_⟩
    · rw [del_mul_pure (mul_mem (inv_mem hK) (hχ.mem hx)), del_mul_pure (inv_mem hK),
        del_inv_pure hK, del_zero_wind, hχ.del0 x hx, inv_one, one_mul, mul_one]
    · rw [hχ.fix1, mul_assoc, hKc.eq, inv_mul_cancel_left]
  have hid := hN.eq_id hm (fun x hx => by
    rw [del_mul_pure (mul_mem (inv_mem hK) (hχ.mem hx)), del_mul_pure (inv_mem hK),
      del_inv_pure hK, hKd, h2 x hx, mul_inv_rev]
    have hz := (zz_comm (BraidGroup.del (m + 1) 2 x)).zpow_left (-a)
    calc _ = (zz (m + 1) ^ (-a))⁻¹ * (BraidGroup.del (m + 1) 2 x * zz (m + 1) ^ (-a)) := by group
      _ = _ := by rw [← hz.eq, inv_mul_cancel_left])
  refine ⟨wind (m + 1 + 1) (addF (shF w)), hK, fun x hx => ?_⟩
  have h3 := hid x hx
  nth_rewrite 2 [← h3]
  group

/- The matrix computation for three strands. -/
theorem matrix_step {x' y' g₁ g₂ y : SL(2, ℤ)} (hg : g₁ ∈ Γ(2))
    (hx : x' = g₁ * (ModularGroup.T * ModularGroup.T) * g₁⁻¹) (hy : y' = g₂ * y * g₂⁻¹)
    (hty : y.1.trace = 2) (hxy00 : (x' * y') 0 0 = -1) (hxy01 : (x' * y') 0 1 = 0)
    (hxy10 : (x' * y') 1 0 = -2) (hxy11 : (x' * y') 1 1 = -1) :
    ∃ i : ℤ, x' 0 0 = 1 - 4 * i ∧ x' 0 1 = 2 ∧ x' 1 0 = -8 * i ^ 2 ∧ x' 1 1 = 1 + 4 * i := by
  obtain ⟨_, ⟨i, hi⟩, _, _⟩ := mem_Gamma_two_iff.1 hg
  obtain ⟨a1, a2, a3, a4⟩ := T_entries
  obtain ⟨b1, b2, b3, b4⟩ := inv_entries g₁
  have hd := (Matrix.det_fin_two g₁.1).symm.trans g₁.2
  have hdx := (Matrix.det_fin_two x'.1).symm.trans x'.2
  have htr : y'.1.trace = 2 := by rw [hy, trace_conj, hty]
  have e00 : x' 0 0 = 1 - 2 * (g₁ 0 0 * g₁ 1 0) := by
    rw [hx]; simp only [mul00, mul01, mul10, mul11, a1, a2, a3, a4, b1, b3]
    linear_combination hd
  have e01 : x' 0 1 = 2 * (g₁ 0 0) ^ 2 := by
    rw [hx]; simp only [mul00, mul01, mul10, mul11, a1, a2, a3, a4, b2, b4]
    ring
  have e10 : x' 1 0 = -2 * (g₁ 1 0) ^ 2 := by
    rw [hx]; simp only [mul00, mul01, mul10, mul11, a1, a2, a3, a4, b1, b3]
    ring
  have e11 : x' 1 1 = 1 + 2 * (g₁ 0 0 * g₁ 1 0) := by
    rw [hx]; simp only [mul00, mul01, mul10, mul11, a1, a2, a3, a4, b2, b4]
    linear_combination hd
  -- `y' = x'⁻¹ (x' y')`
  have f00 : y' 0 0 = -(x' 1 1) + 2 * x' 0 1 := by
    rw [mul00] at hxy00; rw [mul10] at hxy10
    linear_combination (x' 1 1) * hxy00 - (x' 0 1) * hxy10 - (y' 0 0) * hdx
  have f11 : y' 1 1 = -(x' 0 0) := by
    rw [mul01] at hxy01; rw [mul11] at hxy11
    linear_combination (x' 0 0) * hxy11 - (x' 1 0) * hxy01 - (y' 1 1) * hdx
  have hp : (g₁ 0 0) ^ 2 = 1 := by
    rw [Matrix.trace_fin_two, f00, f11, e00, e11, e01] at htr
    linarith
  refine ⟨g₁ 0 0 * i, ?_, ?_, ?_, ?_⟩
  · rw [e00, hi]; ring
  · rw [e01, hp]; norm_num
  · rw [e10, hi]; linear_combination (8 * i ^ 2) * hp
  · rw [e11, hi]; ring

theorem mat2_wind_zero : mat2 (wind 2 (of 0)) = ModularGroup.T * ModularGroup.T := by
  have u : mat2 (s 2 0) = ModularGroup.T := mat2_s0
  rw [wind_of, tt, inv_one, one_mul, mul_one, map_mul, u]

theorem mat2_wind_one :
    mat2 (wind 2 (of 1)) = ModularGroup.T⁻¹ * (matV * matV) * ModularGroup.T := by
  have u : mat2 (s 2 0) = ModularGroup.T := mat2_s0
  have v : mat2 (s 2 1) = matV := mat2_s1
  rw [wind_of, tt, tt, mul_one, map_mul, map_mul, map_inv, map_mul, u, v]

/- The base case of three strands. -/
theorem Norm.exists_inner_two {χ : Br 2 → Br 2} (hχ : Norm 1 χ) :
    ∃ g ∈ Pu 2, ∀ x ∈ Pu 2, χ x = g * x * g⁻¹ := by
  have a0 : artinAut 0 (of 0) = of 1 := artinAut_self 0
  have a1 : artinAut 0 (of 1) = (of 1)⁻¹ * of 0 * of 1 := artinAut_succ 0
  have a01 : artinAut 0 (of 0 * of 1) = of 0 * of 1 := by rw [map_mul, a0, a1]; group
  have P0 : wind 2 (of 0) ∈ Pu 2 := wind_mem _
  have P1 : wind 2 (of 1) ∈ Pu 2 := wind_mem _
  obtain ⟨g0, hg0⟩ := exists_sq_wind (show 0 < 2 by omega) (1 : Br 2)
  obtain ⟨g1, hg1⟩ := exists_sq_wind (show 1 < 2 by omega) (1 : Br 2)
  rw [one_mul, inv_one, mul_one] at hg0 hg1
  obtain ⟨p0, hp0, hc0⟩ := hχ.conj g0
  obtain ⟨p1, hp1, hc1⟩ := hχ.conj g1
  rw [← hg0] at hc0
  rw [← hg1] at hc1
  have ex0 := expo_wind_of (show 0 < 2 by omega)
  have ex1 := expo_wind_of (show 1 < 2 by omega)
  -- the product of the two twists is fixed
  have hW : χ (wind 2 (of 0 * of 1)) = wind 2 (of 0 * of 1) := by
    obtain ⟨v, hv, h⟩ := hχ.image_wind_fixed (by omega) (w := of 0 * of 1) (by rw [a01, a01])
    have hv0 : v ∈ FF 0 := by
      have := piJ_mem_FF (m := 0) (j := 1) (by omega) hv
      rwa [piJ_addF_shF] at this
    have hv1 : v ∈ Subgroup.zpowers (of 0 : FreeGroup ℕ) := by
      rw [Subgroup.zpowers_eq_closure]
      refine Subgroup.closure_mono ?_ hv0
      rintro _ ⟨i, hi, rfl⟩
      have : i = 0 := Nat.le_zero.1 hi
      rw [this]; rfl
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv1
    rw [map_zpow, map_zpow, shF_of, addF_one, map_zpow] at h
    have h3 := congrArg (expo 2) h
    rw [map_mul, hχ.mul P0 P1, map_mul, hc0, hc1, expo_conj, expo_conj, map_zpow, map_mul, ex0, ex1,
      ← ofAdd_add, ← ofAdd_zsmul] at h3
    have h4 := Multiplicative.ofAdd.injective h3
    have h5 : i = 1 := by simp only [smul_eq_mul] at h4; omega
    rw [h, h5, zpow_one]
  -- the matrices
  obtain ⟨u1, u2, u3, u4⟩ := T_entries
  obtain ⟨v1, v2, v3, v4⟩ := matV_entries
  have hWm : mat2 (wind 2 (of 0 * of 1)) = ModularGroup.T * matV * matV * ModularGroup.T := by
    rw [map_mul, map_mul, mat2_wind_zero, mat2_wind_one]; group
  have hprod : mat2 (χ (wind 2 (of 0))) * mat2 (χ (wind 2 (of 1))) =
      ModularGroup.T * matV * matV * ModularGroup.T := by
    rw [← hWm, ← map_mul, ← hχ.mul P0 P1, ← map_mul, hW]
  have hWe : ∀ z : SL(2, ℤ), z = ModularGroup.T * matV * matV * ModularGroup.T →
      z 0 0 = -1 ∧ z 0 1 = 0 ∧ z 1 0 = -2 ∧ z 1 1 = -1 := by
    rintro z rfl
    simp only [mul00, mul01, mul10, mul11, u1, u2, u3, u4, v1, v2, v3, v4]
    norm_num
  obtain ⟨w1, w2, w3, w4⟩ := hWe _ hprod
  obtain ⟨i, i1, i2, i3, i4⟩ := matrix_step (g₁ := mat2 p0) (g₂ := mat2 p1)
    (y := ModularGroup.T⁻¹ * (matV * matV) * ModularGroup.T) (mat_even hp0 threeStrands)
    (by rw [hc0, map_mul, map_mul, map_inv, mat2_wind_zero])
    (by rw [hc1, map_mul, map_mul, map_inv, mat2_wind_one]) (by
      have : ModularGroup.T⁻¹ * (matV * matV) * ModularGroup.T =
          ModularGroup.T⁻¹ * (matV * matV) * ModularGroup.T⁻¹⁻¹ := by rw [inv_inv]
      rw [this, trace_conj, Matrix.trace_fin_two, mul00, mul11, v1, v2, v3, v4]
      norm_num) w1 w2 w3 w4
  -- the correcting element
  set K := wind 2 (of 0 * of 1) ^ i with hK
  have hKP : K ∈ Pu 2 := zpow_mem (wind_mem _) _
  have hKm : ∃ c, IsScalar c ∧ mat2 K = c * matV ^ (-(2 * i)) := by
    have hsc : IsScalar (mat2 (wind 2 (of 0 * of 1)) * matV ^ (2 : ℤ)) := by
      obtain ⟨c1, c2, c3, c4⟩ := matV_zpow 2
      obtain ⟨d1, d2, d3, d4⟩ := hWe _ hWm
      refine isScalar_iff_entries.2 ⟨?_, ?_, ?_⟩ <;>
        simp only [mul00, mul01, mul10, mul11, c1, c2, c3, c4, d1, d2, d3, d4] <;> norm_num
    refine ⟨_, zpow_mem hsc i, ?_⟩
    have e1 : mat2 (wind 2 (of 0 * of 1)) =
        mat2 (wind 2 (of 0 * of 1)) * matV ^ (2 : ℤ) * matV ^ (-2 : ℤ) := by
      rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    rw [hK, map_zpow]
    conv_lhs => rw [e1]
    rw [(hsc.commute _).mul_zpow, ← zpow_mul]
    congr 2
    ring
  have hN := hχ.toPEnd.conjBy hKP
  -- the first twist is now fixed
  have hx0 : K⁻¹ * χ (wind 2 (of 0)) * K = wind 2 (of 0) := by
    have hm : mat2 (K⁻¹ * χ (wind 2 (of 0)) * K) = mat2 (wind 2 (of 0)) := by
      obtain ⟨c, hc, hcK⟩ := hKm
      have e1 : mat2 (χ (wind 2 (of 0))) =
          matV ^ (-(2 * i)) * (ModularGroup.T * ModularGroup.T) * (matV ^ (-(2 * i)))⁻¹ := by
        obtain ⟨c1, c2, c3, c4⟩ := matV_zpow (-(2 * i))
        obtain ⟨d1, d2, d3, d4⟩ := inv_entries (matV ^ (-(2 * i)))
        refine sl_ext ?_ ?_ ?_ ?_ <;>
          simp only [mul00, mul01, mul10, mul11, c1, c2, c3, c4, d1, d2, d3, d4, u1, u2, u3, u4, i1,
            i2, i3, i4] <;> ring
      rw [map_mul, map_mul, map_inv, hcK, e1, mat2_wind_zero, mul_inv_rev]
      calc _ = (matV ^ (-(2 * i)))⁻¹ * (c⁻¹ * (matV ^ (-(2 * i)) *
            (ModularGroup.T * ModularGroup.T) * (matV ^ (-(2 * i)))⁻¹)) * c *
              matV ^ (-(2 * i)) := by group
        _ = _ := by rw [(IsScalar.commute (inv_mem hc) _).eq]; group
    have hP : K⁻¹ * χ (wind 2 (of 0)) * K * (wind 2 (of 0))⁻¹ ∈ Pu 2 :=
      mul_mem (hN.mem P0) (inv_mem P0)
    obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.1 (ker_mat2 hP (by
      change IsScalar (mat2 _)
      rw [map_mul, hm, map_inv, mul_inv_cancel]; exact one_mem _))
    have h3 := congrArg (expo 2) hc.symm
    have e1 : expo 2 (K⁻¹ * χ (wind 2 (of 0)) * K * (wind 2 (of 0))⁻¹) = 1 := by
      have := expo_conj K⁻¹ (χ (wind 2 (of 0)))
      rw [inv_inv] at this
      rw [map_mul, map_inv, this, hc0, expo_conj, mul_inv_cancel]
    rw [e1, map_zpow, expo_zz, ← ofAdd_zsmul] at h3
    have h4 : (0 : ℤ) = c • ((KK 2 : ℕ) : ℤ) := Multiplicative.ofAdd.injective h3
    have h5 : c = 0 := by simp only [KK, smul_eq_mul] at h4; push_cast at h4; omega
    rw [h5, zpow_zero] at hc
    exact mul_inv_eq_one.1 hc.symm
  have hWK : K⁻¹ * χ (wind 2 (of 0 * of 1)) * K = wind 2 (of 0 * of 1) := by
    have : Commute (wind 2 (of 0 * of 1)) K := (Commute.refl _).zpow_right i
    rw [hW, mul_assoc, this.eq, inv_mul_cancel_left]
  have hx1 : K⁻¹ * χ (wind 2 (of 1)) * K = wind 2 (of 1) := by
    have h3 := hN.mul P0 P1
    rw [← map_mul, hWK, hx0, map_mul] at h3
    exact (mul_left_cancel h3).symm
  have hs : K⁻¹ * χ (s 2 1 * s 2 1) * K = s 2 1 * s 2 1 := by
    have h3 : s 2 1 * s 2 1 = sh 1 (s 1 0 * s 1 0) := by rw [map_mul, sh_s (by omega)]
    have h4 : Commute (s 2 1 * s 2 1) K := by
      have h5 : rho 1 (s 1 0 * s 1 0) = artinAut 0 * artinAut 0 := by
        rw [map_mul, rho_s (by omega)]
      rw [h3]
      exact (wind_commute_sh (by rw [h5, MulAut.mul_apply, a01, a01])).zpow_right i
    rw [hχ.fix1, mul_assoc, h4.eq, inv_mul_cancel_left]
  have hw : ∀ w, K⁻¹ * χ (wind 2 w) * K = wind 2 w := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => rw [map_one, hχ.one]; group
    | of k =>
      rcases k with _ | _ | k
      · exact hx0
      · exact hx1
      · have : wind 2 (of (k + 2)) = 1 := by rw [wind_of, s_of_le (by omega)]; group
        rw [show k + 1 + 1 = k + 2 from rfl, this, hχ.one]; group
    | inv_of j ih =>
      have h3 := hN.inv (wind_mem (of j))
      rw [ih] at h3
      rw [map_inv, h3]
    | mul x y hx hy =>
      have h3 := hN.mul (wind_mem x) (wind_mem y)
      rw [hx, hy] at h3
      rw [map_mul, h3]
  refine ⟨K, hKP, fun x hx => ?_⟩
  have hid : K⁻¹ * χ x * K = x := by
    have h3 := eq_emb hx
    have hb : (coc 1 x 0).right ∈ Pu 1 := del_mem (j := 0) (by omega) hx
    obtain ⟨a, ha⟩ := center_Pu hb fun q _ => commute_Br1 _ q
    have hz : sh 1 (zz 1 ^ a) = (s 2 1 * s 2 1) ^ a := by
      have h4 : zz 1 = s 1 0 * s 1 0 := by simp [zz, tw, tt]
      rw [map_zpow, h4, map_mul, sh_s (by omega)]
    rw [ha, hz] at h3
    rw [h3, hN.mul (wind_mem _) (zpow_mem (s_sq_mem _ _) _), hw, hN.zpow (s_sq_mem _ _), hs]
  conv_rhs => rw [← hid]
  group

/- **Endomorphisms that conjugate every twist are inner.** On at least two strands, an endomorphism
of the pure braid group that sends every twist to a conjugate of itself by a pure braid is an inner
automorphism. -/
theorem PEnd.inner : ∀ {m : ℕ}, 1 ≤ m → ∀ χ : Br m → Br m, PEnd m χ →
    ∃ g ∈ Pu m, ∀ x ∈ Pu m, χ x = g * x * g⁻¹
  | 1, _, χ, hχ => by
    refine ⟨1, one_mem _, fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := center_Pu hx fun q _ => commute_Br1 _ q
    have h4 : zz 1 = sq 1 1 := by simp [zz, tw, tt, sq]
    obtain ⟨p, _, hp⟩ := hχ.conj 1
    rw [hχ.zpow (zz_mem 1), h4, hp, (commute_Br1 p _).eq]
    group
  | 2, _, χ, hχ => by
    obtain ⟨k, hk, hN⟩ := exists_norm (by omega) hχ (PEnd.inner le_rfl)
    obtain ⟨g, hg, h⟩ := hN.exists_inner_two
    exact ⟨k * g, mul_mem hk hg, fun x hx => by
      have := h x hx
      calc χ x = k * (k⁻¹ * χ x * k) * k⁻¹ := by group
        _ = _ := by rw [this]; group⟩
  | m + 3, _, χ, hχ => by
    obtain ⟨k, hk, hN⟩ := exists_norm (by omega) hχ (PEnd.inner (by omega))
    obtain ⟨g, hg, h⟩ := hN.exists_inner (by omega) (PEnd.inner (by omega))
    exact ⟨k * g, mul_mem hk hg, fun x hx => by
      have := h x hx
      calc χ x = k * (k⁻¹ * χ x * k) * k⁻¹ := by group
        _ = _ := by rw [this]; group⟩

end MathlibExt.GroupTheory.BraidGroup

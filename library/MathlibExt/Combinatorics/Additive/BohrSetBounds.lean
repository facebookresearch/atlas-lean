/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Additive.BohrSet
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Volume and doubling bounds for Bohr sets

Proves the volume lower bound and radius-doubling inequality for closed Bohr sets
`MathlibExt.Combinatorics.BohrSet.bohrSet` over finite abelian groups via pigeonhole
partitions of `UnitAddCircle` boxes.
-/

namespace MathlibExt.Combinatorics.BohrSet

private lemma ncard_le_card_mul_bohrSet {G β : Type*} [AddCommGroup G] [Finite G]
    (Γ : Finset (G →+ UnitAddCircle)) {ρ : ℝ} (S : Set G) (Φ : G → β) (t : Finset β)
    (hmaps : ∀ x ∈ S, Φ x ∈ t)
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, Φ x = Φ y → y - x ∈ bohrSet Γ ρ) :
    S.ncard ≤ t.card * (bohrSet Γ ρ).ncard := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let s : Finset G := Set.Finite.toFinset (Set.toFinite S)
  have hs_mem : ∀ x, x ∈ s ↔ x ∈ S := fun x => Set.Finite.mem_toFinset _
  have hs_ncard : s.card = S.ncard := by
    rw [← Set.ncard_coe_finset s, Set.Finite.coe_toFinset]
  rw [← hs_ncard, mul_comm]
  refine Finset.card_le_mul_card_image_of_maps_to
    (fun a ha => hmaps a ((hs_mem a).mp ha)) _ ?_
  intro b _
  set fib := s.filter fun a => Φ a = b
  by_cases hne : fib.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨hx₀S, hΦx₀⟩ := Finset.mem_filter.mp hx₀
    have hinj : Set.InjOn (fun y => y - x₀) (fib : Set G) := fun y₁ _ y₂ _ h =>
      sub_left_injective h
    have himg : ((fib.image fun y => y - x₀) : Set G) ⊆ bohrSet Γ ρ := by
      intro z hz
      rw [Finset.coe_image, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      obtain ⟨hyS, hΦy⟩ := Finset.mem_filter.mp hy
      exact hdiff x₀ ((hs_mem x₀).mp hx₀S) y ((hs_mem y).mp hyS) (hΦx₀.trans hΦy.symm)
    calc fib.card = (fib.image fun y => y - x₀).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ = ((fib.image fun y => y - x₀) : Set G).ncard :=
          (Set.ncard_coe_finset _).symm
      _ ≤ (bohrSet Γ ρ).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma norm_sub_unitAddCircle_le {a b : ℝ} {ρ : ℝ} (hρ_le : ρ ≤ 1 / 2)
    (hdiff : |a - b| ≤ ρ) : ‖(a : UnitAddCircle) - (b : UnitAddCircle)‖ ≤ ρ := by
  have hab : |(a - b : ℝ)| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one]
    exact hdiff.trans hρ_le
  rw [← QuotientAddGroup.mk_sub,
    show (QuotientAddGroup.mk (a - b) : UnitAddCircle) = ((a - b : ℝ) : UnitAddCircle) from rfl,
    AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero |>.mpr hab]
  exact hdiff

private noncomputable def unitBucket (ρ : ℝ) (t : ℝ) : Fin 4 :=
  if t ≤ -ρ then 0 else if t ≤ 0 then 1 else if t ≤ ρ then 2 else 3

private lemma abs_sub_le_of_unitBucket_eq {ρ a b : ℝ} (ha : |a| ≤ 2 * ρ) (hb : |b| ≤ 2 * ρ)
    (heq : unitBucket ρ a = unitBucket ρ b) : |a - b| ≤ ρ := by
  rw [abs_le] at ha hb ⊢
  dsimp only [unitBucket] at heq
  split_ifs at heq <;> first | exact absurd heq (by decide) | (constructor <;> linarith)

/-- **Volume lower bound for a Bohr set.** In a finite abelian group `G`, the closed Bohr set
`bohrSet Γ ρ` with frequency set `Γ` of rank `d = Γ.card` and radius `ρ`, where
`0 < ρ ≤ 1 / 2`, has size at least `(ρ / 2) ^ Γ.card * |G|`. Both cardinalities are
compared as real numbers.

Source: ATLAS, *Volume lower bound and doubling inequality for Bohr sets*, part (1)
(article `af_b60b9aa34bc350e18f97ba2b`), which states the closed-set lower bound `(ρ / 2) ^ d`.
The article cites T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press
(2006), https://doi.org/10.1017/cbo9780511755149 (§4.4, Definition 4.17 and Lemma 4.20,
pp. 166–167) (not read; unverified), which uses open Bohr sets, a normalized volume bound of
`ρ ^ d`, and a doubling factor of `4 ^ d` (compared to the closed-set ATLAS lower bound
`(ρ / 2) ^ d`), and J. Bourgain, *On triples in arithmetic progression*, §2,
https://doi.org/10.1007/s000390050105.
-/
public theorem bohrSet_ncard_lower_bound {G : Type*} [AddCommGroup G] [Finite G]
    (Γ : Finset (G →+ UnitAddCircle)) (ρ : ℝ) (hρ : 0 < ρ) (hρ_le : ρ ≤ 1 / 2) :
    (ρ / 2) ^ Γ.card * (Nat.card G : ℝ) ≤ ((bohrSet Γ ρ).ncard : ℝ) := by
  classical
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let m : ℕ := Nat.ceil (1 / ρ)
  have hm_ge : (1 : ℝ) / ρ ≤ (m : ℝ) := Nat.le_ceil (1 / ρ)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (one_div_pos.mpr hρ)
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_le : (m : ℝ) ≤ 2 / ρ := by
    have hlt : (m : ℝ) < 1 / ρ + 1 := Nat.ceil_lt_add_one (one_div_pos.mpr hρ).le
    have h1ρ : (1 : ℝ) ≤ 1 / ρ := one_le_one_div hρ (by linarith)
    linarith [show (2 : ℝ) / ρ = 1 / ρ + 1 / ρ from by ring]
  have hinv_le : (m : ℝ)⁻¹ ≤ ρ := by
    simpa only [one_div, inv_inv] using inv_anti₀ (one_div_pos.mpr hρ) hm_ge
  let coord (u : UnitAddCircle) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 u : ℝ)
  have hcoord_mem : ∀ u, 0 ≤ coord u ∧ coord u < 1 := fun u => by
    have h := (AddCircle.equivIco (1 : ℝ) 0 u).2
    simpa only [Set.mem_Ico, zero_add] using h
  have hcoord_coe : ∀ u, (coord u : UnitAddCircle) = u := fun u =>
    AddCircle.coe_equivIco
  let box (u : UnitAddCircle) : Fin m :=
    ⟨Nat.floor ((m : ℝ) * coord u),
      Nat.floor_lt (mul_nonneg hm_posR.le (hcoord_mem u).1) |>.mpr
        (by nlinarith [(hcoord_mem u).2])⟩
  let Φ : G → (Γ → Fin m) := fun x γ => box (γ.1 x)
  have hdiff : ∀ x ∈ (Set.univ : Set G), ∀ y ∈ (Set.univ : Set G),
      Φ x = Φ y → y - x ∈ bohrSet Γ ρ := by
    intro x _ y _ hxy γ hγ
    have hbx : (box (γ x)).1 = (box (γ y)).1 :=
      congrArg Fin.val (congrFun hxy ⟨γ, hγ⟩)
    set q : ℕ := Nat.floor ((m : ℝ) * coord (γ x))
    have hqx :
        (q : ℝ) ≤ (m : ℝ) * coord (γ x) ∧ (m : ℝ) * coord (γ x) < (q : ℝ) + 1 :=
      ⟨Nat.floor_le (mul_nonneg hm_posR.le (hcoord_mem (γ x)).1),
        Nat.lt_floor_add_one _⟩
    have hqy :
        (q : ℝ) ≤ (m : ℝ) * coord (γ y) ∧ (m : ℝ) * coord (γ y) < (q : ℝ) + 1 := by
      have hq' : q = Nat.floor ((m : ℝ) * coord (γ y)) := hbx
      rw [hq']
      exact ⟨Nat.floor_le (mul_nonneg hm_posR.le (hcoord_mem (γ y)).1),
        Nat.lt_floor_add_one _⟩
    have hm_diff : |(m : ℝ) * (coord (γ y) - coord (γ x))| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [hqx.1, hqx.2, hqy.1, hqy.2]
    have h_abs : |coord (γ y) - coord (γ x)| ≤ ρ := by
      have hmul : |coord (γ y) - coord (γ x)| * (m : ℝ) ≤ 1 := by
        rw [mul_comm, ← abs_of_pos hm_posR, ← abs_mul]
        exact hm_diff
      have hdiv : |coord (γ y) - coord (γ x)| ≤ (m : ℝ)⁻¹ := by
        simpa only [one_mul] using (le_mul_inv_iff₀ hm_posR).mpr hmul
      exact hdiv.trans hinv_le
    rw [map_sub, ← hcoord_coe (γ y), ← hcoord_coe (γ x)]
    exact norm_sub_unitAddCircle_le hρ_le h_abs
  have hncard := ncard_le_card_mul_bohrSet Γ Set.univ Φ
    (Finset.univ : Finset (Γ → Fin m)) (fun _ _ => Finset.mem_univ _) hdiff
  have hcard_fn : (Finset.univ : Finset (Γ → Fin m)).card = m ^ Γ.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [Set.ncard_univ, hcard_fn] at hncard
  have hncardR : (Nat.card G : ℝ) ≤ (m : ℝ) ^ Γ.card * ((bohrSet Γ ρ).ncard : ℝ) := by
    exact_mod_cast hncard
  calc (ρ / 2) ^ Γ.card * (Nat.card G : ℝ)
      ≤ (ρ / 2) ^ Γ.card * ((m : ℝ) ^ Γ.card * ((bohrSet Γ ρ).ncard : ℝ)) :=
          mul_le_mul_of_nonneg_left hncardR (by positivity)
    _ ≤ (ρ / 2) ^ Γ.card * ((2 / ρ) ^ Γ.card * ((bohrSet Γ ρ).ncard : ℝ)) := by
          gcongr
    _ = ((ρ / 2) * (2 / ρ)) ^ Γ.card * ((bohrSet Γ ρ).ncard : ℝ) := by
          rw [← mul_assoc, ← mul_pow]
    _ = ((bohrSet Γ ρ).ncard : ℝ) := by
          have h1 : (ρ / 2) * (2 / ρ) = 1 := by field_simp
          rw [h1, one_pow, one_mul]

private lemma bohrSet_ncard_double_le_of_le {G : Type*} [AddCommGroup G] [Finite G]
    (Γ : Finset (G →+ UnitAddCircle)) (ρ : ℝ) (hρ_le : ρ ≤ 1 / 2) :
    (bohrSet Γ (2 * ρ)).ncard ≤ 4 ^ Γ.card * (bohrSet Γ ρ).ncard := by
  classical
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let coord (u : UnitAddCircle) : ℝ :=
    (AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ)) u : ℝ)
  have hcoord_abs : ∀ u, |coord u| ≤ 1 / 2 := fun u => by
    have h := (AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ)) u).2
    rw [Set.mem_Ico] at h
    rw [abs_le]
    constructor <;> linarith
  have hcoord_coe : ∀ u, (coord u : UnitAddCircle) = u := fun u =>
    AddCircle.coe_equivIco
  have hcoord_norm : ∀ u, |coord u| = ‖u‖ := fun u => by
    have h := (@AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (coord u) one_ne_zero).mpr
      (by rw [abs_one]; exact hcoord_abs u)
    simpa only [hcoord_coe] using h.symm
  let Φ : G → (Γ → Fin 4) := fun x γ => unitBucket ρ (coord (γ.1 x))
  have hdiff : ∀ x ∈ bohrSet Γ (2 * ρ), ∀ y ∈ bohrSet Γ (2 * ρ),
      Φ x = Φ y → y - x ∈ bohrSet Γ ρ := by
    intro x hx y hy hxy γ hγ
    have hax : |coord (γ x)| ≤ 2 * ρ := (hcoord_norm (γ x)).trans_le (hx γ hγ)
    have hay : |coord (γ y)| ≤ 2 * ρ := (hcoord_norm (γ y)).trans_le (hy γ hγ)
    have hbk : unitBucket ρ (coord (γ y)) = unitBucket ρ (coord (γ x)) :=
      (congrFun hxy ⟨γ, hγ⟩).symm
    have h_abs : |coord (γ y) - coord (γ x)| ≤ ρ :=
      abs_sub_le_of_unitBucket_eq hay hax hbk
    rw [map_sub, ← hcoord_coe (γ y), ← hcoord_coe (γ x)]
    exact norm_sub_unitAddCircle_le hρ_le h_abs
  have hncard := ncard_le_card_mul_bohrSet Γ (bohrSet Γ (2 * ρ)) Φ
    (Finset.univ : Finset (Γ → Fin 4)) (fun _ _ => Finset.mem_univ _) hdiff
  have hcard_fn : (Finset.univ : Finset (Γ → Fin 4)).card = 4 ^ Γ.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rwa [hcard_fn] at hncard

/-- **Radius-doubling bound for a Bohr set.** In a finite abelian group, for a fixed
frequency set `Γ` of rank `d = Γ.card` and `0 < ρ ≤ 1 / 2`, doubling the radius enlarges the
closed Bohr set `bohrSet Γ ρ` by a factor of at most `4 ^ Γ.card`.

Unlike the sources, Lean does not need `0 < ρ`: when `ρ = 0`, both `bohrSet Γ (2 * ρ)` and
`bohrSet Γ ρ` equal the intersection of the character kernels `⋂ γ ∈ Γ, ker γ`
(for example, with the canonical nontrivial character on `ZMod 2`, both sets are `{0}`);
only when `ρ < 0` does the empty-versus-universal distinction (`∅` when `Γ.Nonempty` versus
`Set.univ` when `Γ = ∅`) occur. In all cases the bound holds from
`bohrSet_ncard_double_le_of_le`, and `_hρ` is retained to match the target signature.

Source: ATLAS, *Volume lower bound and doubling inequality for Bohr sets*, part (2)
(article `af_b60b9aa34bc350e18f97ba2b`), for closed Bohr sets (contrasting with the lower
bound `(ρ / 2) ^ d` in part (1)). The article cites T. Tao and V. H. Vu, *Additive
Combinatorics*, Cambridge University Press (2006), https://doi.org/10.1017/cbo9780511755149
(§4.4, Definition 4.17 and Lemma 4.20, pp. 166–167) (not read; unverified), which uses open
Bohr sets, a normalized volume bound of `ρ ^ d`, and a doubling factor of `4 ^ d`, and
J. Bourgain, *On triples in arithmetic progression*, §2,
https://doi.org/10.1007/s000390050105.
-/
public theorem bohrSet_ncard_double_le {G : Type*} [AddCommGroup G] [Finite G]
    (Γ : Finset (G →+ UnitAddCircle)) (ρ : ℝ) (_hρ : 0 < ρ) (hρ_le : ρ ≤ 1 / 2) :
    (bohrSet Γ (2 * ρ)).ncard ≤ 4 ^ Γ.card * (bohrSet Γ ρ).ncard :=
  bohrSet_ncard_double_le_of_le Γ ρ hρ_le

end MathlibExt.Combinatorics.BohrSet

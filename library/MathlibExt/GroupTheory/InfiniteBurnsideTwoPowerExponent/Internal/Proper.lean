/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.Realisations
import MathlibExt.GroupTheory.GroupGrowthGenerators
import Mathlib.Tactic

/-!
# Proper distances and canonical classes

For a full stage with `ESConst`, finite balls pass to the rescaled quotient. In an `EStage` with
`EConst` and finite balls, classes are virtually cyclic and `Realisations` implies canonicity.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside DihedralGroup
open MathlibExt.GroupTheory.BoundedBurnsideProblem (wd)

variable {G : Type} [Group G] {n : ℕ} {d : G → G → ℝ} {L Δ τ ρ : ℝ}

/-- Bounded sets for the distance on the group are finite. -/
def FiniteBalls (d : G → G → ℝ) : Prop := ∀ x R, {y | d x y ≤ R}.Finite

/-- The word distance on two free generators has finite balls. -/
theorem free_finiteBalls : FiniteBalls wd := by
  intro x R
  let P := Group.Generators.mk FreeGroup.of (FreeGroup.closure_range_of (Fin 2))
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hf : {g | P.wordLength g ≤ n}.Finite := Set.finite_coe_iff.mp (P.finite_wordLength_le n)
  refine (hf.image (x * ·)).subset fun y hy => ⟨x⁻¹ * y, ?_, mul_inv_cancel_left x y⟩
  change (P.wordLength (x⁻¹ * y) : ℝ) ≤ R at hy
  exact Nat.cast_le.mp (hy.trans hn)

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

private theorem cone_bound {E : Subgroup G} (hE : IsEClass d n L E)
    {a b : G} (ha : a ∈ cax n d E) (hb : b ∈ cax n d E) :
    ∃ k ∈ rel d n L, d a (k * b) ≤ n * (L + 50) + 200 := by
  have H := hS.lhyp
  obtain ⟨w, hw⟩ := (hS.canon _ hE).exists_classAxis hC.pos
  obtain ⟨j, h1, h2, -⟩ := hS.common_axis hC.toEConst hw.lox hw.comm (cax_subset_ax ha)
    (cax_subset_ax hb) 0
  obtain ⟨u, p, hu, hun, hEu⟩ := hE
  have huE : u ∈ E := hEu.symm ▸ mem_elemOf_self u
  have huinf := hS.toEStage.pow_ne_one_of_lox hC.τ_pos hun
  have hc := (((hw.comm _ huE huinf).symm).pow_left n).pow_right j
  have he : (u ^ n) ^ n ≠ 1 := by rw [← pow_mul]; exact huinf _ (Nat.mul_pos hC.pos hC.pos)
  obtain ⟨i, hi⟩ := h1.euclid H (by norm_num) h2 hc hC.τ_pos (hS.toEStage.lox_of_ne he a)
  have hrel : u ^ n ∈ rel d n L := Subgroup.subset_closure ⟨u, ⟨p, hu⟩, rfl⟩
  refine ⟨((u ^ n) ^ i)⁻¹, inv_mem (zpow_mem hrel _), ?_⟩
  have hlen := hS.disp_le_on_cax huE huinf hu ha
  have ub : ∀ m : ℕ, d a (u ^ m * a) ≤ m * (L + 50) := by
    intro m
    induction m with
    | zero => simp [H.hyp.self]
    | succ m ih =>
      have t := H.hyp.tri a (u ^ m * a) (u ^ m * (u * a))
      rw [H.inv] at t
      rw [pow_succ, mul_assoc]; push_cast; linarith
  rw [← H.inv ((u ^ n) ^ i), mul_inv_cancel_left]
  linarith [ub n, H.hyp.nonneg a (u ^ n * a)]

private theorem bound_along_chain {x z : G} {c : ℝ} (h : Chain d ρ (econes d n L) x z c) :
    ∃ k ∈ rel d n L, d x (k * z) ≤ c * (n * (L + 50) + 200) := by
  have H := hS.lhyp
  have hp : 1 ≤ 2 * ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  have hn : 1 ≤ (n : ℝ) * (L + 50) + 200 := by
    have hL := hC.L_ge
    linarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (by linarith : 0 ≤ L + 50)]
  induction h with
  | nil => exact ⟨1, one_mem _, by simp [H.hyp.self]⟩
  | @step y c z _ ih =>
    obtain ⟨k, hk, h⟩ := ih
    refine ⟨k, hk, ?_⟩
    have t := H.hyp.tri x (k * y) (k * z)
    rw [H.inv] at t
    linarith [mul_le_mul_of_nonneg_left hn (H.hyp.nonneg y z)]
  | @cone y z c _ hE hy hz _ ih =>
    obtain ⟨E, hE, rfl⟩ := hE
    obtain ⟨k, hk, h⟩ := ih
    obtain ⟨l, hl, hl'⟩ := hS.cone_bound hC hE (hS.cax_of_ax hC.pos hy) (hS.cax_of_ax hC.pos hz)
    refine ⟨k * l, mul_mem hk hl, ?_⟩
    have t := H.hyp.tri x (k * y) (k * (l * z))
    rw [H.inv] at t
    rw [mul_assoc]
    linarith [mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ (n : ℝ) * (L + 50) + 200)]

/-- The rescaled quotient of a stage with finite balls still has finite balls. -/
theorem finiteBalls_quotient [(rel d n L).Normal] {δ : G ⧸ rel d n L → G ⧸ rel d n L → ℝ}
    (he : ∀ x y : G, δ (QuotientGroup.mk x) (QuotientGroup.mk y) = edq d n L ρ x y / (10 * ρ))
    (h : FiniteBalls d) : FiniteBalls δ := by
  have hp : 0 < 10 * ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  have hM : 0 ≤ (n : ℝ) * (L + 50) + 200 := by have := hC.L_ge; positivity
  intro x R
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  apply ((h x ((R * (10 * ρ) + 2) * (n * (L + 50) + 200))).image
    (QuotientGroup.mk' (rel d n L))).subset
  intro y hy
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  change δ (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ R at hy
  rw [he, div_le_iff₀ hp] at hy
  obtain ⟨k, hk, hk'⟩ := eexists_lift (d := d) (n := n) (L := L) (ρ := ρ) x y one_pos
  obtain ⟨c, hc, hc'⟩ := exists_lt_of_csInf_lt (s := {c | Chain d ρ (econes d n L) x (k * y) c})
    ⟨_, .single x _⟩ (show sInf _ < edc d n L ρ x (k * y) + 1 by unfold edc df; linarith)
  obtain ⟨l, hl, hl'⟩ := hS.bound_along_chain hC hc
  refine ⟨l * (k * y), hl'.trans (mul_le_mul_of_nonneg_right (by linarith) hM), ?_⟩
  rw [← mul_assoc, map_mul, show QuotientGroup.mk' (rel d n L) (l * k) = 1 from
    (QuotientGroup.eq_one_iff _).2 (mul_mem hl hk), one_mul]; rfl

end EStageFull

/-- A class in a stage with finite balls is virtually cyclic. -/
private theorem EStage.virtuallyCyclic (hS : EStage n L Δ τ d) (hC : EConst n L Δ τ)
    (hb : FiniteBalls d) {E : Subgroup G} (hE : IsEClass d n L E) : Group.IsVirtuallyCyclic E := by
  obtain ⟨h, q, hq, hh, he⟩ := hE
  have H := hS.lhyp
  have hmem : h ∈ E := he.symm ▸ mem_elemOf_self h
  obtain ⟨i, p, hp, -⟩ := hS.exists_axis_pt hC hh (hq.trans (by linarith [hC.L_ge]))
  obtain ⟨J, hJ⟩ := hp.pow_onAx H ((Commute.refl h).pow_right i) hC.τ_pos
    (hS.lox_of_ne hh p) 0
  let u : E := ⟨h, hmem⟩
  let K := Subgroup.zpowers u
  refine ⟨⟨K, inferInstance, Subgroup.finiteIndex_iff_finite_quotient.mpr ?_⟩⟩
  let R := d p (h * p) / 2 + (164 + 10)
  let A : Set E := {g | d p ((g : G) * p) ≤ R}
  have hA : A.Finite := (hb p R).preimage (f := fun g : E => (g : G) * p)
    (fun _ _ _ _ e => Subtype.ext (mul_right_cancel e))
  apply Set.finite_univ_iff.mp
  apply (hA.image (fun g : E => (QuotientGroup.mk g : E ⧸ K))).subset
  intro z _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  have hg : (g : G)⁻¹ ∈ elemOf h := he ▸ E.inv_mem g.2
  obtain ⟨m, hm, hsign⟩ := hg
  have hax := (hJ (m * J) (Nat.le_mul_of_pos_left J hm)).1
  have hax' : OnAx d 164 (h ^ (m * J)) ((g : G)⁻¹ * p) := by
    apply OnAx.normalize H hax
    rw [pow_mul, ← conj_pow]
    rcases hsign with hsign | hsign
    · left; rw [hsign]
    · right; rw [hsign, inv_pow]
  obtain ⟨l, hl⟩ := hax.euclid H (by norm_num) hax' ((Commute.refl h).pow_right _) hC.τ_pos
    (hS.lox_of_ne hh p)
  refine ⟨g * u ^ l, ?_, ?_⟩
  · change d p ((↑(g * u ^ l) : G) * p) ≤ R
    rw [← H.inv (g : G)] at hl
    rw [mul_inv_cancel_left, H.hyp.symm] at hl
    rw [Subgroup.coe_mul, Subgroup.coe_zpow, mul_assoc]
    exact hl
  · apply QuotientGroup.eq.mpr
    change (g * u ^ l)⁻¹ * g ∈ Subgroup.zpowers u
    rw [mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem (Subgroup.zpow_mem_zpowers _ _)

private theorem gen_by_kernel {E : Subgroup G} (θ : E →* DihedralGroup 0) {t : E}
    (ht : θ t = r 1) (K : Subgroup E) (hK : θ.ker ≤ K) (htK : t ∈ K)
    (href : ∀ a : E, ∀ i, θ a = sr i → ∃ b ∈ K, ∃ j, θ b = sr j) : K = ⊤ := by
  have rot : ∀ a : E, ∀ i, θ a = r i → a ∈ K := by
    intro a i hi
    let k := zint i
    have he : θ (t ^ k) = r i := by
      rw [map_zpow, ht, r_one_zpow]; exact congrArg r (ZMod.intCast_zmod_cast i)
    have h : a * (t ^ k)⁻¹ ∈ θ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hi, he, mul_inv_cancel]
    simpa using K.mul_mem (hK h) (K.zpow_mem htK k)
  apply top_unique
  intro a _
  rcases e : θ a with i | i
  · exact rot a i e
  obtain ⟨b, hb, j, hj⟩ := href a i e
  have h : a * b ∈ K := rot (a * b) (j - i) (by rw [map_mul, e, hj, sr_mul_sr])
  exact (Subgroup.mul_mem_cancel_right K hb).mp h

/-- Realisations imply canonicity for infinite virtually cyclic subgroups. -/
private theorem Realisations.canonical (hM : Realisations n G) {E : Subgroup G}
    [Group.IsVirtuallyCyclic E]
    [Infinite E] : IsCanonical n E := by
  obtain ⟨θ, hfin, t, ht⟩ := exists_dihedral_hom_of_isVirtuallyCyclic E
  let F := θ.ker.map E.subtype
  have hf : Finite F := (hfin.image E.subtype).to_subtype
  have hact : ∀ a : E, Preserves F (a : G) := by
    rintro a _ ⟨b, hb, rfl⟩
    exact ⟨_, θ.normal_ker.conj_mem b hb a, rfl⟩
  refine ⟨θ, ⟨t, ht⟩, ?_⟩
  by_cases hs : ∃ s : E, ∃ i, θ s = sr i
  · obtain ⟨s, i, hi⟩ := hs
    let b := s * t
    have hb : θ b = sr (i + 1) := by rw [show b = s * t from rfl, map_mul, hi, ht, sr_mul_r]
    have h₂ : θ (s * s) = 1 := by rw [map_mul, hi, sr_mul_self]
    have h₂' : θ (b * b) = 1 := by rw [map_mul, hb, sr_mul_self]
    have h₃ : θ s * θ b = r 1 := by rw [hi, hb, sr_mul_sr, add_sub_cancel_left]
    have hinf : ¬ IsOfFinOrder (θ s * θ b) := by
      rw [h₃, ← orderOf_eq_zero_iff, orderOf_r_one]
    have hd := hM.dih F hf s b (hact s) (hact b) ⟨s * s, h₂, rfl⟩ ⟨b * b, h₂', rfl⟩
    refine exists_canonical_of_realisesDih θ ?_ h₂ h₂' hinf hd
    let K := Subgroup.closure ((θ.ker : Set E) ∪ {s, b})
    have hs : s ∈ K := Subgroup.subset_closure (.inr (.inl rfl))
    have hb' : b ∈ K := Subgroup.subset_closure (.inr (.inr rfl))
    exact gen_by_kernel θ ht K (fun _ h => Subgroup.subset_closure (.inl h))
      (by simpa [b] using K.mul_mem (K.inv_mem hs) hb') (fun _ _ _ => ⟨s, hs, i, hi⟩)
  · have hinf : ¬ IsOfFinOrder (θ t) := by rw [ht, ← orderOf_eq_zero_iff, orderOf_r_one]
    refine exists_canonical_of_realisesCyc θ ?_ hinf (hM.cyc F hf t (hact t))
    exact gen_by_kernel θ ht _ (fun _ h => Subgroup.subset_closure (.inl h))
      (Subgroup.subset_closure (.inr rfl)) (fun a i ha => (hs ⟨a, i, ha⟩).elim)

/-- A stage with finite balls and compatible finite-subgroup realisations has canonical classes. -/
theorem EStage.canonical (hS : EStage n L Δ τ d) (hC : EConst n L Δ τ)
    (hb : FiniteBalls d) (hM : Realisations n G) {E : Subgroup G} (hE : IsEClass d n L E) :
    IsCanonical n E := by
  have := hS.virtuallyCyclic hC hb hE
  obtain ⟨g, p, -, hg, he⟩ := hE
  have hgE : g ∈ E := he.symm ▸ mem_elemOf_self g
  have hinf : Infinite (Subgroup.zpowers g) := infinite_zpowers.mpr fun hf => by
    obtain ⟨m, hm, hh⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
    exact hS.pow_ne_one_of_lox hC.τ_pos hg m hm hh
  have : Infinite E := Infinite.of_injective _
    (Subgroup.inclusion_injective (Subgroup.zpowers_le.mpr hgE))
  exact hM.canonical

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

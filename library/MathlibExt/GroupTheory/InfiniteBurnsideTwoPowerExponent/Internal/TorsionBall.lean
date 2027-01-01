/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.Separated
import Mathlib.Tactic

/-!
# Finite subgroups of small torsion motions

For each pair at distance at least `Δ`, `TorsionBall` places the elements with `c ^ n = 1` moving
both points by at most `L` in one finite subgroup. For a full stage with `EScale` and finite
balls, this property passes to the rescaled quotient satisfying `EStage`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside
open MathlibExt.GroupTheory.BoundedBurnsideProblem (wd)

variable {G : Type} [Group G] {n : ℕ} {d : G → G → ℝ} {L Δ τ ρ : ℝ}

/-- The elements whose conjugates by `h ^ j`, `|j| ≤ k`, all lie in `S`. -/
def conjInter (S : Subgroup G) (h : G) (k : ℕ) : Subgroup G where
  carrier := {y | ∀ j : ℤ, |j| ≤ k → h ^ j * y * (h ^ j)⁻¹ ∈ S}
  one_mem' := fun j _ => by simp
  mul_mem' := fun {a b} ha hb j hj => by
    have e : h ^ j * (a * b) * (h ^ j)⁻¹ = (h ^ j * a * (h ^ j)⁻¹) * (h ^ j * b * (h ^ j)⁻¹) := by
      group
    rw [e]
    exact S.mul_mem (ha j hj) (hb j hj)
  inv_mem' := fun {a} ha j hj => by
    have e : h ^ j * a⁻¹ * (h ^ j)⁻¹ = (h ^ j * a * (h ^ j)⁻¹)⁻¹ := by group
    rw [e]
    exact S.inv_mem (ha j hj)

/-- A symmetric intersection of conjugates lies in the original subgroup. -/
theorem conjInter_le (S : Subgroup G) (h : G) (k : ℕ) : conjInter S h k ≤ S := fun y hy => by
  simpa using hy 0 (by simp)

/-- For two points at distance at least `Δ`, the elements `c` with `c ^ n = 1` moving both
points by at most `L` lie in one finite subgroup. -/
def TorsionBall (d : G → G → ℝ) (n : ℕ) (L Δ : ℝ) : Prop :=
  ∀ x y, Δ ≤ d x y → ∃ F : Subgroup G, Finite F ∧
    ∀ c, c ^ n = 1 → d x (c * x) ≤ L → d y (c * y) ≤ L → c ∈ F

/-- If the conjugates of `c` by `h ^ j` for `|j| ≤ k` lie in one finite subgroup, then
`c ∈ elemOf h`. -/
def WeakChain (G : Type) [Group G] (k : ℕ) : Prop :=
  ∀ S : Subgroup G, Finite S → ∀ h c : G, c ∈ conjInter S h k → c ∈ elemOf h

/-- The free group on two generators satisfies `TorsionBall` for every `n > 0`. -/
theorem free_torsionBall (hn : 0 < n) : TorsionBall wd n L Δ := by
  intro x y _
  refine ⟨⊥, inferInstance, ?_⟩
  intro c hc _ _
  exact Subgroup.mem_bot.mpr (pow_left_injective hn.ne' (by simpa using hc))

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : EScale n L Δ τ ρ) [(rel d n L).Normal]

local notation "π" => QuotientGroup.mk' (rel d n L)
local notation "B" => G ⧸ rel d n L

include hS hC

private theorem torsionBall_window (hb : TorsionBall d n L Δ)
    (hfin : ∀ E, IsEClass d n L E → Finite (E.map π)) {x y : G}
    (hn : ENrm d n L x y) (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    (hR : edq d n L ρ x y + 1 ≤ 50 * Δ * ρ) (hl : 9 * Δ * ρ ≤ edq d n L ρ x y) :
    ∃ F : Subgroup B, Finite F ∧
      ∀ g, g ^ n ∈ rel d n L → EMoves d n L ρ (200 * L * ρ) x y g → π g ∈ F := by
  have hρ := hC.rho_ge
  have hp := hC.prod
  have hρ0 : 0 ≤ ρ := by linarith
  have hΔ := mul_le_mul_of_nonneg_right hC.large hρ0
  have free : ∀ a b, d x a + d a y ≤ d x y + 1 → d x b + d b y ≤ d x y + 1 →
      Δ * ρ - 10 ≤ d a b → EConeFree d n L ρ a b → ∃ F : Subgroup B, Finite F ∧
      ∀ g, g ^ n ∈ rel d n L → EMoves d n L ρ (200 * L * ρ) x y g → π g ∈ F := by
    intro a b ha hb' hd hf
    obtain ⟨v, w, hvw, -, -, h⟩ := hS.torsion_window hC.toESConst hf
      (by linarith : 0 ≤ 300 * L * ρ) (by linarith) (by linarith [hC.long])
    obtain ⟨K, hK, hk⟩ := hb v w (by linarith [hC.ρ_ge])
    have hsur := (π).subgroupMap_surjective K
    refine ⟨K.map π, Finite.of_surjective ((π).subgroupMap K) hsur, ?_⟩
    intro g hg hm
    obtain ⟨l, hl, e, e1, e2⟩ := h g hg (hS.window_key hC hmin ha hm)
      (hS.window_key hC hmin hb' hm)
    exact ⟨_, hk (l * g) e e1 e2, by rw [map_mul, show π l = 1 from
      (QuotientGroup.eq_one_iff _).2 hl, one_mul]⟩
  have window := hS.windowM hC hn (mul_le_mul_of_nonneg_right hC.Δ_ge hρ0) hmin hR hl
  rcases window (2 * Δ * ρ) le_rfl (by linarith) with
    ⟨a, b, ha, hb', hd, hf⟩ | ⟨E, hE, -, he⟩
  · exact free a b ha hb' hd hf
  rcases window (6 * Δ * ρ) (by linarith) le_rfl with
    ⟨a, b, ha, hb', hd, hf⟩ | ⟨F, hF, hF', -⟩
  · exact free a b ha hb' hd hf
  have hd : 5000 * L * ρ ≤ |ecoord ρ x E - ecoord ρ x F| := le_abs.mpr (.inr (by linarith))
  refine ⟨E.1.map π, hfin _ E.2, ?_⟩
  intro g hg hm
  obtain ⟨l, hl, hle⟩ := hS.mem_of_fixes hC.toESConst
    (hS.fixed_torsion hC.toESConst hmin hE hF hd hm hg)
  exact ⟨_, hle, by rw [map_mul, show π l = 1 from (QuotientGroup.eq_one_iff _).2 hl, one_mul]⟩

/-- For a full stage with `EScale` and finite balls, `TorsionBall` passes to the rescaled quotient
satisfying `EStage`. -/
theorem torsionBall_quotient {δ : B → B → ℝ} (hδ : EStage n L Δ τ δ)
    (he : ∀ x y : G, δ (π x) (π y) = edq d n L ρ x y / (10 * ρ)) (hproper : FiniteBalls d)
    (hb : TorsionBall d n L Δ) : TorsionBall δ n L Δ := by
  have H := hS.lhyp
  have hρ := hC.rho_ge
  have hp := hC.prod
  have hρ0 : 0 ≤ ρ := by linarith
  have hp10 : 0 < 10 * ρ := by linarith
  have hΔ1 : 10000 ≤ Δ := by linarith [hC.Δ_ge, hC.L_ge]
  have hΔρ : 10000 * ρ ≤ Δ * ρ := by nlinarith
  intro x' y' hxy
  obtain ⟨x, rfl⟩ := (show Function.Surjective π from QuotientGroup.mk_surjective) x'
  obtain ⟨m, hm, hmid⟩ := hδ.geo (π x) y' Δ (by linarith) hxy
  obtain ⟨m, rfl⟩ := (show Function.Surjective π from QuotientGroup.mk_surjective) m
  obtain ⟨k, hk, hk1, hk2⟩ := hS.exists_nrm hC.toESConst x m
  rw [abs_le, he, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp10, div_le_iff₀ hp10] at hm
  have hxz := edq_rel_right (n := n) (L := L) H hρ0 hk x m
  have hfin := fun E hE => hS.finite_class_image hC.toESConst he hproper (E := E) hE
  obtain ⟨F, hF, h⟩ := hS.torsionBall_window hC hb hfin hk2 (by rw [hxz]; exact hk1)
    (by rw [hxz]; linarith) (by rw [hxz]; linarith)
  refine ⟨F, hF, ?_⟩
  intro g' hg hx hy
  obtain ⟨g, rfl⟩ := (show Function.Surjective π from QuotientGroup.mk_surjective) g'
  have h1 := hδ.lhyp.hyp.convex hx hy (hδ.lhyp.inv (π g) (π x) (π m))
    (hδ.lhyp.inv (π g) y' (π m)) hmid
  have h2 : δ (π (k * m)) (π g * π (k * m)) ≤ L + 1 + 2 := by
    rw [map_mul, show π k = 1 from (QuotientGroup.eq_one_iff _).2 hk, one_mul]; exact h1
  rw [← map_mul, he, div_le_iff₀ hp10] at hx h2
  exact h g ((QuotientGroup.eq_one_iff _).mp (show π (g ^ n) = 1 by rw [map_pow, hg]))
    ⟨by linarith, by linarith⟩

end EStageFull

/-- Assume `TorsionBall d n L Δ` and `WeakChain G k` with `k ≤ 480`. If `c ^ n = 1`, `h ^ n ≠ 1`,
`c` moves `x` and `y` by at most `50`, `h` moves them by at most `T`, and `1000 * T + Δ ≤ d x y`,
then `c ∈ elemOf h`. -/
theorem EStageFull.axl_of_chain (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ)
    (hb : TorsionBall d n L Δ) {k : ℕ} (hk : k ≤ 480) (hc : WeakChain G k)
    (h c x y : G) (T : ℝ) (hh : h ^ n ≠ 1) (hcn : c ^ n = 1) (hx : d x (c * x) ≤ 50)
    (hy : d y (c * y) ≤ 50) (hx' : d x (h * x) ≤ T) (hy' : d y (h * y) ≤ T)
    (hd : 1000 * T + Δ ≤ d x y) : c ∈ elemOf h := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have ht := (H.hyp.nonneg _ _).trans hx'
  by_cases small : T ≤ 10 * L
  · exact hS.overlapE c h x y (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) hh
  push Not at small
  obtain ⟨v, hv, hv'⟩ := hS.geo x y (490 * T) (by linarith) (by linarith)
  obtain ⟨w, hw, hw'⟩ := hS.geo x y (d x y - 490 * T) (by linarith) (by linarith)
  rw [abs_le] at hv hw
  obtain ⟨F, hF, hmem⟩ := hb v w (by linarith [H.hyp.tri x v w])
  apply hc F hF h
  intro j hj
  have bnd : ∀ a : G, d a (h * a) ≤ T → d a ((h ^ j)⁻¹ * a) ≤ 480 * T := by
    intro a ha
    have bound : ∀ m : ℕ, d a (h ^ m * a) ≤ m * T := by
      intro m
      induction m with
      | zero => simp [H.hyp.self]
      | succ m ih =>
        have t := H.hyp.tri a (h ^ m * a) (h ^ m * (h * a))
        rw [H.inv] at t
        rw [pow_succ, mul_assoc]; push_cast; linarith
    have hj' : (j.natAbs : ℤ) ≤ k := by rwa [Int.natCast_natAbs]
    have h₀ : (j.natAbs : ℝ) ≤ 480 := by exact_mod_cast (show j.natAbs ≤ 480 by omega)
    have h₁ := (bound j.natAbs).trans (mul_le_mul_of_nonneg_right h₀ ht)
    rcases le_total 0 j with hpos | hneg
    · have e : h ^ j = h ^ j.natAbs := by
        rw [← zpow_natCast, Int.natCast_natAbs, abs_of_nonneg hpos]
      rw [e, ← H.inv (h ^ j.natAbs), mul_inv_cancel_left, H.hyp.symm]; exact h₁
    · rw [← zpow_neg, show -j = (j.natAbs : ℤ) by omega, zpow_natCast]; exact h₁
  have inner : ∀ m, d x m + d m y ≤ d x y + 1 → 480 * T + 10 ≤ d x m →
      480 * T + 10 ≤ d m y → d m (h ^ j * c * (h ^ j)⁻¹ * m) ≤ L := by
    intro m hm he he'
    let a := (h ^ j)⁻¹
    have h1 := H.hyp.middle (bnd x hx') (bnd y hy') (v := a * m) (e := 1)
      (by simpa only [a, H.inv] using hm) (by rw [show a = _ from rfl, H.inv]; linarith)
      (by rw [show a = _ from rfl, H.inv]; linarith)
    have h2 := H.hyp.convex hx hy (H.inv c x (a * m)) (H.inv c y (a * m)) (e := 5) (by linarith)
    rw [← H.inv a m, show a * (h ^ j * c * (h ^ j)⁻¹ * m) = c * (a * m) by dsimp [a]; group]
    linarith
  apply hmem
  · rw [conj_pow, hcn, mul_one, mul_inv_cancel]
  · exact inner v hv' (by linarith) (by linarith [H.hyp.tri x v y])
  · exact inner w hw' (by linarith) (by linarith [H.hyp.tri x w y])

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

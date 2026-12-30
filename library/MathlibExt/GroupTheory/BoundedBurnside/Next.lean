/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Windows
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# The quotient stage
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

namespace Stage

variable (hS : Stage n L Δ τ d) (hC : SConst n L Δ τ ρ)
include hS hC

theorem split_chain {x z : Γ} {c t : ℝ} (hc : Chain d ρ {E | IsClass d n L E} x z c)
    (ht : 0 ≤ t) (htc : t ≤ c) : ∃ m, dc d n L ρ x m ≤ t + 1 ∧
    dc d n L ρ m z ≤ c - t + 2 * ρ + 2 := by
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  induction hc with
  | nil =>
    refine ⟨x, ?_, ?_⟩ <;> unfold dc <;> rw [df_self H hρ] <;> linarith
  | @step y c z hc ih =>
    by_cases h : t ≤ c
    · obtain ⟨m, h1, h2⟩ := ih h
      refine ⟨m, h1, ?_⟩
      linarith [dc_tri (n := n) (L := L) H hρ m y z,
        df_le (C := {E | IsClass d n L E}) H hρ y z]
    obtain ⟨m, h1, h2⟩ := hS.geo y z (t - c) (by linarith) (by linarith)
    rw [abs_le] at h1
    refine ⟨m, ?_, ?_⟩
    · linarith [df_le_of_chain H hρ hc, dc_tri (n := n) (L := L) H hρ x y m,
        df_le (C := {E | IsClass d n L E}) H hρ y m]
    · linarith [df_le (C := {E | IsClass d n L E}) H hρ m z]
  | @cone y z c E hE hy hz hc ih =>
    have h1 := df_le_cone (C := {E | IsClass d n L E}) H hρ hE hy hz
    by_cases h : t ≤ c
    · obtain ⟨m, h2, h3⟩ := ih h
      exact ⟨m, h2, by linarith [dc_tri (n := n) (L := L) H hρ m y z]⟩
    exact ⟨y, by linarith [df_le_of_chain H hρ hc], by linarith⟩

theorem dq_geo {x y : Γ} {t : ℝ} (ht : 0 ≤ t) (hty : t ≤ dq d n L ρ x y) :
    ∃ m, |dq d n L ρ x m - t| ≤ 3 * ρ ∧
      dq d n L ρ x m + dq d n L ρ m y ≤ dq d n L ρ x y + 3 * ρ := by
  have H := hS.lhyp
  have hρ1 : 10 ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  have hρ : 0 ≤ ρ := by linarith
  obtain ⟨k, hk, h1⟩ := exists_lift (d := d) (n := n) (L := L) (ρ := ρ) x y one_pos
  obtain ⟨c, hc, h2⟩ := exists_lt_of_csInf_lt
    (s := {c | Chain d ρ {E | IsClass d n L E} x (k * y) c}) ⟨_, .single x _⟩
    (show sInf _ < dc d n L ρ x (k * y) + 1 by unfold dc df; linarith)
  obtain ⟨m, h3, h4⟩ := hS.split_chain hC hc ht
    (hty.trans ((dq_le H hρ hk).trans (df_le_of_chain H hρ hc)))
  have h5 := dq_le_dc (n := n) (L := L) H hρ x m
  have h6 := dq_le (x := m) (z := y) H hρ hk
  have h7 := dq_tri (n := n) (L := L) H hρ x m y
  refine ⟨m, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · linarith

end Stage

namespace Stage

variable (hS : Stage n L Δ τ d) (hC : Scale n L Δ τ ρ)
include hS hC

theorem dq_rigidity {x y : Γ} (hxy : Δ * (10 * ρ) ≤ dq d n L ρ x y) :
    let small := fun g => dq d n L ρ x (g * x) ≤ 10 * L * (10 * ρ) ∧
      dq d n L ρ y (g * y) ≤ 10 * L * (10 * ρ)
    (∀ g h, small g → small h → ∃ k ∈ rel d n L, g * h = k * (h * g)) ∧
    (∀ u, small u → u ^ n ∈ rel d n L → u ∈ rel d n L) := by
  have C := hC.toSConst
  have H := hS.lhyp
  have hρ := C.rho_ge
  have hp := C.prod
  have hρ0 : 0 ≤ ρ := by linarith
  have hΔ := mul_le_mul_of_nonneg_right hC.large hρ0
  obtain ⟨z, h1, h2⟩ := hS.dq_geo C (x := x) (y := y) (t := Δ * (10 * ρ)) (by linarith) hxy
  rw [abs_le] at h1
  obtain ⟨k, hk, h3, hn⟩ := hS.exists_nrm C x z
  have e := dq_rel_right H hρ0 hk x z
  have hr := hS.rigid_of_nrm hC hn (by linarith) (by linarith) (by linarith)
  have key : ∀ g, dq d n L ρ x (g * x) ≤ 10 * L * (10 * ρ) ∧
      dq d n L ρ y (g * y) ≤ 10 * L * (10 * ρ) → Moves d n L ρ (200 * L * ρ) x (k * z) g := by
    intro g hg
    have h4 := (hS.dq_hyp C).convex hg.1 hg.2 (dq_mul H hρ0 g x (k * z))
      (dq_mul H hρ0 g y (k * z)) (e := 3 * ρ) (by rw [e, dq_rel_left H hρ0 hk]; exact h2)
    exact ⟨by linarith [hg.1], by linarith⟩
  exact ⟨fun g h hg hh => hr.1 g h (key g hg) (key h hh), fun u hu => hr.2 u (key u hu)⟩

omit hC in
theorem descends (hρ : 0 ≤ ρ) [hN : (rel d n L).Normal] :
    ∃ δ : Γ ⧸ rel d n L → Γ ⧸ rel d n L → ℝ,
      ∀ x y : Γ, δ (QuotientGroup.mk x) (QuotientGroup.mk y) = dq d n L ρ x y / (10 * ρ) := by
  have H := hS.lhyp
  let f := QuotientGroup.mk' (rel d n L)
  have hs : Function.Surjective f := QuotientGroup.mk_surjective
  let s := Function.surjInv hs
  have he : ∀ x, s (f x) * x⁻¹ ∈ rel d n L := by
    intro x
    apply (QuotientGroup.eq_one_iff _).1
    change f (s (f x) * x⁻¹) = 1
    rw [map_mul, map_inv, show f (s (f x)) = f x from Function.surjInv_eq hs _, mul_inv_cancel]
  refine ⟨fun x y => dq d n L ρ (s x) (s y) / (10 * ρ), fun x y => ?_⟩
  have a := dq_rel_left H hρ (he x) x (s (f y))
  have b := dq_rel_right H hρ (he y) x y
  rw [inv_mul_cancel_right] at a b
  exact congrArg (· / (10 * ρ)) (a.trans b)

/-- Given a stage with parameters satisfying `Scale n L Δ τ ρ`, quotienting by the normal
subgroup `rel d n L` gives another stage. Its pseudometric is the quotient distance `dq`
divided by `10 * ρ`, and the quotient map contracts distances by at least a factor of two. -/
theorem next_stage_eq [hN : (rel d n L).Normal] :
    ∃ δ : Γ ⧸ rel d n L → Γ ⧸ rel d n L → ℝ, Stage n L Δ τ δ ∧
      (∀ x y : Γ, δ (QuotientGroup.mk x) (QuotientGroup.mk y) = dq d n L ρ x y / (10 * ρ)) ∧
      ∀ x y : Γ, δ (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ d x y / 2 := by
  have H := hS.lhyp
  have hρ1 : 10 ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  have hρ : 0 ≤ ρ := by linarith
  have hp : 0 < 10 * ρ := by linarith
  have hQ := hS.dq_hyp hC.toSConst
  obtain ⟨δ, hδ⟩ := hS.descends (n := n) (L := L) hρ
  let f := QuotientGroup.mk' (rel d n L)
  have hf : Function.Surjective f := QuotientGroup.mk_surjective
  have he : ∀ x y, δ (f x) (f y) = dq d n L ρ x y / (10 * ρ) := hδ
  have hle : ∀ x y, δ (f x) (f y) ≤ d x y / 2 := by
    intro x y
    rw [he]
    exact (div_le_div_of_nonneg_right ((dq_le_dc H hρ x y).trans (df_le H hρ x y)) hp.le).trans
      (div_le_div_of_nonneg_left (H.hyp.nonneg x y) (by norm_num) (by linarith))
  refine ⟨δ, ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, he, hle⟩
  · rintro x; obtain ⟨x, rfl⟩ := hf x; rw [he, hQ.self, zero_div]
  · intro x y; obtain ⟨x, rfl⟩ := hf x; obtain ⟨y, rfl⟩ := hf y; rw [he, he, hQ.symm]
  · intro x y z; obtain ⟨x, rfl⟩ := hf x; obtain ⟨y, rfl⟩ := hf y; obtain ⟨z, rfl⟩ := hf z
    rw [he, he, he, ← add_div]; exact div_le_div_of_nonneg_right (hQ.tri _ _ _) hp.le
  · intro a b c e
    obtain ⟨a, rfl⟩ := hf a; obtain ⟨b, rfl⟩ := hf b
    obtain ⟨c, rfl⟩ := hf c; obtain ⟨e, rfl⟩ := hf e
    simp only [he, ← add_div, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    rcases hQ.four a b c e with h | h
    · left; linarith
    · right; linarith
  · intro g x y
    obtain ⟨g, rfl⟩ := hf g; obtain ⟨x, rfl⟩ := hf x; obtain ⟨y, rfl⟩ := hf y
    rw [← map_mul, ← map_mul, he, he, dq_mul H hρ]
  · intro x y t ht hty
    obtain ⟨x, rfl⟩ := hf x; obtain ⟨y, rfl⟩ := hf y
    rw [he, le_div_iff₀ hp] at hty
    obtain ⟨m, a, b⟩ := hS.dq_geo hC.toSConst (mul_nonneg ht hp.le) hty
    refine ⟨f m, ?_, ?_⟩
    · rw [he, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp, div_le_iff₀ hp]
      rw [abs_le] at a
      constructor <;> linarith
    · rw [he, he, he, ← add_div, div_add_one hp.ne']
      exact div_le_div_of_nonneg_right (by linarith) hp.le
  · intro R
    obtain ⟨g, hg⟩ := hS.dq_unbounded hC.toSConst (R * (10 * ρ))
    refine ⟨f g, ?_⟩
    rw [← map_one f, he, lt_div_iff₀ hp]; exact hg
  · obtain ⟨a, b, ha, hb, hc⟩ := hS.exists_commutator hC.toSConst
    refine ⟨f a, f b, ?_, ?_, fun h => hc ?_⟩
    · rw [← map_one f]; linarith [hle 1 a]
    · rw [← map_one f]; linarith [hle 1 b]
    · apply (QuotientGroup.eq_one_iff _).1
      change f (a * b * a⁻¹ * b⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, h.eq]; group
  · intro h; obtain ⟨g, rfl⟩ := hf h
    rcases hS.lox_quotient hC.toSConst g with a | a
    · left; rw [← map_pow]; exact QuotientGroup.eq_one_iff _ |>.2 a
    right; intro q m; obtain ⟨q, rfl⟩ := hf q
    rw [← map_pow, ← map_mul, he, le_div_iff₀ hp]
    linarith [a q m, mul_le_mul_of_nonneg_right hC.small (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · intro g h x y
    obtain ⟨g, rfl⟩ := hf g; obtain ⟨h, rfl⟩ := hf h
    obtain ⟨x, rfl⟩ := hf x; obtain ⟨y, rfl⟩ := hf y
    simp only [← map_mul, he, div_le_iff₀ hp, le_div_iff₀ hp]
    intro gx gy hx hy hxy
    obtain ⟨k, hk, e⟩ := (hS.dq_rigidity hC hxy).1 g h ⟨gx, gy⟩ ⟨hx, hy⟩
    change f g * f h = f h * f g
    rw [← map_mul, ← map_mul, e, map_mul, show f k = 1 from (QuotientGroup.eq_one_iff _).2 hk,
      one_mul]
  · intro u x y
    obtain ⟨u, rfl⟩ := hf u; obtain ⟨x, rfl⟩ := hf x; obtain ⟨y, rfl⟩ := hf y
    simp only [← map_pow, ← map_mul, he, div_le_iff₀ hp, le_div_iff₀ hp]
    intro hu hx hy hxy
    exact (QuotientGroup.eq_one_iff _).2 ((hS.dq_rigidity hC hxy).2 u ⟨hx, hy⟩
      ((QuotientGroup.eq_one_iff _).1 hu))

theorem next_stage [hN : (rel d n L).Normal] :
    ∃ δ : Γ ⧸ rel d n L → Γ ⧸ rel d n L → ℝ, Stage n L Δ τ δ ∧
      ∀ x y : Γ, δ (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ d x y / 2 := by
  obtain ⟨δ, hs, -, hl⟩ := hS.next_stage_eq hC
  exact ⟨δ, hs, hl⟩

end Stage

end MathlibExt.GroupTheory.BoundedBurnside

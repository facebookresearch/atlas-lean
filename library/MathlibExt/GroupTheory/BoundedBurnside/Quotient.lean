/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.ConeOff
import Mathlib.Tactic

/-!
# The quotient of the coned-off distance by the relators
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

-- All classes are coned off.
noncomputable abbrev dc (d : Γ → Γ → ℝ) (n : ℕ) (L ρ : ℝ) : Γ → Γ → ℝ :=
  df d ρ {E | IsClass d n L E}

-- Infimum of coned-off distances over the lifts of the second endpoint.
noncomputable def dq (d : Γ → Γ → ℝ) (n : ℕ) (L ρ : ℝ) (x z : Γ) : ℝ :=
  ⨅ k : rel d n L, dc d n L ρ x ((k : Γ) * z)

structure SConst (n : ℕ) (L Δ τ ρ : ℝ) : Prop extends Const n L Δ τ where
  ρ_ge : 10000 * Δ ≤ ρ
  T_ge : 1000 * ρ ≤ τ * n

section Basic

variable {δ : ℝ} (H : LHyp d δ) (hρ : 0 ≤ ρ)
include H hρ

theorem dc_mul (g x z : Γ) : dc d n L ρ (g * x) (g * z) = dc d n L ρ x z :=
  df_mul H hρ (fun g E (hE : IsClass d n L E) => hE.conjS H g) g x z

theorem dc_symm (x z : Γ) : dc d n L ρ x z = dc d n L ρ z x := df_symm H hρ x z

theorem dc_tri (x y z : Γ) : dc d n L ρ x z ≤ dc d n L ρ x y + dc d n L ρ y z :=
  df_tri H hρ x y z

theorem dq_le {x z k : Γ} (hk : k ∈ rel d n L) : dq d n L ρ x z ≤ dc d n L ρ x (k * z) :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact df_nonneg H hρ _ _⟩ (⟨k, hk⟩ : rel d n L)

theorem dq_le_dc (x z : Γ) : dq d n L ρ x z ≤ dc d n L ρ x z := by
  simpa using dq_le H hρ (x := x) (z := z) (one_mem (rel d n L))

theorem dq_nonneg (x z : Γ) : 0 ≤ dq d n L ρ x z := le_ciInf fun _ => df_nonneg H hρ _ _

omit H hρ in
theorem le_dq {x z : Γ} {b : ℝ} (h : ∀ k ∈ rel d n L, b ≤ dc d n L ρ x (k * z)) :
    b ≤ dq d n L ρ x z := le_ciInf fun k => h k k.2

omit H hρ in
theorem exists_lift (x z : Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ∈ rel d n L, dc d n L ρ x (k * z) < dq d n L ρ x z + ε := by
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (show dq d n L ρ x z < dq d n L ρ x z + ε by linarith)
  exact ⟨k, k.2, hk⟩

theorem dq_self (x : Γ) : dq d n L ρ x x = 0 :=
  le_antisymm ((dq_le_dc H hρ x x).trans (df_self H hρ x).le) (dq_nonneg H hρ x x)

theorem dq_symm (x z : Γ) : dq d n L ρ x z = dq d n L ρ z x := by
  have key : ∀ x z : Γ, dq d n L ρ x z ≤ dq d n L ρ z x := fun x z => le_dq fun k hk => by
    have e := dc_mul (n := n) (L := L) H hρ k⁻¹ z (k * x)
    rw [inv_mul_cancel_left, dc_symm H hρ] at e
    rw [← e]
    exact dq_le H hρ (inv_mem hk)
  exact le_antisymm (key x z) (key z x)

theorem dq_tri (x y z : Γ) : dq d n L ρ x z ≤ dq d n L ρ x y + dq d n L ρ y z := by
  have h1 : ∀ k ∈ rel d n L, dq d n L ρ x z - dc d n L ρ x (k * y) ≤ dq d n L ρ y z :=
    fun k hk => le_dq fun k' hk' => by
      have e := dc_mul (n := n) (L := L) H hρ k y (k' * z)
      have t := df_tri H hρ (C := {E | IsClass d n L E}) x (k * y) (k * (k' * z))
      have h := dq_le H hρ (x := x) (z := z) (mul_mem hk hk')
      rw [mul_assoc] at h
      linarith
  have h2 : dq d n L ρ x z - dq d n L ρ y z ≤ dq d n L ρ x y :=
    le_dq fun k hk => by linarith [h1 k hk]
  linarith

theorem dq_mul (g x z : Γ) : dq d n L ρ (g * x) (g * z) = dq d n L ρ x z := by
  have hN := rel_normal (n := n) (L := L) H
  have key : ∀ g x z : Γ, dq d n L ρ (g * x) (g * z) ≤ dq d n L ρ x z := fun g x z =>
    le_dq fun k hk => by
      have h := dq_le H hρ (x := g * x) (z := g * z) (hN.conj_mem k hk g)
      rwa [show g * k * g⁻¹ * (g * z) = g * (k * z) by group, dc_mul H hρ] at h
  refine le_antisymm (key g x z) ?_
  have := key g⁻¹ (g * x) (g * z)
  rwa [inv_mul_cancel_left, inv_mul_cancel_left] at this

theorem dq_rel_right {k : Γ} (hk : k ∈ rel d n L) (x z : Γ) :
    dq d n L ρ x (k * z) = dq d n L ρ x z := by
  have key : ∀ (k : Γ), k ∈ rel d n L → ∀ z, dq d n L ρ x (k * z) ≤ dq d n L ρ x z :=
    fun k hk z => le_dq fun k' hk' => by
      have h := dq_le H hρ (x := x) (z := k * z) (mul_mem hk' (inv_mem hk))
      rwa [mul_assoc, inv_mul_cancel_left] at h
  refine le_antisymm (key k hk z) ?_
  have := key k⁻¹ (inv_mem hk) (k * z)
  rwa [inv_mul_cancel_left] at this

theorem dq_rel_left {k : Γ} (hk : k ∈ rel d n L) (x z : Γ) :
    dq d n L ρ (k * x) z = dq d n L ρ x z := by
  rw [dq_symm H hρ, dq_rel_right H hρ hk, dq_symm H hρ]

end Basic

theorem rotE_conj {δ : ℝ} (H : LHyp d δ) {E : Subgroup Γ} {r : Γ} (hr : r ∈ rotE d n L E) (g : Γ) :
    g * r * g⁻¹ ∈ rotE d n L (conjS g E) := by
  induction hr using Subgroup.closure_induction with
  | mem r hr =>
    obtain ⟨h, hh, hs, rfl⟩ := hr
    refine Subgroup.subset_closure ⟨g * h * g⁻¹, ?_, hs.conj H g, by rw [conj_pow]⟩
    rw [mem_conjS]
    simpa [mul_assoc] using hh
  | one => simp
  | mul a b _ _ iha ihb =>
    have := mul_mem iha ihb
    rwa [show g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ by group] at this
  | inv a _ iha =>
    have := inv_mem iha
    rwa [show (g * a * g⁻¹)⁻¹ = g * a⁻¹ * g⁻¹ by group] at this

namespace Stage

variable (hS : Stage n L Δ τ d) (hC : SConst n L Δ τ ρ)
include hS hC

theorem le_rot {E : Subgroup Γ} (hE : IsClass d n L E) {r : Γ} (hr : r ∈ rotE d n L E)
    (hr1 : r ≠ 1) (p : Γ) : 1000 * ρ ≤ d p (r * p) :=
  hC.T_ge.trans (hS.le_dist_rotE hC.toConst hE hr hr1 p)

-- Closing a quadrilateral without increasing its side lengths.
theorem four_cycle (x₀ : Γ) {k : Γ} (hk : k ∈ rel d n L) : ∀ x₁ x₂ x₃ : Γ,
    ∃ k₁ ∈ rel d n L, ∃ k₂ ∈ rel d n L, ∃ k₃ ∈ rel d n L,
      dc d n L ρ x₀ (k₁ * x₁) ≤ dc d n L ρ x₀ x₁ ∧
      dc d n L ρ (k₁ * x₁) (k₂ * x₂) ≤ dc d n L ρ x₁ x₂ ∧
      dc d n L ρ (k₂ * x₂) (k₃ * x₃) ≤ dc d n L ρ x₂ x₃ ∧
      dc d n L ρ (k₃ * x₃) x₀ ≤ dc d n L ρ x₃ (k * x₀) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hT := hC.T_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  refine hS.relator_induction hC.toConst (by linarith) x₀ (P := fun k => ∀ x₁ x₂ x₃ : Γ,
    ∃ k₁ ∈ rel d n L, ∃ k₂ ∈ rel d n L, ∃ k₃ ∈ rel d n L,
      dc d n L ρ x₀ (k₁ * x₁) ≤ dc d n L ρ x₀ x₁ ∧
      dc d n L ρ (k₁ * x₁) (k₂ * x₂) ≤ dc d n L ρ x₁ x₂ ∧
      dc d n L ρ (k₂ * x₂) (k₃ * x₃) ≤ dc d n L ρ x₂ x₃ ∧
      dc d n L ρ (k₃ * x₃) x₀ ≤ dc d n L ρ x₃ (k * x₀)) ?_ ?_ hk
  · intro x₁ x₂ x₃
    exact ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by simp⟩
  · rintro k E r hE hr hr1 ⟨y, hy, y', hy', h⟩ hP x₁ x₂ x₃
    obtain ⟨p, hp⟩ := hS.ax_nonempty hC.toConst hE
    have h1 := h p hp
    have h2 := hS.le_rot hC hE hr hr1 p
    have hrK := rotE_le E hr
    have hrE : r ∈ E := by
      obtain ⟨s, hs, rfl⟩ := hS.mem_rotE hC.toConst hE hr
      exact pow_mem hs n
    have rot := fun {x z : Γ} (h : 11 * ρ ≤ tw d x z y y') =>
      hS.rotate_le hC.toConst (by linarith) hE hy hy' h hrE
    rw [tw_add x₀ x₁, tw_add x₁ x₂, tw_add x₂ x₃] at h1
    by_cases c1 : 11 * ρ ≤ tw d x₀ x₁ y y'
    · obtain ⟨k₁, m₁, k₂, m₂, k₃, m₃, a1, a2, a3, a4⟩ := hP (r * x₁) (r * x₂) (r * x₃)
      rw [dc_mul H hρ0] at a2 a3
      rw [mul_assoc r k x₀, dc_mul H hρ0] at a4
      simp only [← mul_assoc] at a1 a2 a3 a4
      exact ⟨k₁ * r, mul_mem m₁ hrK, k₂ * r, mul_mem m₂ hrK, k₃ * r, mul_mem m₃ hrK,
        a1.trans (rot c1), a2, a3, a4⟩
    by_cases c2 : 11 * ρ ≤ tw d x₁ x₂ y y'
    · obtain ⟨k₁, m₁, k₂, m₂, k₃, m₃, a1, a2, a3, a4⟩ := hP x₁ (r * x₂) (r * x₃)
      rw [dc_mul H hρ0] at a3
      rw [mul_assoc r k x₀, dc_mul H hρ0] at a4
      simp only [← mul_assoc] at a2 a3 a4
      exact ⟨k₁, m₁, k₂ * r, mul_mem m₂ hrK, k₃ * r, mul_mem m₃ hrK,
        a1, a2.trans (rot c2), a3, a4⟩
    by_cases c3 : 11 * ρ ≤ tw d x₂ x₃ y y'
    · obtain ⟨k₁, m₁, k₂, m₂, k₃, m₃, a1, a2, a3, a4⟩ := hP x₁ x₂ (r * x₃)
      rw [mul_assoc r k x₀, dc_mul H hρ0] at a4
      simp only [← mul_assoc] at a3 a4
      exact ⟨k₁, m₁, k₂, m₂, k₃ * r, mul_mem m₃ hrK, a1, a2, a3.trans (rot c3), a4⟩
    · push Not at c1 c2 c3
      obtain ⟨k₁, m₁, k₂, m₂, k₃, m₃, a1, a2, a3, a4⟩ := hP x₁ x₂ x₃
      rw [mul_assoc r k x₀] at a4
      exact ⟨k₁, m₁, k₂, m₂, k₃, m₃, a1, a2, a3, a4.trans (rot (by linarith))⟩

-- Four-point estimate in the quotient.
theorem dq_hyp : Hyp (dq d n L ρ) (10 * ρ) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  have Hc := hS.df_hyp hC.toConst (ρ := ρ) (by linarith) (C := {E | IsClass d n L E}) fun _ h => h
  have hs := dq_symm (n := n) (L := L) H hρ0
  refine ⟨dq_self H hρ0, hs, dq_tri H hρ0, fun a b c e => ?_⟩
  obtain ⟨k₁, m₁, h1⟩ := exists_lift (d := d) (n := n) (L := L) (ρ := ρ) a b one_pos
  obtain ⟨k₂, m₂, h2⟩ := exists_lift (d := d) (n := n) (L := L) (ρ := ρ) (k₁ * b) c one_pos
  obtain ⟨k₃, m₃, h3⟩ := exists_lift (d := d) (n := n) (L := L) (ρ := ρ) (k₂ * c) e one_pos
  obtain ⟨k₄, m₄, h4⟩ := exists_lift (d := d) (n := n) (L := L) (ρ := ρ) (k₃ * e) a one_pos
  rw [dq_rel_left H hρ0 m₁] at h2
  rw [dq_rel_left H hρ0 m₂] at h3
  rw [dq_rel_left H hρ0 m₃, hs e a] at h4
  obtain ⟨l₁, o₁, l₂, o₂, l₃, o₃, g1, g2, g3, g4⟩ := hS.four_cycle hC a m₄ (k₁ * b) (k₂ * c)
    (k₃ * e)
  set b' := l₁ * (k₁ * b) with hb'
  set c' := l₂ * (k₂ * c) with hc'
  set e' := l₃ * (k₃ * e) with he'
  have q1 : dq d n L ρ a c ≤ dc d n L ρ a c' := by
    have := dq_le_dc (n := n) (L := L) H hρ0 a c'
    rwa [hc', dq_rel_right H hρ0 o₂, dq_rel_right H hρ0 m₂] at this
  have q2 : dq d n L ρ b e ≤ dc d n L ρ b' e' := by
    have := dq_le_dc (n := n) (L := L) H hρ0 b' e'
    rwa [he', dq_rel_right H hρ0 o₃, dq_rel_right H hρ0 m₃, hb', dq_rel_left H hρ0 o₁,
      dq_rel_left H hρ0 m₁] at this
  have e1 := Hc.symm e' a
  rcases Hc.four a b' c' e' with h | h
  · left; linarith
  · right; linarith

-- Minimality criterion in terms of projection bounds.
theorem reduced_le {x z : Γ} (h : ∀ (E : Subgroup Γ) (r : Γ), IsClass d n L E →
      r ∈ rotE d n L E → r ≠ 1 → ∃ p ∈ ax d E, ∀ y ∈ ax d E, ∀ y' ∈ ax d E,
        tw d x z y y' ≤ d p (r * p) - 12 * ρ) {k : Γ} (hk : k ∈ rel d n L) :
    dc d n L ρ x z ≤ dc d n L ρ x (k * z) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hT := hC.T_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  refine hS.relator_induction hC.toConst (by linarith) x
    (P := fun k => dc d n L ρ x z ≤ dc d n L ρ x (k * z)) ?_ ?_ hk
  · rw [one_mul]
  · rintro k E r hE hr hr1 ⟨y, hy, y', hy', h1⟩ hP
    have hrE : r ∈ E := by
      obtain ⟨s, hs, rfl⟩ := hS.mem_rotE hC.toConst hE hr
      exact pow_mem hs n
    -- the other side of the bigon is a translate of the segment from `z` to `x`
    have hr' : k⁻¹ * r * k ∈ rotE d n L (conjS k⁻¹ E) := by
      have := rotE_conj H hr k⁻¹
      rwa [inv_inv] at this
    have hr1' : k⁻¹ * r * k ≠ 1 := by
      intro e
      apply hr1
      have := congrArg (fun z => k * z * k⁻¹) e
      simpa [mul_assoc] using this
    obtain ⟨p, hp, h2⟩ := h _ _ (hE.conjS H k⁻¹) hr' hr1'
    have hp' : k * p ∈ ax d E := by
      have := (mem_ax_conjS H (E := E) (g := k⁻¹) (p := k * p)).1
      rw [inv_mul_cancel_left] at this
      exact this hp
    have h3 := h2 (k⁻¹ * y') ((mem_ax_conjS H).2 hy') (k⁻¹ * y) ((mem_ax_conjS H).2 hy)
    have e1 : d p (k⁻¹ * r * k * p) = d (k * p) (r * (k * p)) := by
      have := H.inv k p (k⁻¹ * r * k * p)
      rw [← this]
      congr 1; group
    rw [e1] at h3
    have h4 := h1 _ hp'
    have e2 : tw d (k * z) (k * x) y y' = tw d x z (k⁻¹ * y') (k⁻¹ * y) := by
      rw [← tw_swap x z, ← H.tw_mul k z x (k⁻¹ * y) (k⁻¹ * y'), mul_inv_cancel_left,
        mul_inv_cancel_left]
    rw [tw_add x (k * z), e2] at h4
    have h5 := hS.rotate_le hC.toConst (ρ := ρ) (by linarith) hE hy hy' (x := x) (z := k * z)
      (by linarith) hrE
    rw [mul_assoc] at hP
    exact hP.trans h5

end Stage

end MathlibExt.GroupTheory.BoundedBurnside

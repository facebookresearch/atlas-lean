/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.EvenConeOff
public import MathlibExt.GroupTheory.BoundedBurnside.Quotient
import Mathlib.Tactic

/-!
# The quotient of the coned-off distance by the relators, exponent `2 ^ k`

The distance on the quotient of a stage of exponent `2 ^ k` by its relators, obtained from the
coned-off distance by taking the infimum over the lifts.

Here `edc` cones off axis subgroups of `elemOf h` rather than the odd-exponent centralisers.

The quotient estimates are for a full stage with `ESConst`. The basic metric estimates use
`LHyp d δ` and `0 ≤ ρ`; the lower-bound and approximate-lift lemmas do not require these
assumptions.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

/-- The coned-off distance: all class cones are coned off. -/
noncomputable abbrev edc (d : Γ → Γ → ℝ) (n : ℕ) (L ρ : ℝ) : Γ → Γ → ℝ :=
  df d ρ (econes d n L)

/-- The quotient distance: infimum of coned-off distances over the lifts of the second endpoint.
-/
noncomputable def edq (d : Γ → Γ → ℝ) (n : ℕ) (L ρ : ℝ) (x z : Γ) : ℝ :=
  ⨅ k : rel d n L, edc d n L ρ x ((k : Γ) * z)

/-- The scales of a step of exponent `n`, `n` even. -/
structure ESConst (n : ℕ) (L Δ τ ρ : ℝ) : Prop extends EConst n L Δ τ where
  even : Even n
  ρ_ge : 10000 * Δ ≤ ρ
  T_ge : 1000 * ρ ≤ τ * n

section Basic

variable {δ : ℝ} (H : LHyp d δ) (hρ : 0 ≤ ρ)
include H hρ

/-- The coned-off distance is left-invariant. -/
theorem edc_mul (g x z : Γ) : edc d n L ρ (g * x) (g * z) = edc d n L ρ x z :=
  df_mul H hρ (fun g _ hA => conjS_mem_econes H g hA) g x z

/-- The coned-off distance is symmetric. -/
theorem edc_symm (x z : Γ) : edc d n L ρ x z = edc d n L ρ z x := df_symm H hρ x z

/-- The triangle inequality for the coned-off distance. -/
theorem edc_tri (x y z : Γ) : edc d n L ρ x z ≤ edc d n L ρ x y + edc d n L ρ y z :=
  df_tri H hρ x y z

/-- The quotient distance is at most the coned-off distance to any lift by a relator. -/
theorem edq_le {x z k : Γ} (hk : k ∈ rel d n L) : edq d n L ρ x z ≤ edc d n L ρ x (k * z) :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact df_nonneg H hρ _ _⟩ (⟨k, hk⟩ : rel d n L)

/-- The quotient distance is at most the coned-off distance. -/
theorem edq_le_edc (x z : Γ) : edq d n L ρ x z ≤ edc d n L ρ x z := by
  simpa using edq_le H hρ (x := x) (z := z) (one_mem (rel d n L))

/-- The quotient distance is nonnegative. -/
theorem edq_nonneg (x z : Γ) : 0 ≤ edq d n L ρ x z := le_ciInf fun _ => df_nonneg H hρ _ _

omit H hρ in
/-- A lower bound for the coned-off distances to all lifts bounds the quotient distance. -/
theorem le_edq {x z : Γ} {b : ℝ} (h : ∀ k ∈ rel d n L, b ≤ edc d n L ρ x (k * z)) :
    b ≤ edq d n L ρ x z := le_ciInf fun k => h k k.2

omit H hρ in
/-- Some lift by a relator nearly realises the quotient distance. -/
theorem eexists_lift (x z : Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ∈ rel d n L, edc d n L ρ x (k * z) < edq d n L ρ x z + ε := by
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (show edq d n L ρ x z < edq d n L ρ x z + ε by linarith)
  exact ⟨k, k.2, hk⟩

/-- The quotient distance from a point to itself is `0`. -/
theorem edq_self (x : Γ) : edq d n L ρ x x = 0 :=
  le_antisymm ((edq_le_edc H hρ x x).trans (df_self H hρ x).le) (edq_nonneg H hρ x x)

/-- The quotient distance is symmetric. -/
theorem edq_symm (x z : Γ) : edq d n L ρ x z = edq d n L ρ z x := by
  have key : ∀ x z : Γ, edq d n L ρ x z ≤ edq d n L ρ z x := fun x z => le_edq fun k hk => by
    have e := edc_mul (n := n) (L := L) H hρ k⁻¹ z (k * x)
    rw [inv_mul_cancel_left, edc_symm H hρ] at e
    rw [← e]
    exact edq_le H hρ (inv_mem hk)
  exact le_antisymm (key x z) (key z x)

/-- The triangle inequality for the quotient distance. -/
theorem edq_tri (x y z : Γ) : edq d n L ρ x z ≤ edq d n L ρ x y + edq d n L ρ y z := by
  have h1 : ∀ k ∈ rel d n L, edq d n L ρ x z - edc d n L ρ x (k * y) ≤ edq d n L ρ y z :=
    fun k hk => le_edq fun k' hk' => by
      have e := edc_mul (n := n) (L := L) H hρ k y (k' * z)
      have t := df_tri H hρ (C := econes d n L) x (k * y) (k * (k' * z))
      have h := edq_le H hρ (x := x) (z := z) (mul_mem hk hk')
      rw [mul_assoc] at h
      linarith
  have h2 : edq d n L ρ x z - edq d n L ρ y z ≤ edq d n L ρ x y :=
    le_edq fun k hk => by linarith [h1 k hk]
  linarith

/-- The quotient distance is left-invariant. -/
theorem edq_mul (g x z : Γ) : edq d n L ρ (g * x) (g * z) = edq d n L ρ x z := by
  have hN := rel_normal (n := n) (L := L) H
  have key : ∀ g x z : Γ, edq d n L ρ (g * x) (g * z) ≤ edq d n L ρ x z := fun g x z =>
    le_edq fun k hk => by
      have h := edq_le H hρ (x := g * x) (z := g * z) (hN.conj_mem k hk g)
      rwa [show g * k * g⁻¹ * (g * z) = g * (k * z) by group, edc_mul H hρ] at h
  refine le_antisymm (key g x z) ?_
  have := key g⁻¹ (g * x) (g * z)
  rwa [inv_mul_cancel_left, inv_mul_cancel_left] at this

/-- The quotient distance does not change when the second point is moved by a relator. -/
theorem edq_rel_right {k : Γ} (hk : k ∈ rel d n L) (x z : Γ) :
    edq d n L ρ x (k * z) = edq d n L ρ x z := by
  have key : ∀ (k : Γ), k ∈ rel d n L → ∀ z, edq d n L ρ x (k * z) ≤ edq d n L ρ x z :=
    fun k hk z => le_edq fun k' hk' => by
      have h := edq_le H hρ (x := x) (z := k * z) (mul_mem hk' (inv_mem hk))
      rwa [mul_assoc, inv_mul_cancel_left] at h
  refine le_antisymm (key k hk z) ?_
  have := key k⁻¹ (inv_mem hk) (k * z)
  rwa [inv_mul_cancel_left] at this

/-- The quotient distance does not change when the first point is moved by a relator. -/
theorem edq_rel_left {k : Γ} (hk : k ∈ rel d n L) (x z : Γ) :
    edq d n L ρ (k * x) z = edq d n L ρ x z := by
  rw [edq_symm H hρ, edq_rel_right H hρ hk, edq_symm H hρ]

end Basic

/-- Rotation subgroups of canonical classes lie in their axis subgroups, when `n` is even. -/
theorem rotE_le_axisSubgroup {E : Subgroup Γ} (hE : IsCanonical n E) (hn : Even n)
    (hn0 : 0 < n) : rotE d n L E ≤ axisSubgroup E := by
  obtain ⟨θ, ⟨t, ht⟩, P, _, ψ, hP, hψ⟩ := hE
  intro r hr
  obtain ⟨k, rfl⟩ := rotE_le_zpowers hP hψ hn ht hr
  have htn : (t : Γ) ^ n ∈ axisSubgroup E := by
    refine ⟨E.pow_mem t.2 n, fun x hx hxo => ?_⟩
    have := IsCanonical.commute_pow hP hψ hn0 ht (x := ⟨x, hx⟩) (fun k hk e => hxo k hk (by
      simpa using congrArg Subtype.val e))
    exact (this.map E.subtype).symm
  exact (axisSubgroup E).zpow_mem htn k

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

/-- Nontrivial rotations of the classes move every point by at least `1000 ρ`. -/
theorem le_rot {E : Subgroup Γ} (hE : IsEClass d n L E) {r : Γ} (hr : r ∈ rotE d n L E)
    (hr1 : r ≠ 1) (p : Γ) : 1000 * ρ ≤ d p (r * p) :=
  hC.T_ge.trans (hS.toEStage.le_dist_rotE hC.τ_pos (hS.canon _ hE) hC.even hC.pos hr hr1 p)

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

/-- Closing a quadrilateral without increasing its side lengths. -/
theorem four_cycle (x₀ : Γ) {k : Γ} (hk : k ∈ rel d n L) : ∀ x₁ x₂ x₃ : Γ,
    ∃ k₁ ∈ rel d n L, ∃ k₂ ∈ rel d n L, ∃ k₃ ∈ rel d n L,
      edc d n L ρ x₀ (k₁ * x₁) ≤ edc d n L ρ x₀ x₁ ∧
      edc d n L ρ (k₁ * x₁) (k₂ * x₂) ≤ edc d n L ρ x₁ x₂ ∧
      edc d n L ρ (k₂ * x₂) (k₃ * x₃) ≤ edc d n L ρ x₂ x₃ ∧
      edc d n L ρ (k₃ * x₃) x₀ ≤ edc d n L ρ x₃ (k * x₀) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hT := hC.T_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  refine hS.relator_induction hC.toEConst hC.even (by linarith) x₀ (P := fun k => ∀ x₁ x₂ x₃ : Γ,
    ∃ k₁ ∈ rel d n L, ∃ k₂ ∈ rel d n L, ∃ k₃ ∈ rel d n L,
      edc d n L ρ x₀ (k₁ * x₁) ≤ edc d n L ρ x₀ x₁ ∧
      edc d n L ρ (k₁ * x₁) (k₂ * x₂) ≤ edc d n L ρ x₁ x₂ ∧
      edc d n L ρ (k₂ * x₂) (k₃ * x₃) ≤ edc d n L ρ x₂ x₃ ∧
      edc d n L ρ (k₃ * x₃) x₀ ≤ edc d n L ρ x₃ (k * x₀)) ?_ ?_ hk
  · intro x₁ x₂ x₃
    exact ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by simp⟩
  · rintro k E r hE hr hr1 ⟨y, hy, y', hy', h⟩ hP x₁ x₂ x₃
    obtain ⟨p, hp⟩ := hS.cax_nonempty hC.toEConst hE
    have h1 := h p hp
    have h2 := hS.le_rot hC hE hr hr1 p
    have hrK := rotE_le E hr
    have hrA := rotE_le_axisSubgroup (d := d) (L := L) (hS.canon E hE) hC.even hC.pos hr
    have hya : y ∈ ax d (axisSubgroup E) := by rw [← hS.cax_eq_ax hC.pos]; exact hy
    have hya' : y' ∈ ax d (axisSubgroup E) := by rw [← hS.cax_eq_ax hC.pos]; exact hy'
    have rot := fun {x z : Γ} (h : 11 * ρ ≤ tw d x z y y') =>
      hS.rotate_le hC.toEConst (by linarith) hE hya hya' h hrA
    rw [tw_add x₀ x₁, tw_add x₁ x₂, tw_add x₂ x₃] at h1
    by_cases c1 : 11 * ρ ≤ tw d x₀ x₁ y y'
    · obtain ⟨k₁, m₁, k₂, m₂, k₃, m₃, a1, a2, a3, a4⟩ := hP (r * x₁) (r * x₂) (r * x₃)
      rw [edc_mul H hρ0] at a2 a3
      rw [mul_assoc r k x₀, edc_mul H hρ0] at a4
      simp only [← mul_assoc] at a1 a2 a3 a4
      exact ⟨k₁ * r, mul_mem m₁ hrK, k₂ * r, mul_mem m₂ hrK, k₃ * r, mul_mem m₃ hrK,
        a1.trans (rot c1), a2, a3, a4⟩
    by_cases c2 : 11 * ρ ≤ tw d x₁ x₂ y y'
    · obtain ⟨k₁, m₁, k₂, m₂, k₃, m₃, a1, a2, a3, a4⟩ := hP x₁ (r * x₂) (r * x₃)
      rw [edc_mul H hρ0] at a3
      rw [mul_assoc r k x₀, edc_mul H hρ0] at a4
      simp only [← mul_assoc] at a2 a3 a4
      exact ⟨k₁, m₁, k₂ * r, mul_mem m₂ hrK, k₃ * r, mul_mem m₃ hrK,
        a1, a2.trans (rot c2), a3, a4⟩
    by_cases c3 : 11 * ρ ≤ tw d x₂ x₃ y y'
    · obtain ⟨k₁, m₁, k₂, m₂, k₃, m₃, a1, a2, a3, a4⟩ := hP x₁ x₂ (r * x₃)
      rw [mul_assoc r k x₀, edc_mul H hρ0] at a4
      simp only [← mul_assoc] at a3 a4
      exact ⟨k₁, m₁, k₂, m₂, k₃ * r, mul_mem m₃ hrK, a1, a2, a3.trans (rot c3), a4⟩
    · push Not at c1 c2 c3
      obtain ⟨k₁, m₁, k₂, m₂, k₃, m₃, a1, a2, a3, a4⟩ := hP x₁ x₂ x₃
      rw [mul_assoc r k x₀] at a4
      exact ⟨k₁, m₁, k₂, m₂, k₃, m₃, a1, a2, a3, a4.trans (rot (by linarith))⟩

/-- Four-point estimate in the quotient. -/
theorem edq_hyp : Hyp (edq d n L ρ) (10 * ρ) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  have Hc := hS.df_hyp hC.toEConst (ρ := ρ) (by linarith) (C := econes d n L)
    (fun A hA => by obtain ⟨E₀, -, hE₀⟩ := hA; exact ⟨E₀, hE₀⟩)
  have hs := edq_symm (n := n) (L := L) H hρ0
  refine ⟨edq_self H hρ0, hs, edq_tri H hρ0, fun a b c e => ?_⟩
  obtain ⟨k₁, m₁, h1⟩ := eexists_lift (d := d) (n := n) (L := L) (ρ := ρ) a b one_pos
  obtain ⟨k₂, m₂, h2⟩ := eexists_lift (d := d) (n := n) (L := L) (ρ := ρ) (k₁ * b) c one_pos
  obtain ⟨k₃, m₃, h3⟩ := eexists_lift (d := d) (n := n) (L := L) (ρ := ρ) (k₂ * c) e one_pos
  obtain ⟨k₄, m₄, h4⟩ := eexists_lift (d := d) (n := n) (L := L) (ρ := ρ) (k₃ * e) a one_pos
  rw [edq_rel_left H hρ0 m₁] at h2
  rw [edq_rel_left H hρ0 m₂] at h3
  rw [edq_rel_left H hρ0 m₃, hs e a] at h4
  obtain ⟨l₁, o₁, l₂, o₂, l₃, o₃, g1, g2, g3, g4⟩ := hS.four_cycle hC a m₄ (k₁ * b) (k₂ * c)
    (k₃ * e)
  set b' := l₁ * (k₁ * b) with hb'
  set c' := l₂ * (k₂ * c) with hc'
  set e' := l₃ * (k₃ * e) with he'
  have q1 : edq d n L ρ a c ≤ edc d n L ρ a c' := by
    have := edq_le_edc (n := n) (L := L) H hρ0 a c'
    rwa [hc', edq_rel_right H hρ0 o₂, edq_rel_right H hρ0 m₂] at this
  have q2 : edq d n L ρ b e ≤ edc d n L ρ b' e' := by
    have := edq_le_edc (n := n) (L := L) H hρ0 b' e'
    rwa [he', edq_rel_right H hρ0 o₃, edq_rel_right H hρ0 m₃, hb', edq_rel_left H hρ0 o₁,
      edq_rel_left H hρ0 m₁] at this
  have e1 := Hc.symm e' a
  rcases Hc.four a b' c' e' with h | h
  · left; linarith
  · right; linarith

/-- Minimality criterion in terms of projection bounds. -/
theorem reduced_le {x z : Γ} (h : ∀ (E : Subgroup Γ) (r : Γ), IsEClass d n L E →
      r ∈ rotE d n L E → r ≠ 1 → ∃ p ∈ cax n d E, ∀ y ∈ cax n d E, ∀ y' ∈ cax n d E,
        tw d x z y y' ≤ d p (r * p) - 12 * ρ) {k : Γ} (hk : k ∈ rel d n L) :
    edc d n L ρ x z ≤ edc d n L ρ x (k * z) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hT := hC.T_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  refine hS.relator_induction hC.toEConst hC.even (by linarith) x
    (P := fun k => edc d n L ρ x z ≤ edc d n L ρ x (k * z)) ?_ ?_ hk
  · rw [one_mul]
  · rintro k E r hE hr hr1 ⟨y, hy, y', hy', h1⟩ hP
    have hrA := rotE_le_axisSubgroup (d := d) (L := L) (hS.canon E hE) hC.even hC.pos hr
    have hya : y ∈ ax d (axisSubgroup E) := by rw [← hS.cax_eq_ax hC.pos]; exact hy
    have hya' : y' ∈ ax d (axisSubgroup E) := by rw [← hS.cax_eq_ax hC.pos]; exact hy'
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
    have hp' : k * p ∈ cax n d E := by
      have := (cax_conjS_iff H (n := n) (E := E) (g := k⁻¹) (p := k * p)).1
      rw [inv_mul_cancel_left] at this
      exact this hp
    have h3 := h2 (k⁻¹ * y') ((cax_conjS_iff H).2 hy') (k⁻¹ * y) ((cax_conjS_iff H).2 hy)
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
    have h5 := hS.rotate_le hC.toEConst (ρ := ρ) (by linarith) hE hya hya' (x := x)
      (z := k * z) (by linarith) hrA
    rw [mul_assoc] at hP
    exact hP.trans h5

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Joint
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Product
import Mathlib.Tactic.Linarith

/-! # Bounded cancellation along a cyclic product -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric
open scoped commutatorElement

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ E r s : ℝ} {a b c d : G} {o : X}

private theorem join (h : IsDeltaHyperbolic X δ) (hab : Seam o r a b) (hbc : Seam o s b c)
    (hb : r + s + 2 * δ < 2 * mv b o) :
    mv (a * b) o + mv (b * c) o ≤ mv (a * b * c) o + mv b o + 2 * δ := by
  have H := cross_le h o (a • o) ((a * b) • o) ((a * b * c) • o)
  have h₁ : dist (a • o) ((a * b * c) • o) = mv (b * c) o := by
    rw [mul_assoc, mul_smul, dist_smul]; rfl
  have h₂ : dist ((a * b) • o) ((a * b * c) • o) = mv c o := by
    rw [mul_smul (a*b) c, dist_smul]; rfl
  have h₃ : dist (a • o) ((a * b) • o) = mv b o := by rw [mul_smul, dist_smul]; rfl
  rw [h₁, h₂, h₃] at H
  change mv (a * b) o + mv (b * c) o ≤ max (mv a o + mv c o)
    (mv (a * b * c) o + mv b o) + 2 * δ at H
  unfold Seam at hab hbc
  rcases max_choice (mv a o + mv c o) (mv (a * b * c) o + mv b o) with e | e <;>
    rw [e] at H <;> linarith

private theorem Seam.prepend (hbc : Seam o s b c) (h : IsDeltaHyperbolic X δ)
    (hab : Seam o r a b) (hb : r + s + 2 * δ < 2 * mv b o) : Seam o (s + 2 * δ) (a*b) c := by
  have H := join h hab hbc hb
  unfold Seam at *
  linarith

private theorem Seam.append (hab : Seam o r a b) (h : IsDeltaHyperbolic X δ)
    (hbc : Seam o s b c) (hb : r + s + 2 * δ < 2 * mv b o) : Seam o (r + 2 * δ) a (b*c) := by
  have H := join h hab hbc hb
  unfold Seam at *
  rw [← mul_assoc]
  linarith

private theorem Seam.double (hbc : Seam o s b c) (h : IsDeltaHyperbolic X δ)
    (hab : Seam o s a b) (hcd : Seam o s c d) (hb : s + 2 * δ < mv b o)
    (hc : s + 2 * δ < mv c o) : Seam o (s + 2 * δ + 2 * δ) (a*b) (c*d) := by
  have h₁ := hbc.prepend h hab (by linarith [h.nonneg])
  exact h₁.append h hcd (by linarith)

/-- Two-step lower bound for a product with cancellation at most `s` in both orders and both
moves longer than `s + 2 * δ` in a δ-hyperbolic space. -/
public theorem Seam.jump (hab : Seam o s a b) (h : IsDeltaHyperbolic X δ)
    (hba : Seam o s b a) (ha : s + 2 * δ < mv a o) (hb : s + 2 * δ < mv b o) :
    2 * mv (a*b) o ≤ mv ((a*b) ^ 2) o + s + 4 * δ := by
  have H := hba.double h hab hab hb ha
  unfold Seam at H
  rw [sq]; linarith

private theorem comm_long_of_seams (h : IsDeltaHyperbolic X δ)
    (ha : 3 * s + 10 * δ < mv a o) (hb : 3 * s + 10 * δ < mv b o)
    (hs : 0 ≤ s) (h₁ : Seam o s a b) (h₂ : Seam o s b a⁻¹)
    (h₃ : Seam o s a⁻¹ b⁻¹) (h₄ : Seam o s b⁻¹ a) :
    mv a o + mv b o ≤ shift X ⁅a,b⁆ := by
  have hd := h.nonneg
  have hai := mv_inv a o
  have hbi := mv_inv b o
  have hx := h₂.double h h₁ h₃ (by linarith) (by linarith)
  have hy := h₄.double h h₃ h₁ (by linarith) (by linarith)
  have hm := hx.jump h hy (by unfold Seam at h₁; linarith) (by unfold Seam at h₃; linarith)
  have hl := jump_le_shift h (a*b*(a⁻¹*b⁻¹)) o
  rw [commutatorElement_def, mul_assoc (a*b) a⁻¹ b⁻¹]
  unfold Seam at h₁ h₃ hx
  linarith

/-- Short powered move at a large joint minimum for two small shifts and a short commutator of
the powers, under the hyperbolicity and scale hypotheses below. -/
public theorem Balanced.short_power (p : Balanced a b o E) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (hδ : 10 ^ 20 * δ ≤ E)
    (ha : shift X a ≤ E / 10 ^ 10) (hb : shift X b ≤ E / 10 ^ 10)
    (hc : shift X ⁅a ^ 100000, b ^ 100000⁆ ≤ E / 1000) :
    mv (a ^ 100000) o ≤ E / 1000 ∨ mv (b ^ 100000) o ≤ E / 1000 := by
  by_contra! hf
  obtain ⟨hma, hmb⟩ := hf
  have hai : shift X a⁻¹ ≤ E / 10 ^ 10 := by rwa [shift_inv]
  have hbi : shift X b⁻¹ ≤ E / 10 ^ 10 := by rwa [shift_inv]
  have hma' : E / 1000 ≤ mv (a⁻¹ ^ 100000) o := by rw [inv_pow, mv_inv]; exact hma.le
  have hmb' : E / 1000 ≤ mv (b⁻¹ ^ 100000) o := by rw [inv_pow, mv_inv]; exact hmb.le
  have h₁ := p.pow_seam v h hd hδ ha hb hma.le hmb.le
  have h₂ := p.inv.swap.pow_seam v h hd hδ hb hai hmb.le hma'
  have h₃ := p.inv.swap.inv.swap.pow_seam v h hd hδ hai hbi hma' hmb'
  have h₄ := p.swap.inv.pow_seam v h hd hδ hbi ha hmb' hma.le
  rw [inv_pow] at h₂ h₄
  rw [inv_pow, inv_pow] at h₃
  have H := comm_long_of_seams h (by linarith) (by linarith) (by linarith) h₁ h₂ h₃ h₄
  linarith

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.EvenShort
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Unboundedness of the quotient of a stage of exponent `2 ^ k`

The even case must separate a pair of short elements from every common class `elemOf h`.

The quotient estimates are for a full stage with `ESConst`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

/-- Large projections of nontrivial relators. -/
theorem rel_long (x : Γ) {k : Γ} (hk : k ∈ rel d n L) : k = 1 ∨ ∃ E, IsEClass d n L E ∧
    ∃ y ∈ cax n d E, ∃ y' ∈ cax n d E, 900 * ρ ≤ tw d x (k * x) y y' := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hT := hC.T_ge
  refine hS.relator_induction hC.toEConst hC.even (by linarith) x (P := fun k => k = 1 ∨ ∃ E,
    IsEClass d n L E ∧ ∃ y ∈ cax n d E, ∃ y' ∈ cax n d E, 900 * ρ ≤ tw d x (k * x) y y') (.inl rfl)
    ?_ hk
  rintro k E r hE hr hr1 ⟨y, hy, y', hy', h⟩ -
  obtain ⟨p, hp⟩ := hS.cax_nonempty hC.toEConst hE
  exact .inr ⟨E, hE, y, hy, y', hy', by linarith [h p hp, hS.le_rot hC hE hr hr1 p]⟩

/-- Nontrivial relators move every point far. -/
theorem rel_far (x : Γ) {k : Γ} (hk : k ∈ rel d n L) (hk1 : k ≠ 1) :
    900 * ρ ≤ d x (k * x) := by
  obtain ⟨E, -, y, -, y', -, h⟩ := (hS.rel_long hC x hk).resolve_left hk1
  exact h.trans (hS.lhyp.tw_le _ _ _ _)

/-- An element whose `n`-th power is not a relator, when there is at least one class. -/
private theorem exists_not_rel {E₀ : Subgroup Γ} (hE₀ : IsEClass d n L E₀) :
    ∃ h : Γ, h ^ n ∉ rel d n L := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have H := hS.lhyp
  obtain ⟨q, hq⟩ := hS.cax_nonempty hC.toEConst hE₀
  -- an element `g` outside `E₀` that hardly moves `q`
  obtain ⟨g, hg, hgq⟩ : ∃ g, g ∉ E₀ ∧ d q (g * q) ≤ 1 := by
    obtain ⟨a, b, ha, hb, hab⟩ := hS.nonelem
    have key : ∀ c, d q (q * c * q⁻¹ * q) = d 1 c := fun c => by
      have := H.inv q 1 c
      rwa [mul_one, ← inv_mul_cancel_right (q * c) q] at this
    by_contra hcon
    push Not at hcon
    have h1 : q * a * q⁻¹ ∈ E₀ := by
      by_contra h; linarith [hcon _ h, key a]
    have h2 : q * b * q⁻¹ ∈ E₀ := by
      by_contra h; linarith [hcon _ h, key b]
    rcases hab _ (hE₀.conjS H q⁻¹) with h | h
    · exact h (by rw [mem_conjS, inv_inv]; simpa [mul_assoc] using h1)
    · exact h (by rw [mem_conjS, inv_inv]; simpa [mul_assoc] using h2)
  -- a power `u` of a short element of `E₀` that moves `q` by about `20 * Δ`
  obtain ⟨u, hu, hu1, hu2, huinf⟩ : ∃ u ∈ E₀, 20 * Δ ≤ d q (u * q) ∧ d q (u * q) ≤ 21 * Δ ∧
      ∀ k : ℕ, 0 < k → u ^ k ≠ 1 := by
    obtain ⟨h, p₀, hp₀, hhn, hE₀h⟩ := hE₀
    have hh : h ∈ E₀ := hE₀h ▸ mem_elemOf_self h
    have h3 := hS.disp_le_on_cax hh (hS.toEStage.pow_ne_one_of_lox hC.τ_pos hhn) hp₀ hq
    have hlox := hS.toEStage.lox_of_ne hhn q
    classical
    have hex : ∃ i : ℕ, 20 * Δ ≤ d q (h ^ i * q) := by
      obtain ⟨i, hi⟩ := exists_nat_ge (20 * Δ / τ)
      rw [div_le_iff₀ hC.τ_pos] at hi
      exact ⟨i, by linarith [hlox i]⟩
    set i := Nat.find hex with hi
    have hi1 := Nat.find_spec hex
    have hi0 : i ≠ 0 := by
      intro h0
      rw [← hi, h0, pow_zero, one_mul, H.hyp.self] at hi1
      linarith
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hj1 := Nat.find_min hex (m := j) (by omega)
    push Not at hj1
    refine ⟨h ^ i, pow_mem hh i, hi1, ?_, fun k hk e =>
      hS.toEStage.pow_ne_one_of_lox hC.τ_pos hhn (i * k) (Nat.mul_pos (Nat.pos_of_ne_zero hi0) hk)
        (by rw [pow_mul]; exact e)⟩
    have t := H.hyp.tri q (h ^ j * q) (h ^ i * q)
    have e : d (h ^ j * q) (h ^ i * q) = d q (h * q) := by
      rw [hj, pow_succ, mul_assoc, H.inv]
    linarith
  have hu0 : u ≠ 1 := by
    rintro rfl
    rw [one_mul, H.hyp.self] at hu1
    linarith
  set h := u * g with hh
  have hhE : h ∉ E₀ := fun hm => hg ((Subgroup.mul_mem_cancel_left _ hu).1 hm)
  -- the first two displacements of `h`
  have huq : u * q ∈ cax n d E₀ := by
    obtain ⟨w, hw, hqw⟩ := hq
    exact ⟨w, hw, hS.eax_mul hqw (Or.inl (by rw [((hw.comm u hu huinf).symm).eq,
      mul_inv_cancel_right]))⟩
  have e1 : d (u * q) (h * q) = d q (g * q) := by rw [hh, mul_assoc, H.inv]
  have t1 := H.hyp.tri q (u * q) (h * q)
  have t2 := H.hyp.tri q (h * q) (u * q)
  have e1' := H.hyp.symm (h * q) (u * q)
  have hne : conjS h E₀ ≠ E₀ := by
    intro he
    obtain ⟨h₀, p₀, hp₀, hh₀, hE₀h₀⟩ := hE₀
    have h1 : h * h₀ * h⁻¹ ∈ elemOf h₀ := by
      rw [← hE₀h₀, ← he, mem_conjS]
      simpa [mul_assoc, hE₀h₀] using mem_elemOf_self h₀
    exact hhE (hE₀h₀ ▸ hS.toEStage.mem_elemOf_of_conj hC.pos hC.τ_pos h1)
  have h2 := hS.ctw_le_of_ne hC.toEConst hE₀ (hE₀.conjS H h) hne.symm huq hq
    ((cax_conjS_iff H (g := h)).2 hq) ((cax_conjS_iff H (g := h)).2 huq)
  rw [tw_eq] at h2
  have e2 : d (h * (u * q)) (h * (h * q)) = d q (g * q) := by rw [H.inv, e1]
  have e3 : d (h * q) (h * (u * q)) = d q (u * q) := H.inv _ _ _
  have t3 := H.hyp.tri (h * (u * q)) (h * (h * q)) q
  have t4 := H.hyp.tri (h * q) (u * q) (h * (u * q))
  have t5 := H.hyp.symm (h * (h * q)) q
  have t6 := H.hyp.symm (h * (u * q)) (u * q)
  have t7 := H.hyp.symm (h * q) q
  have hD2 : 2 * d q (u * q) - 4 * Δ - 10 ≤ d q (h ^ 2 * q) := by
    rw [pow_two, mul_assoc]; linarith
  have hgrow : ∀ m : ℕ, (d q (u * q) - 5 * Δ) * m ≤ d q (h ^ m * q) := fun m => by
    have h1 := H.hyp.grow_linear (H.homog h q) (κ := d q (u * q) - 5 * Δ) (by linarith) (by
      simp only [zpow_zero, one_mul, zpow_one]
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      linarith) m
    simpa only [zpow_zero, one_mul, zpow_natCast] using h1
  have hhn : h ^ n ≠ 1 := by
    intro h0
    have := hgrow n
    rw [h0, one_mul, H.hyp.self] at this
    have hn : (0 : ℝ) < n := by exact_mod_cast hC.pos
    nlinarith
  have hh1 : h ≠ 1 := by rintro h0; rw [h0, one_pow] at hhn; exact hhn rfl
  -- `h` belongs to no class
  have hhinf : ∀ k : ℕ, 0 < k → h ^ k ≠ 1 := by
    intro k hk e
    have := hgrow k
    rw [e, one_mul, H.hyp.self] at this
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    nlinarith
  have hcl : ∀ F, IsEClass d n L F → h ∉ F := by
    intro F hF hhF
    obtain ⟨p, hp⟩ := hS.cax_nonempty hC.toEConst hF
    have hlen : d q (u * q) - 5 * Δ ≤ d p (h * p) := by
      by_contra hcon
      push Not at hcon
      have hub : ∀ m : ℕ, d q (h ^ m * q) ≤ 2 * d q p + m * d p (h * p) := fun m => by
        have h4 : d p (h ^ m * p) ≤ m * d p (h * p) := by
          induction m with
          | zero => simp [H.hyp.self]
          | succ m ih =>
            have t := H.hyp.tri p (h ^ m * p) (h ^ (m + 1) * p)
            rw [show h ^ (m + 1) * p = h ^ m * (h * p) by rw [pow_succ, mul_assoc], H.inv] at t
            rw [show h ^ (m + 1) * p = h ^ m * (h * p) by rw [pow_succ, mul_assoc]]
            push_cast; linarith
        have t1 := H.hyp.tri q p (h ^ m * q)
        have t2 := H.hyp.tri p (h ^ m * p) (h ^ m * q)
        rw [H.inv] at t2
        linarith [H.hyp.symm p q]
      obtain ⟨m, hm⟩ := exists_nat_gt (2 * d q p / (d q (u * q) - 5 * Δ - d p (h * p)))
      rw [div_lt_iff₀ (by linarith)] at hm
      linarith [hgrow m, hub m]
    obtain ⟨y, hy, y', hy', h3⟩ := hS.angle hC.toEConst hhF hhn hhinf q hp
    have h3' := h3
    unfold tw at h3
    obtain ⟨m₁, p₁, a1, a2, a3, a4⟩ := hS.cexists_pass hC.toEConst hy hy' (p := q) (q := h * q)
      (t := pos d q (h * q) y + 2) le_rfl (by linarith)
    obtain ⟨m₂, p₂, b1, b2, b3, b4⟩ := hS.cexists_pass hC.toEConst hy hy' (p := q) (q := h * q)
      (t := pos d q (h * q) y' - 2) (by linarith) le_rfl
    have near : ∀ {m}, d q m + d m (h * q) ≤ d q (h * q) + 1 → ∃ p ∈ cax n d E₀, d m p ≤ 357 := by
      intro m hm
      have t := H.hyp.tri m (h * q) (u * q)
      obtain ⟨p, hp, h4⟩ := hS.cax_quasiconvex hC.toEConst hq huq (m := m) (e := 5) (by norm_num)
        (by linarith)
      exact ⟨p, hp, by linarith⟩
    obtain ⟨p₁', c1, c2⟩ := near a1
    obtain ⟨p₂', c3, c4⟩ := near b1
    rw [abs_le] at a2 b2
    have t8 := H.hyp.tri q m₁ m₂
    have := hS.cclass_overlap hC.toEConst hF hE₀ a3 b3 c1 c3 (x := m₁) (y := m₂) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact hhE (this ▸ hhF)
  -- a point of almost minimal displacement
  obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt (show (⨅ p, d p (h * p)) < (⨅ p, d p (h * p)) + 1 by
    linarith)
  have hinf : ∀ y, (⨅ p, d p (h * p)) ≤ d y (h * y) := fun y =>
    ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact H.hyp.nonneg _ _⟩ y
  have hxL : L < d x (h * x) := by
    by_contra hcon
    push Not at hcon
    exact hcl _ ⟨h, x, hcon, hhn, rfl⟩ (mem_elemOf_self h)
  have hax := hS.onAx_of_min (h := h) (x := x) (by linarith) fun y => by linarith [hinf y]
  refine ⟨h, fun hmem => ?_⟩
  obtain ⟨F, hF, y, hy, y', hy', h5⟩ := (hS.rel_long hC x hmem).resolve_left hhn
  have h6 := (hS.overlap_min hC hax hxL.le hF (hcl F hF) n hy hy').1
  linarith [hinf q]

/-- The quotient is unbounded. -/
theorem edq_unbounded (R : ℝ) : ∃ g : Γ, R < edq d n L ρ 1 g := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  by_cases hE : ∃ E₀, IsEClass d n L E₀
  · obtain ⟨E₀, hE₀⟩ := hE
    obtain ⟨h, hh⟩ := hS.exists_not_rel hC hE₀
    have h1 := (hS.lox_quotient hC h).resolve_left hh 1
    obtain ⟨m, hm⟩ := exists_nat_gt (R / (L / 4))
    rw [div_lt_iff₀ (by linarith)] at hm
    have h2 := h1 m
    rw [mul_one] at h2
    exact ⟨h ^ m, by linarith⟩
  · -- without classes nothing changes
    push Not at hE
    have hK : ∀ k ∈ rel d n L, k = 1 := fun k hk =>
      (hS.rel_long hC 1 hk).resolve_right fun ⟨E, h, _⟩ => hE E h
    obtain ⟨g, hg⟩ := hS.unbounded R
    refine ⟨g, hg.trans_le (le_edq fun k hk => ?_)⟩
    rw [hK k hk, one_mul]
    have := le_df (C := econes d n L) (ρ := ρ) (d := d) (F := fun u => d 1 u)
      (fun y z => by linarith [H.hyp.tri 1 y z])
      (fun A hA => by obtain ⟨E₀, hE₀, -⟩ := hA; exact absurd hE₀ (hE E₀)) 1 g
    simpa [H.hyp.self] using this

/-- A commutator of two short elements that is not a relator. -/
theorem exists_commutator : ∃ a b : Γ, d 1 a ≤ 1 ∧ d 1 b ≤ 1 ∧
    a * b * a⁻¹ * b⁻¹ ∉ rel d n L := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have H := hS.lhyp
  obtain ⟨a, b, ha, hb, hab⟩ := hS.nonab
  refine ⟨a, b, ha, hb, fun hk => ?_⟩
  have hne : a * b * a⁻¹ * b⁻¹ ≠ 1 := by
    intro h
    apply hab
    have := congrArg (· * (b * a)) h
    change a * b = b * a
    simpa [mul_assoc] using this
  have h1 := hS.rel_far hC 1 hk hne
  have len : ∀ g h : Γ, d 1 (g * h) ≤ d 1 g + d 1 h := fun g h => by
    have t := H.hyp.tri 1 g (g * h)
    have e := H.inv g 1 h
    rw [mul_one] at e
    linarith
  have linv : ∀ g : Γ, d 1 g⁻¹ = d 1 g := fun g => by
    have e := H.inv g 1 g⁻¹
    rw [mul_one, mul_inv_cancel, H.hyp.symm] at e
    exact e.symm
  have l1 := len (a * b * a⁻¹) b⁻¹
  have l2 := len (a * b) a⁻¹
  have l3 := len a b
  rw [linv] at l1 l2
  rw [mul_one] at h1
  linarith

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

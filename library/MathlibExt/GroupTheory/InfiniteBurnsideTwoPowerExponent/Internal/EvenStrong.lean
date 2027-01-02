/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.EvenConeFree
import Mathlib.Tactic

/-!
# Strong cones on near-minimal lifts, exponent `2 ^ k`

The chains count crossings of the axes of `elemOf h` rather than of centralisers.

The stage estimates use `EStageFull` and `ESConst` unless otherwise indicated.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

/-- An axis point of a class is an axis point of its axis subgroup. -/
theorem EStageFull.ax_of_cax {Δ τ : ℝ} (hS : EStageFull n L Δ τ d) (hn : 0 < n) {E : Subgroup Γ}
    {u : Γ} (hu : u ∈ cax n d E) : u ∈ ax d (axisSubgroup E) := by
  rw [← hS.cax_eq_ax hn]; exact hu

/-- An axis point of the axis subgroup of a class is an axis point of the class. -/
theorem EStageFull.cax_of_ax {Δ τ : ℝ} (hS : EStageFull n L Δ τ d) (hn : 0 < n) {E : Subgroup Γ}
    {u : Γ} (hu : u ∈ ax d (axisSubgroup E)) : u ∈ cax n d E := by
  rw [hS.cax_eq_ax hn]; exact hu

/-- Chains with `N` cone steps, alternating with ordinary steps. -/
inductive ECN (d : Γ → Γ → ℝ) (n : ℕ) (L ρ : ℝ) (x : Γ) : ℕ → Γ → ℝ → Prop
  | zero (z : Γ) : ECN d n L ρ x 0 z (d x z)
  | succ {N : ℕ} {y w : Γ} {c : ℝ} {E : Subgroup Γ} (hE : E ∈ econes d n L) (hy : y ∈ ax d E)
      (hw : w ∈ ax d E) (h : ECN d n L ρ x N y c) (z : Γ) :
      ECN d n L ρ x (N + 1) z (c + 2 * ρ + d w z)

/-- Chains with cone steps are chains. -/
private theorem ECN.chain {x z : Γ} {N : ℕ} {c : ℝ} (h : ECN d n L ρ x N z c) :
    Chain d ρ (econes d n L) x z c := by
  induction h with
  | zero z => exact .single x z
  | succ hE hy hw _ z ih => exact .step z (.cone hE hy hw ih)

/-- Every chain is bounded below by a chain whose cone steps alternate with ordinary steps. -/
theorem exists_ECN {δ : ℝ} (H : LHyp d δ) {x z : Γ} {c : ℝ}
    (h : Chain d ρ (econes d n L) x z c) :
    ∃ N c', ECN d n L ρ x N z c' ∧ c' ≤ c := by
  induction h with
  | nil => exact ⟨0, _, .zero x, (H.hyp.self x).le⟩
  | @step y c z _ ih =>
    obtain ⟨N, c', h1, h2⟩ := ih
    cases h1 with
    | zero => exact ⟨0, _, .zero z, by linarith [H.hyp.tri x y z]⟩
    | @succ N y' w c'' E hE hy hw h _ =>
      exact ⟨N + 1, _, .succ hE hy hw h z, by linarith [H.hyp.tri w y z]⟩
  | @cone y z c E hE hy hz _ ih =>
    obtain ⟨N, c', h1, h2⟩ := ih
    exact ⟨N + 1, _, .succ hE hy hz h1 z, by linarith [H.hyp.self z]⟩

/-- Each cone step costs `2 ρ`. -/
theorem ECN.cost {δ : ℝ} (H : LHyp d δ) {x z : Γ} {N : ℕ} {c : ℝ} (h : ECN d n L ρ x N z c) :
    2 * ρ * N ≤ c := by
  induction h with
  | zero z => simpa using H.hyp.nonneg x z
  | @succ N y w c E _ _ _ _ z ih => push_cast; linarith [H.hyp.nonneg w z]

/-- Conjugation of classes. -/
def ecj {δ : ℝ} (H : LHyp d δ) (g : Γ) (E : {E : Subgroup Γ // IsEClass d n L E}) :
    {E : Subgroup Γ // IsEClass d n L E} := ⟨conjS g E.1, E.2.conjS H g⟩

/-- Conjugating a class twice is conjugating it by the product. -/
theorem ecj_ecj {δ : ℝ} (H : LHyp d δ) (g h : Γ) (E : {E : Subgroup Γ // IsEClass d n L E}) :
    ecj H g (ecj H h E) = ecj H (g * h) E := by
  refine Subtype.ext ?_
  ext x
  simp [ecj, mem_conjS, mul_assoc]

/-- Conjugating a class by `1` gives the class. -/
theorem ecj_one {δ : ℝ} (H : LHyp d δ) (E : {E : Subgroup Γ // IsEClass d n L E}) :
    ecj H 1 E = E := by
  refine Subtype.ext ?_
  ext x
  simp [ecj, mem_conjS]

/-- The axis points of a conjugate class. -/
theorem mem_cax_ecj {δ : ℝ} (H : LHyp d δ) {g p : Γ} {E : {E : Subgroup Γ // IsEClass d n L E}} :
    p ∈ cax n d (ecj H g E).1 ↔ g⁻¹ * p ∈ cax n d E.1 := by
  have := cax_conjS_iff (n := n) H (E := E.1) (g := g) (p := g⁻¹ * p)
  rwa [mul_inv_cancel_left] at this

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

/-- Distance bound in terms of the number of cone steps. -/
theorem emono_CN {x z : Γ} {N : ℕ} {c : ℝ} (h : ECN d n L ρ x N z c) (m : Γ) {t : ℝ} (ht : 0 ≤ t)
    (hm : d x m + d m z ≤ d x z + t) : edc d n L ρ x m ≤ c + t + 4 * N + 400 := by
  have H := hS.lhyp
  have hρ0 : 0 ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  induction h generalizing t with
  | zero z =>
    have h1 := df_le H hρ0 (C := econes d n L) x m
    have h2 := H.hyp.nonneg m z
    push_cast
    linarith
  | @succ N y w c E hE hy hw h z ih =>
    have hc := h.cost H
    have b1 := df_le_of_chain H hρ0 (h.chain)
    have hz := H.hyp.nonneg w z
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    push_cast
    have e1 := H.hyp.symm m w
    have e2 := H.hyp.symm m y
    have e3 := H.hyp.symm m z
    have e4 := H.hyp.symm m x
    -- either `m` is close to the segment from `w` to `z`, or to the one from `x` to `w`
    rcases H.hyp.four x w z m with a | a
    · -- `m` is near `[x, w]`: use the induction hypothesis or the axis
      have h1 : d x m + d m w ≤ d x w + (t + 2) := by linarith
      rcases H.hyp.four x y w m with b | b
      · exact (ih (t := t + 4) (by linarith) (by linarith)).trans (by linarith)
      · have hE' := hE
        obtain ⟨E₀, hE₀, rfl⟩ := hE'
        obtain ⟨m', h2, h3⟩ := hS.cax_quasiconvex hC.toEConst (hS.cax_of_ax hC.pos hy)
          (hS.cax_of_ax hC.pos hw) (m := m) (e := t + 4) (by linarith) (by linarith)
        replace h2 := hS.ax_of_cax hC.pos h2
        have t1 := df_tri H hρ0 (C := econes d n L) x y m
        have t2 := df_tri H hρ0 (C := econes d n L) y m' m
        have t3 := df_le_cone H hρ0 (C := econes d n L) hE hy h2
        have t4 := df_le H hρ0 (C := econes d n L) m' m
        rw [H.hyp.symm] at t4
        linarith
    · have h1 : d w m ≤ d w z + t + 2 := by linarith [H.hyp.nonneg m z]
      have t1 := df_tri H hρ0 (C := econes d n L) x y m
      have t2 := df_tri H hρ0 (C := econes d n L) y w m
      have t3 := df_le_cone H hρ0 (C := econes d n L) hE hy hw
      have t4 := df_le H hρ0 (C := econes d n L) w m
      linarith

/-- Coarse monotonicity along an original segment. -/
private theorem mono {x z m : Γ} (hm : d x m + d m z ≤ d x z + 2000)
    (hR : edc d n L ρ x z ≤ 100 * Δ * ρ) :
    edc d n L ρ x m ≤ edc d n L ρ x z + 300 * Δ := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have H := hS.lhyp
  have hρ0 : 0 < ρ := by linarith
  have key : ∀ c, Chain d ρ (econes d n L) x z c → c < edc d n L ρ x z + 1 →
      edc d n L ρ x m ≤ c + 300 * Δ - 1 := by
    intro c hc hlt
    obtain ⟨N, c', h1, h2⟩ := exists_ECN H hc
    have h3 := hS.emono_CN hC h1 m (t := 2000) (by norm_num) hm
    have h4 := h1.cost H
    have h5 : (N : ℝ) ≤ 50 * Δ + 1 := by
      by_contra hcon
      push Not at hcon
      have : 2 * ρ * (50 * Δ + 1) < 2 * ρ * N := by
        apply mul_lt_mul_of_pos_left hcon; linarith
      nlinarith
    linarith
  obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt (s := {c | Chain d ρ (econes d n L) x z c})
    ⟨_, .single x z⟩ (show sInf _ < edc d n L ρ x z + 1 by unfold edc df; linarith)
  linarith [key c hc hlt]

/-- Entry and exit estimates. -/
theorem entry_exit {E : Subgroup Γ} (_hE : IsEClass d n L E) {x z y₀ y₁ : Γ} (hy₀ : y₀ ∈ cax n d E)
    (hy₁ : y₁ ∈ cax n d E) (h : 1000 ≤ tw d x z y₀ y₁) : ∃ p ∈ cax n d E, ∃ q ∈ cax n d E,
      (∀ u ∈ cax n d E, d x p + d p u ≤ d x u + 1500) ∧
      (∀ u ∈ cax n d E, d z q + d q u ≤ d z u + 1500) ∧
      (∀ y ∈ cax n d E, ∀ y' ∈ cax n d E, tw d x z y y' ≤ d p q + 2000) ∧
      d x p + d p z ≤ d x z + 1500 := by
  have H := hS.lhyp
  have bd1 : BddBelow (Set.range fun u : cax n d E => pos d x z u) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact hS.pos_nonneg x z u⟩
  have bd2 : BddAbove (Set.range fun u : cax n d E => pos d x z u) :=
    ⟨d x z, by rintro _ ⟨u, rfl⟩; exact hS.pos_le x z u⟩
  have : Nonempty (cax n d E) := ⟨⟨y₀, hy₀⟩⟩
  obtain ⟨⟨y, hy⟩, hy1⟩ := exists_lt_of_ciInf_lt (show (⨅ u : cax n d E, pos d x z u) <
    (⨅ u : cax n d E, pos d x z u) + 1 by linarith)
  obtain ⟨⟨y', hy'⟩, hy1'⟩ := exists_lt_of_lt_ciSup (show (⨆ u : cax n d E, pos d x z u) - 1 <
    (⨆ u : cax n d E, pos d x z u) by linarith)
  have low : ∀ u ∈ cax n d E, pos d x z y - 1 ≤ pos d x z u := fun u hu => by
    have := ciInf_le bd1 ⟨u, hu⟩
    simp only at this hy1
    linarith
  have high : ∀ u ∈ cax n d E, pos d x z u ≤ pos d x z y' + 1 := fun u hu => by
    have := le_ciSup bd2 ⟨u, hu⟩
    simp only at this hy1'
    linarith
  have h1 := low y₀ hy₀
  have h2 := high y₁ hy₁
  unfold tw at h
  obtain ⟨m, p, a1, a2, a3, a4⟩ := hS.cexists_pass hC.toEConst hy hy' (p := x) (q := z)
    (t := pos d x z y + 2) le_rfl (by linarith)
  obtain ⟨m', q, b1, b2, b3, b4⟩ := hS.cexists_pass hC.toEConst hy hy' (p := x) (q := z)
    (t := pos d x z y' - 2) (by linarith) le_rfl
  rw [abs_le] at a2 b2
  refine ⟨p, a3, q, b3, fun u hu => ?_, fun u hu => ?_, fun u hu u' hu' => ?_, ?_⟩
  · have h3 := low u hu
    have t1 := H.hyp.tri x m p
    have t2 := H.hyp.tri p m u
    have t3 := H.hyp.tri x m z
    have e1 := H.hyp.symm p m
    have e2 := H.hyp.symm m z
    have e3 := H.hyp.symm u m
    have e4 := H.hyp.symm u z
    unfold pos at h3 a2
    rcases H.hyp.four x m z u with c | c <;> linarith
  · have h3 := high u hu
    have t1 := H.hyp.tri z m' q
    have t2 := H.hyp.tri q m' u
    have t3 := H.hyp.tri x m' z
    have e1 := H.hyp.symm q m'
    have e2 := H.hyp.symm m' z
    have e3 := H.hyp.symm u m'
    have e4 := H.hyp.symm u z
    unfold pos at h3 b2
    rcases H.hyp.four x m' z u with c | c <;> linarith
  · have h3 := low u hu
    have h4 := high u' hu'
    have t1 := H.hyp.tri x m m'
    have t2 := H.hyp.tri m p m'
    have t3 := H.hyp.tri p q m'
    have e1 := H.hyp.symm q m'
    unfold tw
    linarith
  · have t1 := H.hyp.tri x m p
    have t2 := H.hyp.tri p m z
    have e1 := H.hyp.symm p m
    linarith

/-- Lower bound on the angle after a full turn. -/
private theorem angle_mod {E : Subgroup Γ} (hE : IsEClass d n L E) {x w y₀ y₁ : Γ}
    (hy₀ : y₀ ∈ cax n d E)
    (hy₁ : y₁ ∈ cax n d E) (h : 11 * ρ ≤ tw d x w y₀ y₁)
    (hmin : edc d n L ρ x w ≤ edq d n L ρ x w + 1)
    (hR : edq d n L ρ x w + 1 ≤ 50 * Δ * ρ) {s : Γ} (hs : s ∈ rotE d n L E) :
    ∃ y ∈ cax n d E, ∃ y' ∈ cax n d E, 3 / 2 * ρ ≤ tw d x (s * w) y y' := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have H := hS.lhyp
  have hρ0 : 0 ≤ ρ := by linarith
  have hsE := rotE_le_axisSubgroup (d := d) (L := L) (hS.canon _ hE) hC.even hC.pos hs
  have axm : ∀ {u s : Γ}, u ∈ cax n d E → s ∈ axisSubgroup E → s * u ∈ cax n d E :=
    fun hu hs => hS.cax_of_ax hC.pos (hS.ax_mul_of_mem hs (hS.ax_of_cax hC.pos hu))
  obtain ⟨p, hp, q, hq, h1, h2, -, -⟩ := hS.entry_exit hC hE hy₀ hy₁ (by linarith)
  -- a chain of almost minimal cost uses the cone
  obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt (s := {c | Chain d ρ (econes d n L) x w c})
    ⟨_, .single x w⟩ (show sInf _ < edc d n L ρ x w + 1 by unfold edc df; linarith)
  obtain ⟨u, hu, u', hu', h3⟩ := hS.cut hC.toEConst (by linarith) hE (hS.ax_of_cax hC.pos hy₀)
    (hS.ax_of_cax hC.pos hy₁) h hc
  replace hu := hS.cax_of_ax hC.pos hu
  replace hu' := hS.cax_of_ax hC.pos hu'
  have n1 := df_nonneg H hρ0 (C := econes d n L) x u
  have n2 := df_nonneg H hρ0 (C := econes d n L) u' w
  have e0 := edc_symm (n := n) (L := L) H hρ0 u' w
  have b : 50 * Δ * ρ + 1 ≤ 100 * Δ * ρ := by nlinarith
  have m1 := hS.mono hC (x := x) (z := u) (m := p) (by linarith [h1 u hu]) (by linarith)
  have m2 := hS.mono hC (x := w) (z := u') (m := q) (by linarith [h2 u' hu']) (by linarith)
  -- the rotated lift is not much shorter
  have t1 := edc_tri (n := n) (L := L) H hρ0 x p (s * w)
  have t2 := edc_tri (n := n) (L := L) H hρ0 p (s * q) (s * w)
  have t3 := df_le H hρ0 (C := econes d n L) p (s * q)
  rw [edc_mul H hρ0, edc_symm H hρ0 q w] at t2
  have h4 := edq_le H hρ0 (x := x) (z := w) (rotE_le E hs)
  have h5 : 2 * ρ - 700 * Δ ≤ d p (s * q) := by linarith
  refine ⟨p, hp, s * q, axm hq hsE, ?_⟩
  have g1 := h1 (s * q) (axm hq hsE)
  have g2 := h2 (s⁻¹ * p) (axm hp (inv_mem hsE))
  have e1 : d (s * w) (s * q) = d w q := H.inv _ _ _
  have e2 : d (s * w) p = d w (s⁻¹ * p) := by
    have := H.inv s w (s⁻¹ * p)
    rwa [mul_inv_cancel_left] at this
  have e3 : d p (s * q) = d q (s⁻¹ * p) := by
    have := H.inv s q (s⁻¹ * p)
    rw [mul_inv_cancel_left] at this
    rw [← this, H.hyp.symm]
  rw [tw_eq, e1, e2]
  linarith

/-- For every class and every nonidentity rotation, projection differences are bounded by half its
displacement at any axis point plus `L`. -/
def ENrm (d : Γ → Γ → ℝ) (n : ℕ) (L : ℝ)
    (x z : Γ) : Prop := ∀ E, IsEClass d n L E → ∀ r ∈ rotE d n L E, r ≠ 1 → ∀ y ∈ cax n d E,
      ∀ y' ∈ cax n d E, ∀ p ∈ cax n d E, tw d x z y y' ≤ d p (r * p) / 2 + L

/-- If `d x w` is within `1` of minimal among relator lifts whose coned-off length is no greater
than that of `x,w`, then `ENrm` holds for `x,w`. -/
theorem nrm_of_min {x w : Γ} (hm : ∀ k ∈ rel d n L, edc d n L ρ x (k * w) ≤ edc d n L ρ x w →
    d x w ≤ d x (k * w) + 1) : ENrm d n L x w := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have H := hS.lhyp
  intro E hE r hr hr1 y hy y' hy' p hp
  by_contra hcon
  push Not at hcon
  have hrE := rotE_le_axisSubgroup (d := d) (L := L) (hS.canon _ hE) hC.even hC.pos hr
  have hR := hS.le_rot hC hE hr hr1 p
  obtain ⟨p₀, hp₀, q₀, hq₀, h1, h2, h3, h4⟩ := hS.entry_exit hC hE (x := x) (z := w) hy hy'
    (by linarith)
  have h5 := h3 y hy y' hy'
  have h6 := h2 p₀ hp₀
  have hR0 := hS.le_rot hC hE hr hr1 p₀
  have hRp : d p₀ (r * p₀) ≤ d p (r * p) + 50 := by
    obtain ⟨w', hw', j', -, h1⟩ := hp₀
    have hc : Commute r (w' ^ j') :=
      (hrE.2 w' hw'.mem (hS.toEStage.pow_ne_one_of_lox hC.τ_pos hw'.lox)).pow_right j'
    have := h1.disp_le H (by norm_num) hc p
    linarith
  obtain ⟨e, he, hrot⟩ := hS.axis_rot hC.toEConst hE hp₀ hq₀ hrE
  have heK : e ∈ rel d n L := by
    rcases he with rfl | rfl
    · exact rotE_le E hr
    · exact inv_mem (rotE_le E hr)
  have heE : e ∈ axisSubgroup E := by
    rcases he with rfl | rfl
    · exact hrE
    · exact inv_mem hrE
  have h7 := hS.rotate_le hC.toEConst (ρ := ρ) (by linarith) hE (hS.ax_of_cax hC.pos hy)
    (hS.ax_of_cax hC.pos hy') (x := x) (z := w) (by linarith) heE
  have h8 := hm e heK h7
  have t1 := H.hyp.tri x p₀ (e * w)
  have t2 := H.hyp.tri p₀ (e * q₀) (e * w)
  have e1 : d (e * q₀) (e * w) = d w q₀ := by rw [H.inv, H.hyp.symm]
  have e2 := H.hyp.symm q₀ p₀
  have e3 := H.hyp.symm p₀ w
  rcases abs_cases (d p₀ q₀ - d p₀ (r * p₀)) with ⟨f, f'⟩ | ⟨f, f'⟩ <;> rw [f] at hrot <;> linarith

/-- Existence of normalized lifts. -/
theorem exists_nrm (x z : Γ) : ∃ k ∈ rel d n L,
    edc d n L ρ x (k * z) ≤ edq d n L ρ x z + 1 ∧ ENrm d n L x (k * z) := by
  have H := hS.lhyp
  obtain ⟨k₀, hk₀, h0⟩ := eexists_lift (d := d) (n := n) (L := L) (ρ := ρ) x z one_pos
  have : Nonempty {k : Γ // k ∈ rel d n L ∧ edc d n L ρ x (k * z) ≤ edq d n L ρ x z + 1} :=
    ⟨⟨k₀, hk₀, h0.le⟩⟩
  obtain ⟨⟨k, hk, hk1⟩, hk2⟩ := exists_lt_of_ciInf_lt (show
    (⨅ k : {k : Γ // k ∈ rel d n L ∧ edc d n L ρ x (k * z) ≤ edq d n L ρ x z + 1}, d x (k * z)) <
    (⨅ k : {k : Γ // k ∈ rel d n L ∧ edc d n L ρ x (k * z) ≤ edq d n L ρ x z + 1}, d x (k * z)) + 1
    by linarith)
  refine ⟨k, hk, hk1, hS.nrm_of_min hC ?_⟩
  intro e heK h7
  have h8 := ciInf_le (f := fun k : {k : Γ // k ∈ rel d n L ∧
    edc d n L ρ x (k * z) ≤ edq d n L ρ x z + 1} => d x (k * z))
    ⟨0, by rintro _ ⟨k, rfl⟩; exact H.hyp.nonneg _ _⟩
    ⟨e * k, mul_mem heK hk, by rw [mul_assoc]; exact h7.trans hk1⟩
  simp only at h8 hk2
  rw [mul_assoc] at h8
  linarith

section Transfer

variable {D : EIx d n L → EIx d n L → EIx d n L → ℝ}
  (hD : ∀ x₀ : Γ, @Rot Γ (EIx d n L) _ (eixAction hS.lhyp) D (66 * Δ) (τ * n - 300 - 12 * Δ)
    (eixRot d n L) (.pt x₀))
include hD

omit hS hC hD in
/-- Lower bound on the angle after every rotation at `e`. -/
def ERA (D : EIx d n L → EIx d n L → EIx d n L → ℝ)
    (x w : Γ) (Θ : ℝ) (e : EIx d n L) : Prop :=
  ∀ s ∈ eixRot d n L e, Θ ≤ D e (.pt x) (.pt (s * w))

/-- Transport across a rotation. -/
private theorem transfer {x w r : Γ} {F : {E : Subgroup Γ // IsEClass d n L E}}
    (hr : r ∈ rotE d n L F.1)
    (hF : ERA D x w ρ (.cl F)) {Θ : ℝ} (hΘ : 66 * Δ < Θ) (E : {E : Subgroup Γ // IsEClass d n L E})
    (hE : ERA D x w Θ (.cl E)) : ∃ κ ∈ rel d n L,
      ERA D x (r * w) Θ (.cl (ecj hS.lhyp κ E)) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  let A : MulAction Γ (EIx d n L) := eixAction hS.lhyp
  have smul_pt : ∀ g p : Γ, g • (EIx.pt p : EIx d n L) = EIx.pt (g * p) := fun _ _ => rfl
  have smul_cl : ∀ (g : Γ) (E : {E : Subgroup Γ // IsEClass d n L E}),
      g • (EIx.cl E : EIx d n L) = EIx.cl (ecj hS.lhyp g E) := fun _ _ => rfl
  have h := hD x
  have npc : ∀ (p : Γ) (E : {E : Subgroup Γ // IsEClass d n L E}),
    (EIx.pt p : EIx d n L) ≠ .cl E := by simp
  have hfix : r • (EIx.cl F : EIx d n L) = .cl F := h.fix (.cl F) r hr
  have hfix' : r⁻¹ • (EIx.cl F : EIx d n L) = .cl F := h.fix (.cl F) r⁻¹ (inv_mem hr)
  by_cases hEF : E = F
  · subst hEF
    refine ⟨1, one_mem _, ?_⟩
    have e1 : (EIx.cl (ecj hS.lhyp 1 E) : EIx d n L) = .cl E :=
      (smul_cl 1 E).symm.trans (one_smul _ _)
    rw [e1]
    intro s hs
    rw [← mul_assoc]
    exact hE (s * r) (mul_mem hs hr)
  have hne : (EIx.cl E : EIx d n L) ≠ .cl F := by simpa using hEF
  have d1 := hF 1 (one_mem _)
  have d2 := hF r hr
  rw [one_mul] at d1
  have hEw := hE 1 (one_mem _)
  rw [one_mul] at hEw
  have t1 := h.tri (.cl F) (.pt x) (.cl E) (.pt w) (npc _ _) hne (npc _ _)
  by_cases hc : 66 * Δ < D (.cl F) (.pt x) (.cl E)
  · -- `F` lies between `x` and `E`
    refine ⟨r, rotE_le F.1 hr, ?_⟩
    rw [← smul_cl]
    have s1 := h.strong (.cl F) (.pt x) (.cl E) (npc _ _) hne (npc _ _) hc
    have g1 : 66 * Δ < D (.cl E) (.pt w) (.cl F) := by
      rw [h.symm _ _ _ (npc _ _) hne.symm, ← s1 (.pt w) (npc _ _)]
      linarith
    have s2 := h.strong (.cl E) (.pt w) (.cl F) (npc _ _) hne.symm (npc _ _) g1
    have e0 : D (.cl F) (.pt w) (.pt (r⁻¹ * x)) = D (.cl F) (.pt x) (.pt (r * w)) := by
      have := h.equiv r (.cl F) (.pt w) (.pt (r⁻¹ * x))
      rw [hfix, smul_pt, smul_pt, mul_inv_cancel_left, h.symm _ _ _ (npc _ _) (npc _ _)] at this
      exact this.symm
    have g2 : 66 * Δ < D (.cl F) (.pt (r⁻¹ * x)) (.cl E) := by
      rw [h.symm _ _ _ (npc _ _) hne, ← s2 (.pt (r⁻¹ * x)) (npc _ _), e0]
      linarith
    have s3 := h.strong (.cl F) (.pt (r⁻¹ * x)) (.cl E) (npc _ _) hne (npc _ _) g2
    intro s hs
    -- `s` is the conjugate of a rotation about `E`
    have hs' : r⁻¹ * s * r ∈ eixRot d n L (.cl E) := by
      have := h.conj r⁻¹ _ s hs
      rwa [inv_smul_smul, inv_inv] at this
    have e1 := h.equiv r (.cl E) (.pt (r⁻¹ * x)) (.pt (r⁻¹ * s * r * w))
    rw [smul_pt, smul_pt, mul_inv_cancel_left,
      show r * (r⁻¹ * s * r * w) = s * (r * w) by group] at e1
    rw [e1, s3 _ (npc _ _), ← s1 _ (npc _ _)]
    exact hE _ hs'
  · -- `E` lies between `x` and `F`
    push Not at hc
    refine ⟨1, one_mem _, ?_⟩
    rw [← smul_cl, one_smul]
    have g0 : 66 * Δ < D (.cl F) (.pt w) (.cl E) := by
      rw [h.symm _ _ _ (npc _ _) hne]
      linarith
    have s1 := h.strong (.cl F) (.pt w) (.cl E) (npc _ _) hne (npc _ _) g0
    have g1 : 66 * Δ < D (.cl E) (.pt x) (.cl F) := by
      rw [h.symm _ _ _ (npc _ _) hne.symm, ← s1 (.pt x) (npc _ _), h.symm _ _ _ (npc _ _) (npc _ _)]
      linarith
    have s2 := h.strong (.cl E) (.pt x) (.cl F) (npc _ _) hne.symm (npc _ _) g1
    have g2 : 66 * Δ < D (.cl F) (.pt (r * w)) (.cl E) := by
      rw [h.symm _ _ _ (npc _ _) hne, ← s2 (.pt (r * w)) (npc _ _)]
      linarith
    have s3 := h.strong (.cl F) (.pt (r * w)) (.cl E) (npc _ _) hne (npc _ _) g2
    intro s hs
    have key : ∀ v : Γ, D (.cl E) (.pt x) (.pt (s * v)) = D (.cl E) (.pt v) (.pt (s⁻¹ * x)) := by
      intro v
      have := h.equiv s (.cl E) (.pt (s⁻¹ * x)) (.pt v)
      rw [h.fix (.cl E) s hs, smul_pt, smul_pt, mul_inv_cancel_left] at this
      rw [this, h.symm _ _ _ (npc _ _) (npc _ _)]
    rw [key, s3 _ (npc _ _), ← s1 _ (npc _ _), ← key]
    exact hE s hs

end Transfer

section Crossing

variable {D : EIx d n L → EIx d n L → EIx d n L → ℝ}
  (hD : ∀ x₀ : Γ, @Rot Γ (EIx d n L) _ (eixAction hS.lhyp) D (66 * Δ) (τ * n - 300 - 12 * Δ)
    (eixRot d n L) (.pt x₀))
  (hD1 : ∀ (E : {E : Subgroup Γ // IsEClass d n L E}) (p q y y' : Γ), y ∈ cax n d E.1 →
    y' ∈ cax n d E.1 → tw d p q y y' - 12 * Δ ≤ D (.cl E) (.pt p) (.pt q))
  (hD2 : ∀ (E : {E : Subgroup Γ // IsEClass d n L E}) (p q : Γ) (c : ℝ), 0 ≤ c →
    c + 12 * Δ < D (.cl E) (.pt p) (.pt q) →
      ∃ y ∈ cax n d E.1, ∃ y' ∈ cax n d E.1, c < tw d p q y y')

omit hS hC in
/-- A lower angle bound at some representative modulo the relators. -/
def ECrs {δ : ℝ} (H : LHyp d δ)
    (D : EIx d n L → EIx d n L → EIx d n L → ℝ) (x w : Γ) (Θ : ℝ)
    (E : {E : Subgroup Γ // IsEClass d n L E}) : Prop :=
  ∃ κ ∈ rel d n L, ERA D x w Θ (.cl (ecj H κ E))

include hD in
/-- Crossings are transported across rotations. -/
private theorem transfer' {x w r : Γ} {F : {E : Subgroup Γ // IsEClass d n L E}}
    (hr : r ∈ rotE d n L F.1)
    (hF : ERA D x w ρ (.cl F)) {Θ : ℝ} (hΘ : 66 * Δ < Θ) (E : {E : Subgroup Γ // IsEClass d n L E})
    (hE : ECrs hS.lhyp D x w Θ E) : ECrs hS.lhyp D x (r * w) Θ E := by
  obtain ⟨κ, hκ, h⟩ := hE
  obtain ⟨κ', hκ', h'⟩ := hS.transfer hC hD hr hF hΘ _ h
  rw [ecj_ecj] at h'
  exact ⟨κ' * κ, mul_mem hκ' hκ, h'⟩

include hD hD1 in
/-- Comparison of crossings between near-minimal lifts. -/
private theorem crs_iff {x z : Γ} (hn : ENrm d n L x z)
    (hR : edq d n L ρ x z + 1 ≤ 50 * Δ * ρ) {Θ : ℝ}
    (hΘ : 66 * Δ < Θ) {k : Γ} (hk : k ∈ rel d n L) :
    edc d n L ρ x (k * z) ≤ edq d n L ρ x z + 1 → ∀ E : {E : Subgroup Γ // IsEClass d n L E},
      (ECrs hS.lhyp D x z Θ E ↔ ECrs hS.lhyp D x (k * z) Θ E) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  refine hS.relator_induction hC.toEConst hC.even (by linarith [hC.T_ge]) x (P := fun k =>
    k ∈ rel d n L → edc d n L ρ x (k * z) ≤ edq d n L ρ x z + 1 →
      ∀ E : {E : Subgroup Γ // IsEClass d n L E},
        (ECrs hS.lhyp D x z Θ E ↔ ECrs hS.lhyp D x (k * z) Θ E)) ?_ ?_ hk hk
  · intro _ _ E
    rw [one_mul]
  · rintro k F r hF hr hr1 ⟨y, hy, y', hy', h⟩ hP hk hmin E
    obtain ⟨p, hp⟩ := hS.cax_nonempty hC.toEConst hF
    have h1 := h p hp
    have h2 := hS.le_rot hC hF hr hr1 p
    have hrE := rotE_le_axisSubgroup (d := d) (L := L) (hS.canon _ hF) hC.even hC.pos hr
    have h3 : tw d (k * z) (k * x) y y' ≤ d p (r * p) / 2 + L := by
      have hr' : k⁻¹ * r * k ∈ rotE d n L (conjS k⁻¹ F) := by
        have := rotE_conj H hr k⁻¹
        rwa [inv_inv] at this
      have hr1' : k⁻¹ * r * k ≠ 1 := by
        intro e
        apply hr1
        have := congrArg (fun z => k * z * k⁻¹) e
        simpa [mul_assoc] using this
      have h4 := hn _ (hF.conjS H k⁻¹) _ hr' hr1' (k⁻¹ * y') ((cax_conjS_iff H).2 hy') (k⁻¹ * y)
        ((cax_conjS_iff H).2 hy) (k⁻¹ * p) ((cax_conjS_iff H).2 hp)
      have e1 : d (k⁻¹ * p) (k⁻¹ * r * k * (k⁻¹ * p)) = d p (r * p) := by
        rw [show k⁻¹ * r * k * (k⁻¹ * p) = k⁻¹ * (r * p) by group, H.inv]
      have e2 : tw d (k * z) (k * x) y y' = tw d x z (k⁻¹ * y') (k⁻¹ * y) := by
        rw [← tw_swap x z, ← H.tw_mul k z x (k⁻¹ * y) (k⁻¹ * y'), mul_inv_cancel_left,
          mul_inv_cancel_left]
      rw [e1] at h4
      rwa [e2]
    rw [tw_add x (k * z)] at h1
    have h5 : 11 * ρ ≤ tw d x (k * z) y y' := by linarith
    have hrK := rotE_le F hr
    have h6 := (hS.rotate_le hC.toEConst (ρ := ρ) (by linarith) hF (hS.ax_of_cax hC.pos hy)
      (hS.ax_of_cax hC.pos hy') h5 hrE).trans hmin
    have hRA : ERA D x (k * z) ρ (.cl ⟨F, hF⟩) := by
      intro s hs
      obtain ⟨y₁, h7, y₂, h8, h9⟩ := hS.angle_mod hC hF hy hy' h5
        (by rw [edq_rel_right H hρ0 hk]; exact hmin) (by rw [edq_rel_right H hρ0 hk]; exact hR) hs
      linarith [hD1 ⟨F, hF⟩ x (s * (k * z)) y₁ y₂ h7 h8]
    have h7 := hP (mul_mem hrK hk) (by rw [mul_assoc]; exact h6) E
    rw [h7, mul_assoc]
    refine ⟨fun h8 => ?_, fun h8 => hS.transfer' hC hD (F := ⟨F, hF⟩) hr hRA hΘ E h8⟩
    have h9 := hS.transfer' hC hD (F := ⟨F, hF⟩) (inv_mem hr) (w := r * (k * z)) (fun s hs => by
      rw [← mul_assoc]
      exact hRA (s * r) (mul_mem hs hr)) hΘ E h8
    rwa [inv_mul_cancel_left] at h9

include hD hD1 hD2 in
/-- Lower bound on the reduced angle of a normalized segment. -/
theorem ra_of_nrm {x z : Γ} (hn : ENrm d n L x z) {E : {E : Subgroup Γ // IsEClass d n L E}}
    {y y' : Γ} (hy : y ∈ cax n d E.1) (hy' : y' ∈ cax n d E.1) {c : ℝ} (hc : c ≤ tw d x z y y')
    (hc1 : c ≤ 400 * ρ) : ERA D x z (c - 100 * Δ) (.cl E) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  intro s hs
  by_cases hs1 : s = 1
  · rw [hs1, one_mul]
    linarith [hD1 E x z y y' hy hy']
  have hsE := rotE_le_axisSubgroup (d := d) (L := L) (hS.canon _ E.2) hC.even hC.pos hs
  obtain ⟨p, hp⟩ := hS.cax_nonempty hC.toEConst E.2
  have h1 := hS.le_rot hC E.2 hs hs1 p
  have hsinf := rotE_pow_ne_one (hS.canon _ E.2) hC.even hC.pos hs hs1
  obtain ⟨y₁, h2, y₂, h3, h4⟩ := hS.angle hC.toEConst hsE.1 (hsinf n hC.pos) hsinf z hp
  have h5 := hD1 E z (s * z) y₁ y₂ h2 h3
  have h6 : D (.cl E) (.pt x) (.pt z) ≤ d p (s * p) / 2 + L + 12 * Δ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y₃, h7, y₄, h8, h9⟩ := hD2 E x z (d p (s * p) / 2 + L) (by linarith) hcon
    linarith [hn E.1 E.2 s hs hs1 y₃ h7 y₄ h8 p hp]
  let A : MulAction Γ (EIx d n L) := eixAction hS.lhyp
  have t := (hD x).tri (.cl E) (.pt z) (.pt x) (.pt (s * z)) (by simp) (by simp) (by simp)
  have e := (hD x).symm (.cl E) (.pt z) (.pt x) (by simp) (by simp)
  linarith

include hD hD1 hD2 in
/-- For the given strong projection system and a normalised lift with
`edc ≤ edq + 1 ≤ 50 * Δ * ρ`, assume `ERA` at `E` at level `Θ ≥ 90 * ρ`. If both ends are at
quotient distance greater than `M + 2` from every axis point of `E` and `v` moves them by at most
`M`, then `ECrs` holds for its conjugate at level `Θ - 25 * ρ`. -/
theorem crs_image {x y : Γ} (hn : ENrm d n L x y) (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    (hR : edq d n L ρ x y + 1 ≤ 50 * Δ * ρ) {E : {E : Subgroup Γ // IsEClass d n L E}} {Θ : ℝ}
    (hΘ : 90 * ρ ≤ Θ) (hE : ERA D x y Θ (.cl E)) {M : ℝ}
    (hx : ∀ f ∈ cax n d E.1, M + 2 < edq d n L ρ x f)
    (hy : ∀ f ∈ cax n d E.1, M + 2 < edq d n L ρ y f)
    {v : Γ} (hvx : edq d n L ρ x (v * x) ≤ M) (hvy : edq d n L ρ y (v * y) ≤ M) :
    ECrs hS.lhyp D x y (Θ - 25 * ρ) (ecj hS.lhyp v E) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  let A : MulAction Γ (EIx d n L) := eixAction hS.lhyp
  have h := hD x
  -- a closed 4-gon with shortest sides
  obtain ⟨k₁, hk₁, a1⟩ := eexists_lift (d := d) (n := n) (L := L) (ρ := ρ) y (v * y) one_pos
  obtain ⟨k₃, hk₃, a3⟩ := eexists_lift (d := d) (n := n) (L := L) (ρ := ρ) (k₁ * (v * x)) x one_pos
  rw [edq_rel_left H hρ0 hk₁, edq_symm H hρ0] at a3
  obtain ⟨l₁, hl₁, l₂, hl₂, l₃, hl₃, b1, b2, b3, b4⟩ := hS.four_cycle hC x hk₃ y (k₁ * (v * y))
    (k₁ * (v * x))
  rw [edc_mul H hρ0, edc_mul H hρ0, edc_symm H hρ0 y x] at b3
  obtain ⟨α, hα⟩ : ∃ α, α = l₃ * k₁ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = l₂ * k₁ := ⟨_, rfl⟩
  have hαK : α ∈ rel d n L := hα ▸ mul_mem hl₃ hk₁
  have hβK : β ∈ rel d n L := hβ ▸ mul_mem hl₂ hk₁
  rw [← mul_assoc l₂ k₁ (v * y), ← hβ] at b2 b3
  rw [← mul_assoc l₃ k₁ (v * x), ← hα] at b3 b4
  -- the image of the segment under `α * v` is a normalised shortest segment
  have hn' : ENrm d n L (α * (v * x)) (α * (v * y)) := by
    intro F hF r hr hr1 y₁ hy₁ y₂ hy₂ p hp
    have e1 := H.tw_mul (α * v) x y ((α * v)⁻¹ * y₁) ((α * v)⁻¹ * y₂)
    rw [mul_inv_cancel_left, mul_inv_cancel_left, mul_assoc, mul_assoc] at e1
    have hr' := rotE_conj H hr (α * v)⁻¹
    have hr1' : (α * v)⁻¹ * r * (α * v)⁻¹⁻¹ ≠ 1 := by
      intro e
      apply hr1
      have := congrArg (fun z => (α * v) * z * (α * v)⁻¹) e
      simpa [mul_assoc] using this
    have h4 := hn _ (hF.conjS H (α * v)⁻¹) _ hr' hr1' _ ((cax_conjS_iff H).2 hy₁) _
      ((cax_conjS_iff H).2 hy₂) _ ((cax_conjS_iff H).2 hp)
    have e2 : d ((α * v)⁻¹ * p) ((α * v)⁻¹ * r * (α * v)⁻¹⁻¹ * ((α * v)⁻¹ * p)) = d p (r * p) := by
      rw [show (α * v)⁻¹ * r * (α * v)⁻¹⁻¹ * ((α * v)⁻¹ * p) = (α * v)⁻¹ * (r * p) by group, H.inv]
    rw [e2] at h4
    rwa [e1]
  have hq : edq d n L ρ (α * (v * x)) (α * (v * y)) = edq d n L ρ x y := by
    rw [edq_mul H hρ0, edq_mul H hρ0]
  have hRA : ERA D (α * (v * x)) (α * (v * y)) Θ (.cl (ecj H (α * v) E)) := by
    intro s hs
    have hs' : (α * v)⁻¹ * s * (α * v) ∈ eixRot d n L (.cl E) := by
      have := rotE_conj H hs (α * v)⁻¹
      have e : conjS (α * v)⁻¹ (ecj H (α * v) E).1 = E.1 := by
        have := congrArg Subtype.val (ecj_ecj H (α * v)⁻¹ (α * v) E)
        rwa [inv_mul_cancel, ecj_one] at this
      rw [e, inv_inv] at this
      exact this
    have e1 := h.equiv (α * v) (.cl E) (.pt x) (.pt ((α * v)⁻¹ * s * (α * v) * y))
    have e2 : (α * v) • (EIx.pt x : EIx d n L) = .pt (α * (v * x)) :=
      congrArg EIx.pt (mul_assoc _ _ _)
    have e3 : (α * v) • (EIx.pt ((α * v)⁻¹ * s * (α * v) * y) : EIx d n L) =
        .pt (s * (α * (v * y))) := congrArg EIx.pt (by group)
    rw [e2, e3] at e1
    exact (hE _ hs').trans e1.symm.le
  have hkβ : β * α⁻¹ ∈ rel d n L := mul_mem hβK (inv_mem hαK)
  have eβ : β * α⁻¹ * (α * (v * y)) = β * (v * y) := by group
  obtain ⟨κ, hκ, hG⟩ := (hS.crs_iff hC hD hD1 hn' (by rw [hq]; exact hR) (Θ := Θ) (by linarith) hkβ
    (by rw [eβ, hq, edc_symm H hρ0]; exact b3.trans hmin) (ecj H (α * v) E)).1
    ⟨1, one_mem _, by rwa [ecj_one]⟩
  rw [eβ] at hG
  set G := ecj H κ (ecj H (α * v) E) with hGdef
  have hG' : G = ecj H (κ * α) (ecj H v E) := by rw [hGdef, ecj_ecj, ecj_ecj, mul_assoc]
  -- the short sides are far from the cone
  have short : ∀ {p q : Γ}, edc d n L ρ p q ≤ M + 1 → (∀ u ∈ cax n d G.1, M + 1 < edc d n L ρ p u) →
      D (.cl G) (.pt p) (.pt q) ≤ 12 * ρ := by
    intro p q hpq hfar
    by_contra hcon
    push Not at hcon
    obtain ⟨y₁, c1, y₂, c2, c3⟩ := hD2 G p q (11 * ρ) (by linarith) (by linarith)
    have : M + 1 + 2 * ρ ≤ edc d n L ρ p q := le_df_of_chain fun c hc => by
      obtain ⟨u, hu, u', hu', c4⟩ := hS.cut hC.toEConst (by linarith) G.2 (hS.ax_of_cax hC.pos c1)
        (hS.ax_of_cax hC.pos c2) c3.le hc
      linarith [hfar u (hS.cax_of_ax hC.pos hu), df_nonneg H hρ0 (C := econes d n L) u' q]
    linarith
  have far : ∀ (z : Γ) {γ : Γ}, γ ∈ rel d n L → (∀ f ∈ cax n d E.1, M + 2 < edq d n L ρ z f) →
      ∀ u ∈ cax n d G.1, M + 1 < edc d n L ρ (γ * (v * z)) u := by
    intro z γ hγ hz u hu
    rw [hG', ecj_ecj, mem_cax_ecj] at hu
    have h1 := hz _ hu
    have h2 := edq_le_edc (n := n) (L := L) H hρ0 (γ * (v * z)) u
    rw [edq_rel_left H hρ0 hγ] at h2
    have h3 : edq d n L ρ (v * z) u = edq d n L ρ z ((κ * α * v)⁻¹ * u) := by
      have e1 := edq_rel_right (n := n) (L := L) H hρ0 (inv_mem (mul_mem hκ hαK)) (v * z) u
      have e2 := edq_mul (n := n) (L := L) H hρ0 v z ((κ * α * v)⁻¹ * u)
      rw [show v * ((κ * α * v)⁻¹ * u) = (κ * α)⁻¹ * u by group] at e2
      rw [← e1, e2]
    linarith
  have d1 := short (b4.trans a3.le |>.trans (by linarith)) (far x hαK hx)
  have d2 : D (.cl G) (.pt (β * (v * y))) (.pt (l₁ * y)) ≤ 12 * ρ :=
    short (by rw [edc_symm H hρ0]; exact b2.trans a1.le |>.trans (by linarith)) (far y hβK hy)
  have hRA' : ERA D x (l₁ * y) (Θ - 25 * ρ) (.cl G) := by
    intro s hs
    have h1 := hG s hs
    have t1 := h.tri (.cl G) (.pt (α * (v * x))) (.pt x) (.pt (s * (β * (v * y)))) (by simp)
      (by simp) (by simp)
    have t2 := h.tri (.cl G) (.pt x) (.pt (s * (l₁ * y))) (.pt (s * (β * (v * y)))) (by simp)
      (by simp) (by simp)
    have e1 := h.equiv s (.cl G) (.pt (l₁ * y)) (.pt (β * (v * y)))
    rw [h.fix (.cl G) s hs, h.symm _ (.pt (l₁ * y)) _ (by simp) (by simp)] at e1
    have e2 : D (.cl G) (.pt (s * (l₁ * y))) (.pt (s * (β * (v * y)))) =
        D (.cl G) (.pt (β * (v * y))) (.pt (l₁ * y)) := e1
    linarith
  refine (hS.crs_iff hC hD hD1 hn hR (by linarith) hl₁ (b1.trans hmin) _).2
    ⟨κ * α, mul_mem hκ hαK, ?_⟩
  rw [← hG']
  exact hRA'

end Crossing

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

variable {Γ : Type*} [Group Γ]

/-- **A finite subgroup normalised by `h` lies in `elemOf h`.** Every element of a finite subgroup
`F` with `h F h⁻¹ ⊆ F` commutes with a positive power of `h`. -/
private theorem mem_elemOf_of_finite_normalized {F : Subgroup Γ} [Finite F] {h : Γ}
    (hF : ∀ f ∈ F, h * f * h⁻¹ ∈ F) {f : Γ} (hf : f ∈ F) : f ∈ elemOf h := by
  have hmem : ∀ j : ℕ, h ^ j * f * (h ^ j)⁻¹ ∈ F := by
    intro j
    induction j with
    | zero => simpa using hf
    | succ j ih =>
      have := hF _ ih
      rw [pow_succ', mul_inv_rev]
      have e : h * h ^ j * f * ((h ^ j)⁻¹ * h⁻¹) = h * (h ^ j * f * (h ^ j)⁻¹) * h⁻¹ := by group
      rw [e]
      exact this
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => (⟨h ^ j * f * (h ^ j)⁻¹, hmem j⟩ : F))
  have he' : h ^ i * f * (h ^ i)⁻¹ = h ^ j * f * (h ^ j)⁻¹ := congrArg Subtype.val he
  have key : ∀ {a b : ℕ}, a < b → h ^ a * f * (h ^ a)⁻¹ = h ^ b * f * (h ^ b)⁻¹ →
      f ∈ elemOf h := by
    intro a b hab e
    refine ⟨b - a, by omega, Or.inl ?_⟩
    have hb : h ^ b = h ^ a * h ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [hb] at e
    have e2 := congrArg (fun z => (h ^ a)⁻¹ * z * h ^ a) e
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_rev] at e2
    have e3 : f = h ^ (b - a) * f * (h ^ (b - a))⁻¹ := by
      simpa [mul_assoc] using e2
    calc f * h ^ (b - a) * f⁻¹ = h ^ (b - a) * f * (h ^ (b - a))⁻¹ * h ^ (b - a) * f⁻¹ := by
          rw [← e3]
      _ = h ^ (b - a) := by group
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact key h1 he'
  · exact key h1 he'.symm

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

/-- In an `EStage` with `0 < n` and `0 < τ`, if the commutator `g h g⁻¹ h⁻¹` lies in `elemOf h`,
then `g` does. -/
theorem EStage.mem_elemOf_of_comm (hS : EStage n L Δ τ d) (hn : 0 < n) (hτ : 0 < τ) {g h : Γ}
    (hc : g * h * g⁻¹ * h⁻¹ ∈ elemOf h) : g ∈ elemOf h := by
  have : g * h * g⁻¹ ∈ elemOf h := by
    have := (elemOf h).mul_mem hc (mem_elemOf_self h)
    simpa using this
  exact hS.mem_elemOf_of_conj hn hτ this

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

variable {Γ : Type*} [Group Γ]

/-- The subgroup generated by `x`, `y x y⁻¹` and `y² x y⁻²`. -/
def conjThree (x y : Γ) : Subgroup Γ :=
  Subgroup.closure {x, y * x * y⁻¹, y ^ 2 * x * (y ^ 2)⁻¹}

/-- If `x` and `y` satisfy the third tame law, conjugation by `y` maps `conjThree x y` into
itself. -/
private theorem conj_mem_conjThree {x y : Γ}
    (h3 : y ^ 3 * x * (y ^ 3)⁻¹ = (y * x * y⁻¹) * x⁻¹ * (y ^ 2 * x * (y ^ 2)⁻¹))
    {f : Γ} (hf : f ∈ conjThree x y) : y * f * y⁻¹ ∈ conjThree x y := by
  have hx : x ∈ conjThree x y := Subgroup.subset_closure (by simp)
  have hx1 : y * x * y⁻¹ ∈ conjThree x y := Subgroup.subset_closure (by simp)
  have hx2 : y ^ 2 * x * (y ^ 2)⁻¹ ∈ conjThree x y := Subgroup.subset_closure (by simp)
  induction hf using Subgroup.closure_induction with
  | mem f hf =>
    rcases hf with rfl | rfl | rfl
    · exact hx1
    · have e : y * (y * x * y⁻¹) * y⁻¹ = y ^ 2 * x * (y ^ 2)⁻¹ := by
        simp only [pow_two, mul_inv_rev, mul_assoc]
      rw [e]; exact hx2
    · have e : y * (y ^ 2 * x * (y ^ 2)⁻¹) * y⁻¹ = y ^ 3 * x * (y ^ 3)⁻¹ := by
        simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
      rw [e, h3]
      exact mul_mem (mul_mem hx1 (inv_mem hx)) hx2
  | one => simp
  | mul a b _ _ iha ihb =>
    have e : y * (a * b) * y⁻¹ = (y * a * y⁻¹) * (y * b * y⁻¹) := by group
    rw [e]; exact mul_mem iha ihb
  | inv a _ iha =>
    have e : y * a⁻¹ * y⁻¹ = (y * a * y⁻¹)⁻¹ := by group
    rw [e]; exact inv_mem iha

/-- **Even replacement of the cyclic case of overlap.** If `x` and `y` satisfy the third tame law
and `x`, `y x y⁻¹`, `y² x y⁻²` generate a finite subgroup, then `x` normalises a power of `y`. -/
theorem mem_elemOf_of_conjThree {x y : Γ}
    (h3 : y ^ 3 * x * (y ^ 3)⁻¹ = (y * x * y⁻¹) * x⁻¹ * (y ^ 2 * x * (y ^ 2)⁻¹))
    [Finite (conjThree x y)] : x ∈ elemOf y :=
  mem_elemOf_of_finite_normalized (fun _ hf => conj_mem_conjThree h3 hf)
    (Subgroup.subset_closure (by simp))

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

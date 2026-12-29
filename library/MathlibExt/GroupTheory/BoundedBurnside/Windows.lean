/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Motions
import Mathlib.Tactic

/-!
# Long segments in the quotient distance
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

structure Scale (n : ℕ) (L Δ τ ρ : ℝ) : Prop extends SConst n L Δ τ ρ where
  large : 1000000000 * L ≤ Δ
  long : 1000000 * L * ρ ≤ τ * n
  small : τ * (10 * ρ) ≤ L / 4

namespace Stage

variable (hS : Stage n L Δ τ d) (hC : SConst n L Δ τ ρ)
include hS hC

theorem dc_insert {x y m : Γ} (hm : d x m + d m y ≤ d x y + 20) :
    dc d n L ρ x m + dc d n L ρ m y ≤ dc d n L ρ x y + 5 * ρ := by
  have h1 : 10 * Δ ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  exact (hS.insertion hC.toConst h1 (C := {E | IsClass d n L E}) (fun _ h => h) hm).trans
    (by linarith [hC.rho_ge])

theorem dc_point {x y : Γ} {t : ℝ} (ht : 5 ≤ t) (hty : t ≤ dc d n L ρ x y) :
    ∃ m, d x m + d m y ≤ d x y + 1 ∧ t ≤ dc d n L ρ x m ∧ dc d n L ρ x m ≤ t + 10 := by
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  let B := {m | d x m + d m y ≤ d x y + 1 ∧ t ≤ dc d n L ρ x m}
  have : Nonempty B := ⟨⟨y, by linarith [H.hyp.self y], hty⟩⟩
  obtain ⟨⟨m, hm, h1⟩, h2⟩ := exists_lt_of_ciInf_lt (show
    (⨅ w : B, d x w) < (⨅ w : B, d x w) + 1 by linarith)
  refine ⟨m, hm, h1, ?_⟩
  have h3 := df_le (C := {E | IsClass d n L E}) H hρ x m
  obtain ⟨w, hw, hw'⟩ := hS.geo x y (d x m - 3) (by linarith)
    (by linarith [H.hyp.nonneg m y])
  rw [abs_le] at hw
  have h4 : dc d n L ρ x w < t := by
    by_contra! h
    have h5 := ciInf_le (f := fun z : B => d x z) ⟨0,
      by rintro _ ⟨z, rfl⟩; exact H.hyp.nonneg _ _⟩ ⟨w, hw', h⟩
    simp only at h2 h5
    linarith
  have h5 := H.hyp.close hw' hm
  rw [abs_of_nonpos (by linarith)] at h5
  linarith [dc_tri (n := n) (L := L) H hρ x w m,
    df_le (C := {E | IsClass d n L E}) H hρ w m]

theorem long_tw {x y a b : Γ} (hab : d x a + d a b + d b y ≤ d x y + 5)
    {E : AxisId d n L} {u v : Γ} (hu : u ∈ ax d E.1) (hv : v ∈ ax d E.1)
    (ht : 100 * ρ < tw d a b u v) : ∃ p ∈ ax d E.1, ∃ q ∈ ax d E.1,
      99 * ρ ≤ tw d x y p q ∧ ∃ m, d a m + d m b ≤ d a b + 1 ∧ d m p ≤ 357 := by
  have H := hS.lhyp.hyp
  have hρ := hC.rho_ge
  unfold tw at ht
  obtain ⟨m, p, h1, h2, hp, h3⟩ := hS.exists_pass hC.toConst E.2 hu hv
    (p := a) (q := b) (t := pos d a b u + 2) le_rfl (by linarith)
  obtain ⟨m', q, h4, h5, hq, h6⟩ := hS.exists_pass hC.toConst E.2 hu hv
    (p := a) (q := b) (t := pos d a b v - 2) (by linarith) le_rfl
  refine ⟨p, hp, q, hq, ?_, m, h1, h3⟩
  rw [abs_le] at h2 h5
  have c1 : d x p ≤ d x a + d a m + 357 := by linarith [H.tri x a m, H.tri x m p]
  have c2 : d y q ≤ d b y + d m' b + 357 := by
    linarith [H.tri y b m', H.tri y m' q, H.symm y b, H.symm b m']
  rw [tw_eq]
  linarith [H.tri x p y, H.tri x q y, H.symm p y, H.symm q y]

theorem visible_of_tw {x y : Γ} (hn : Nrm d n L x y)
    (hmin : dc d n L ρ x y ≤ dq d n L ρ x y + 1) (hR : dq d n L ρ x y + 1 ≤ 50 * Δ * ρ)
    {E : AxisId d n L} {p q : Γ} (hp : p ∈ ax d E.1) (hq : q ∈ ax d E.1)
    (ht : 99 * ρ ≤ tw d x y p q) (hx : 1000 * L * ρ + 2 < coord ρ x E)
    (hy : 1000 * L * ρ + 2 < coord ρ y E) : Visible hS.lhyp ρ x y E := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  obtain ⟨D, hD, hD1, hD2⟩ := hS.exists_rot hC.toConst (by linarith [hC.T_ge])
  have hr := hS.ra_of_nrm hC hD hD1 hD2 hn (E := E) hp hq ht (by linarith)
  intro g hg
  obtain ⟨k, hk, h⟩ := hS.crs_image hC hD hD1 hD2 hn hmin hR (by linarith) hr
    (fun _ hu => hx.trans_le (hS.coord_le hC (E := E) x hu))
    (fun _ hu => hy.trans_le (hS.coord_le hC (E := E) y hu)) hg.1 hg.2
  have h1 := h 1 (one_mem _)
  rw [one_mul] at h1
  obtain ⟨u, hu, v, hv, h2⟩ := hD2 (cj hS.lhyp k (cj hS.lhyp g E)) x y (30 * ρ)
    (by linarith) (by linarith)
  exact ⟨k, hk, u, hu, v, hv, h2.le⟩

theorem coord_window {x y a b m : Γ} (hab : d x a + d a b + d b y ≤ d x y + 5)
    (hm : d a m + d m b ≤ d a b + 1) (hmin : dc d n L ρ x y ≤ dq d n L ρ x y + 1)
    {E : AxisId d n L} {p : Γ} (hp : p ∈ ax d E.1) (hmp : d m p ≤ 357) :
    dc d n L ρ x a - 15 * ρ ≤ coord ρ x E ∧ coord ρ x E ≤ dc d n L ρ x b + 6 * ρ := by
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  have Hq := hS.dq_hyp hC
  have bnd := dq_le_dc (n := n) (L := L) H hρ
  have h1 : dq d n L ρ m p ≤ 357 := ((bnd m p).trans (df_le H hρ m p)).trans hmp
  have h2 := hS.dc_insert hC (x := x) (y := y) (m := a) (by linarith [H.hyp.tri a b y])
  have h3 := hS.dc_insert hC (x := x) (y := b) (m := m)
    (by linarith [H.hyp.tri x a m, H.hyp.tri x b y])
  have h4 := hS.dc_insert hC (x := a) (y := y) (m := m)
    (by linarith [H.hyp.tri x a y, H.hyp.tri m b y])
  have h5 := hS.coord_le hC (E := E) x hp
  have h6 := hS.coord_le hC (E := E) y hp
  have h7 := Hq.tri y m p
  rw [Hq.symm y m] at h7
  constructor
  · linarith only [h1, h2, h4, h6, h7, hmin, hS.coord_pair hC x y E, hC.rho_ge,
      bnd m y, (Hq.nonneg a m).trans (bnd a m)]
  · linarith only [h1, h3, h5, Hq.tri x m p, bnd x m, (Hq.nonneg m b).trans (bnd m b), hC.rho_ge]

end Stage

def Rigid (d : Γ → Γ → ℝ) (n : ℕ) (L ρ : ℝ) (x y : Γ) : Prop :=
  let small := Moves d n L ρ (200 * L * ρ) x y
  (∀ g h, small g → small h → ∃ k ∈ rel d n L, g * h = k * (h * g)) ∧
  (∀ u, small u → u ^ n ∈ rel d n L → u ∈ rel d n L)

namespace Stage

variable (hS : Stage n L Δ τ d) (hC : Scale n L Δ τ ρ)
include hS hC

theorem window_free {x y a b : Γ} (hmin : dc d n L ρ x y ≤ dq d n L ρ x y + 1)
    (ha : d x a + d a y ≤ d x y + 1) (hb : d x b + d b y ≤ d x y + 1)
    (hd : Δ * ρ - 10 ≤ d a b) (hf : ConeFree d n L ρ a b) : Rigid d n L ρ x y := by
  have hρ := hC.rho_ge
  have hp := hC.prod
  have hρ0 : 0 ≤ ρ := by linarith
  have bnd := dq_le_dc (n := n) (L := L) hS.lhyp hρ0
  have key : ∀ {m g : Γ}, d x m + d m y ≤ d x y + 1 → Moves d n L ρ (200 * L * ρ) x y g →
      dq d n L ρ m (g * m) + 1 ≤ 300 * L * ρ := by
    intro m g hm hg
    have he := hS.dc_insert hC.toSConst (x := x) (y := y) (m := m) (by linarith)
    have h1 : dq d n L ρ x m + dq d n L ρ m y ≤ dq d n L ρ x y + 6 * ρ := by
      linarith [bnd x m, bnd m y]
    have h2 := (hS.dq_hyp hC.toSConst).convex hg.1 hg.2
      (dq_mul hS.lhyp hρ0 g x m) (dq_mul hS.lhyp hρ0 g y m) h1
    linarith
  have h1 : 1000 * (300 * L * ρ) + 1000 * ρ ≤ d a b := by
    linarith [mul_le_mul_of_nonneg_right hC.large hρ0]
  have h2 : 1000 * (300 * L * ρ) + 1000 * ρ ≤ τ * n := by linarith [hC.long]
  exact ⟨fun g h hg hh => hS.overlap_coneFree hC.toSConst hf (key ha hg) (key hb hg)
      (key ha hh) (key hb hh) h1,
    fun u hm hu => hS.torsion_coneFree hC.toSConst hf hu (key ha hm) (key hb hm) h1 h2⟩

theorem window {x y : Γ} (hn : Nrm d n L x y)
    (hmin : dc d n L ρ x y ≤ dq d n L ρ x y + 1) (hR : dq d n L ρ x y + 1 ≤ 50 * Δ * ρ)
    (hl : 9 * Δ * ρ ≤ dq d n L ρ x y) (t : ℝ) (ht : 2 * Δ * ρ ≤ t) (ht' : t ≤ 6 * Δ * ρ) :
    Rigid d n L ρ x y ∨ ∃ E : AxisId d n L, Visible hS.lhyp ρ x y E ∧
      t - 15 * ρ ≤ coord ρ x E ∧ coord ρ x E ≤ t + Δ * ρ + 7 * ρ := by
  have H := hS.lhyp
  have C := hC.toSConst
  have hρ := C.rho_ge
  have hp := C.prod
  have hρ0 : 0 ≤ ρ := by linarith
  have hΔ := mul_le_mul_of_nonneg_right hC.large hρ0
  have hxy := dq_le_dc (n := n) (L := L) H hρ0 x y
  obtain ⟨a, ha, ha1, ha2⟩ := hS.dc_point C (x := x) (y := y) (t := t) (by linarith) (by linarith)
  obtain ⟨b, hb, hb1, hb2⟩ := hS.dc_point C (x := x) (y := y) (t := t + Δ * ρ)
    (by linarith) (by linarith)
  have hd : Δ * ρ - 10 ≤ d a b := by
    linarith [dc_tri (n := n) (L := L) H hρ0 x a b, df_le (C := {E | IsClass d n L E}) H hρ0 a b]
  by_cases hf : ConeFree d n L ρ a b
  · exact .inl (hS.window_free hC hmin ha hb hd hf)
  right
  unfold ConeFree at hf
  push Not at hf
  obtain ⟨E, hE, u, hu, v, hv, h⟩ := hf
  have hc := H.hyp.close ha hb
  have horder : d x a ≤ d x b := by
    by_contra! hw
    rw [abs_of_pos (by linarith)] at hc
    have h1 := hS.dc_insert C (x := x) (y := a) (m := b) (by linarith [H.hyp.symm b a])
    have h2 := (hS.dq_hyp C).nonneg b a
    linarith only [h1, h2, dq_le_dc (n := n) (L := L) H hρ0 b a, ha2, hb1, hΔ, hp, hρ]
  rw [abs_of_nonpos (by linarith)] at hc
  have hab : d x a + d a b + d b y ≤ d x y + 5 := by linarith
  let A : AxisId d n L := ⟨E, hE⟩
  obtain ⟨p, h1, q, h2, h3, m, h4, h5⟩ := hS.long_tw C hab (E := A) hu hv h
  obtain ⟨lo, hi⟩ := hS.coord_window C hab h4 hmin (E := A) h1 h5
  refine ⟨A, hS.visible_of_tw C hn hmin hR h1 h2 h3 ?_ ?_, by linarith, by linarith⟩
  · linarith only [ha1, lo, ht, hΔ, hp, hρ]
  · linarith only [hS.coord_pair C x y A, hb2, hi, ht', hl, hΔ, hp, hρ]

theorem rigid_of_nrm {x y : Γ} (hn : Nrm d n L x y)
    (hmin : dc d n L ρ x y ≤ dq d n L ρ x y + 1) (hR : dq d n L ρ x y + 1 ≤ 50 * Δ * ρ)
    (hl : 9 * Δ * ρ ≤ dq d n L ρ x y) : Rigid d n L ρ x y := by
  have C := hC.toSConst
  have hρ := C.rho_ge
  have hp := C.prod
  have hΔ := mul_le_mul_of_nonneg_right hC.large (show 0 ≤ ρ by linarith)
  rcases hS.window hC hn hmin hR hl (2 * Δ * ρ) le_rfl (by linarith) with h | ⟨E, he, -, h1⟩
  · exact h
  rcases hS.window hC hn hmin hR hl (6 * Δ * ρ) (by linarith) le_rfl with h | ⟨F, hf, h2, -⟩
  · exact h
  have hd : 5000 * L * ρ ≤ |coord ρ x E - coord ρ x F| := by
    exact le_abs.mpr (.inr (by linarith))
  have hd' := hd
  rw [abs_sub_comm] at hd'
  have hne : ∀ k ∈ rel d n L, E ≠ cj hS.lhyp k F := by
    intro k hk e
    rw [e, hS.coord_rel C hk, sub_self, abs_zero] at hd
    linarith
  constructor
  · intro g h hg hh
    have hk := hS.fixed_pair C (hS.fixed_comm C hmin he hf hd hg hh)
      (hS.fixed_comm C hmin hf he hd' hg hh) hne
    have hk' := (rel_normal (n := n) (L := L) hS.lhyp).conj_mem _ hk (h * g)
    exact ⟨_, hk', by group⟩
  · intro u hm hu
    exact hS.fixed_pair C (hS.fixed_torsion C hmin he hf hd hm hu)
      (hS.fixed_torsion C hmin hf he hd' hm hu) hne

end Stage

end MathlibExt.GroupTheory.BoundedBurnside

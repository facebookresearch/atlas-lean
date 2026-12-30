/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Positions
import Mathlib.Tactic

/-!
# Small displacements in the presence of two crossed axes
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

def Moves (d : Γ → Γ → ℝ) (n : ℕ) (L ρ M : ℝ) (x y g : Γ) : Prop :=
  dq d n L ρ x (g * x) ≤ M ∧ dq d n L ρ y (g * y) ≤ M

def Visible {δ : ℝ} (H : LHyp d δ) (ρ : ℝ) (x y : Γ) (E : AxisId d n L) : Prop :=
  ∀ g, Moves d n L ρ (1000 * L * ρ) x y g → Crossed H ρ x y (cj H g E)

noncomputable def displacement {δ : ℝ} (H : LHyp d δ) (ρ : ℝ) (x g : Γ) (E : AxisId d n L) : ℝ :=
  coord ρ x (cj H g E) - coord ρ x E

namespace Stage

variable (hS : Stage n L Δ τ d) (hC : SConst n L Δ τ ρ)
include hS hC

theorem _root_.MathlibExt.GroupTheory.BoundedBurnside.Moves.mul {x y g h : Γ} {M N : ℝ}
    (hg : Moves d n L ρ M x y g) (hh : Moves d n L ρ N x y h) :
    Moves d n L ρ (M + N) x y (g * h) := by
  have key : ∀ z, dq d n L ρ z (g * z) ≤ M → dq d n L ρ z (h * z) ≤ N →
      dq d n L ρ z (g * h * z) ≤ M + N := by
    intro z h1 h2
    have t := (hS.dq_hyp hC).tri z (g * z) (g * (h * z))
    rw [dq_mul hS.lhyp (by linarith [hC.rho_ge] : 0 ≤ ρ)] at t
    rw [mul_assoc]; linarith
  exact ⟨key x hg.1 hh.1, key y hg.2 hh.2⟩

omit hS hC in
theorem _root_.MathlibExt.GroupTheory.BoundedBurnside.Moves.mono {x y g : Γ} {M N : ℝ}
    (hg : Moves d n L ρ M x y g) (h : M ≤ N) : Moves d n L ρ N x y g :=
  ⟨hg.1.trans h, hg.2.trans h⟩

omit hS in
theorem _root_.MathlibExt.GroupTheory.BoundedBurnside.SConst.prod : 10000 * ρ ≤ L * ρ := by
  exact mul_le_mul_of_nonneg_right hC.L_ge (by linarith [hC.rho_ge])

theorem visible_crossed {x y : Γ} {E : AxisId d n L} (he : Visible hS.lhyp ρ x y E) :
    Crossed hS.lhyp ρ x y E := by
  have ht : Moves d n L ρ (1000 * L * ρ) x y 1 := by
    simp only [Moves, one_mul, (hS.dq_hyp hC).self]
    constructor <;> linarith [hC.rho_ge, hC.prod]
  simpa only [cj_one] using he 1 ht

theorem shift_add {x y : Γ} (hmin : dc d n L ρ x y ≤ dq d n L ρ x y + 1)
    {E F : AxisId d n L} (he : Visible hS.lhyp ρ x y E) (hf : Visible hS.lhyp ρ x y F)
    (hd : 5000 * L * ρ ≤ |coord ρ x E - coord ρ x F|) {g h : Γ}
    (hg : Moves d n L ρ (1000 * L * ρ) x y g) (hh : Moves d n L ρ (1000 * L * ρ) x y h)
    (hgh : Moves d n L ρ (1000 * L * ρ) x y (g * h)) :
    |displacement hS.lhyp ρ x (g * h) E - displacement hS.lhyp ρ x g E -
      displacement hS.lhyp ρ x h E| ≤ 6 := by
  have h1 := hS.visible_crossed hC he
  have h2 := hS.visible_crossed hC hf
  have h3 := he _ hgh
  rw [← cj_cj] at h3
  have h4 := hS.parallel_shift hC hmin h1 h2 (he _ hg) (hf _ hg)
    (by linarith [hg.1, hC.prod, hC.rho_ge])
  have h5 : 2 * dq d n L ρ x (g * x) < |coord ρ x (cj hS.lhyp h E) - coord ρ x F| := by
    have t := abs_sub_le (coord ρ x E) (coord ρ x (cj hS.lhyp h E)) (coord ρ x F)
    rw [abs_sub_comm (coord ρ x E) (coord ρ x (cj hS.lhyp h E))] at t
    linarith only [t, hd, hg.1, hh.1, hS.coord_move hC x h E, hC.prod, hC.rho_ge]
  have h6 := hS.parallel_shift hC hmin (he _ hh) h2 h3 (hf _ hg) h5
  rw [abs_le] at h4 h6 ⊢
  unfold displacement
  rw [← cj_cj]
  constructor <;> linarith only [h4, h6]

theorem fixed_comm {x y : Γ} (hmin : dc d n L ρ x y ≤ dq d n L ρ x y + 1)
    {E F : AxisId d n L} (he : Visible hS.lhyp ρ x y E) (hf : Visible hS.lhyp ρ x y F)
    (hd : 5000 * L * ρ ≤ |coord ρ x E - coord ρ x F|) {g h : Γ}
    (hg : Moves d n L ρ (200 * L * ρ) x y g) (hh : Moves d n L ρ (200 * L * ρ) x y h) :
    Fixes hS.lhyp ((h * g)⁻¹ * (g * h)) E := by
  have b : 200 * L * ρ + 200 * L * ρ ≤ 1000 * L * ρ := by linarith [hC.rho_ge, hC.prod]
  have b' : 200 * L * ρ ≤ 1000 * L * ρ := by linarith [hC.rho_ge, hC.prod]
  have hgh := (hg.mul hS hC hh).mono b
  have hhg := (hh.mul hS hC hg).mono b
  have a := hS.shift_add hC hmin he hf hd (hg.mono b') (hh.mono b') hgh
  have c := hS.shift_add hC hmin he hf hd (hh.mono b') (hg.mono b') hhg
  rw [abs_le] at a c
  unfold displacement at a c
  obtain ⟨k, hk, heq⟩ := hS.same_coord hC hmin (he _ hgh) (he _ hhg)
    (by rw [abs_lt]; constructor <;> linarith only [a, c, hC.rho_ge])
  have hK := (rel_normal (n := n) (L := L) hS.lhyp).conj_mem _ hk (h * g)⁻¹
  refine ⟨_, hK, ?_⟩
  rw [cj_cj, show (h * g)⁻¹ * k * (h * g)⁻¹⁻¹ * ((h * g)⁻¹ * (g * h)) =
    (h * g)⁻¹ * (k * (g * h)) by group, ← cj_cj, ← cj_cj _ k, heq, cj_cj, inv_mul_cancel, cj_one]

private theorem pow_moves {x y u : Γ} (hu : u ^ n ∈ rel d n L)
    (hm : Moves d n L ρ (200 * L * ρ) x y u) (i : ℕ) :
    Moves d n L ρ (200 * L * ρ + i * (10 * ρ)) x y (u ^ (2 ^ i : ℕ)) := by
  have H : LHyp (dq d n L ρ) (10 * ρ) :=
    ⟨hS.dq_hyp hC, dq_mul hS.lhyp (by linarith [hC.rho_ge])⟩
  have key : ∀ (g : Γ), g ^ n ∈ rel d n L → ∀ p,
      dq d n L ρ p (g ^ 2 * p) ≤ dq d n L ρ p (g * p) + 10 * ρ := by
    intro g hg p
    have h := H.hyp.torsion (H.homog g p) hC.odd.pos (by
      simp only [zpow_zero, one_mul, zpow_natCast]
      rw [dq_rel_right hS.lhyp (by linarith [hC.rho_ge]) hg, H.hyp.self])
    simpa only [zpow_zero, one_mul, zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      zpow_natCast] using h
  induction i with
  | zero => simpa using hm
  | succ i ih =>
    have hk : (u ^ (2 ^ i : ℕ)) ^ n ∈ rel d n L := by
      rw [← pow_mul, mul_comm, pow_mul]; exact pow_mem hu _
    rw [pow_succ, pow_mul, Nat.cast_succ]
    exact ⟨by linarith [ih.1, key _ hk x], by linarith [ih.2, key _ hk y]⟩

theorem fixed_torsion {x y : Γ} (hmin : dc d n L ρ x y ≤ dq d n L ρ x y + 1)
    {E F : AxisId d n L} (he : Visible hS.lhyp ρ x y E) (hf : Visible hS.lhyp ρ x y F)
    (hd : 5000 * L * ρ ≤ |coord ρ x E - coord ρ x F|) {u : Γ}
    (hm : Moves d n L ρ (200 * L * ρ) x y u) (hu : u ^ n ∈ rel d n L) : Fixes hS.lhyp u E := by
  have hρ := hC.rho_ge
  have hp := hC.prod
  have hL := hC.L_ge
  let I := ⌈L⌉₊
  have hI : L ≤ I := Nat.le_ceil _
  have hI' : (I : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have bound : ∀ i ≤ I, Moves d n L ρ (1000 * L * ρ) x y (u ^ (2 ^ i : ℕ)) := by
    intro i hi
    apply (hS.pow_moves hC hu hm i).mono
    have h : (i : ℝ) ≤ I := by exact_mod_cast hi
    linarith [mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ L + 1 by linarith)
      (show 0 ≤ ρ by linarith)]
  have hm' : Moves d n L ρ (1000 * L * ρ) x y u := hm.mono (by linarith)
  suffices |displacement hS.lhyp ρ x u E| < ρ from
    hS.same_coord hC hmin (he u hm') (hS.visible_crossed hC he) this
  by_contra! h
  have growth : ∀ i ≤ I, (2 : ℝ) ^ i * (ρ - 6) + 6 ≤
      |displacement hS.lhyp ρ x (u ^ (2 ^ i : ℕ)) E| := by
    intro i
    induction i with
    | zero => simpa using fun _ : 0 ≤ I => h
    | succ i ih =>
      intro hi
      have hi' := Nat.le_of_succ_le hi
      specialize ih hi'
      have h2 := bound (i + 1) hi
      rw [pow_succ (2 : ℕ), pow_mul, sq (u ^ (2 ^ i : ℕ))] at h2 ⊢
      have ha := hS.shift_add hC hmin he hf hd (bound _ hi') (bound _ hi') h2
      rw [abs_le] at ha
      rw [pow_succ]
      rcases le_abs.mp ih with h | h
      · exact le_abs.mpr (.inl (by linarith))
      · exact le_abs.mpr (.inr (by linarith))
  have h16 : 16 ≤ I := by exact_mod_cast (show (16 : ℝ) ≤ I by linarith)
  have hg : (2000 : ℝ) * I ≤ (2 : ℝ) ^ I := by
    suffices ∀ j : ℕ, 16 ≤ j → (2000 : ℝ) * j ≤ (2 : ℝ) ^ j from this I h16
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [show (16 : ℝ) ≤ j by exact_mod_cast hj]
  have h1 := (growth I le_rfl).trans ((hS.coord_move hC x (u ^ (2 ^ I : ℕ)) E).trans
    (bound I le_rfl).1)
  have h2 := mul_le_mul_of_nonneg_right (show 2000 * L ≤ (2 : ℝ) ^ I by linarith)
    (show 0 ≤ ρ - 6 by linarith)
  linarith [mul_le_mul_of_nonneg_right hρ (show 0 ≤ L by linarith)]

end Stage

end MathlibExt.GroupTheory.BoundedBurnside

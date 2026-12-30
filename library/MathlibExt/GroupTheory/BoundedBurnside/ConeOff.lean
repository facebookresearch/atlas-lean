/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Relators
import Mathlib.Tactic

/-!
# Coning off the axes of a stage
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ} {C C' : Set (Subgroup Γ)}

-- Ordinary steps cost `d`; an additional step of cost `2 * ρ` is allowed
-- between points on a common axis indexed by `C`.
inductive Chain (d : Γ → Γ → ℝ) (ρ : ℝ) (C : Set (Subgroup Γ)) : Γ → Γ → ℝ → Prop
  | nil (x : Γ) : Chain d ρ C x x 0
  | step {x y : Γ} {c : ℝ} (z : Γ) (h : Chain d ρ C x y c) : Chain d ρ C x z (c + d y z)
  | cone {x y z : Γ} {c : ℝ} {E : Subgroup Γ} (hE : E ∈ C) (hy : y ∈ ax d E) (hz : z ∈ ax d E)
      (h : Chain d ρ C x y c) : Chain d ρ C x z (c + 2 * ρ)

-- Infimum of chain costs.
noncomputable def df (d : Γ → Γ → ℝ) (ρ : ℝ) (C : Set (Subgroup Γ)) (x z : Γ) : ℝ :=
  sInf {c | Chain d ρ C x z c}

theorem Chain.trans {x y z : Γ} {c c' : ℝ} (h : Chain d ρ C x y c) (h' : Chain d ρ C y z c') :
    Chain d ρ C x z (c + c') := by
  induction h' with
  | nil => rwa [add_zero]
  | step z _ ih => rw [← add_assoc]; exact .step z ih
  | cone hE hy hz _ ih => rw [← add_assoc]; exact .cone hE hy hz ih

theorem Chain.single (x z : Γ) : Chain d ρ C x z (d x z) := by
  simpa using Chain.step z (.nil (d := d) (ρ := ρ) (C := C) x)

theorem Chain.single_cone {x z : Γ} {E : Subgroup Γ} (hE : E ∈ C) (hx : x ∈ ax d E)
    (hz : z ∈ ax d E) : Chain d ρ C x z (2 * ρ) := by
  simpa using Chain.cone hE hx hz (.nil (d := d) (ρ := ρ) (C := C) x)

theorem Chain.symm {δ : ℝ} (H : LHyp d δ) {x z : Γ} {c : ℝ} (h : Chain d ρ C x z c) :
    Chain d ρ C z x c := by
  induction h with
  | nil => exact .nil x
  | @step y c z _ ih =>
    rw [add_comm, H.hyp.symm]
    exact (Chain.single z y).trans ih
  | cone hE hy hz _ ih =>
    rw [add_comm]
    exact (Chain.single_cone hE hz hy).trans ih

theorem Chain.mono (hC : C ⊆ C') {x z : Γ} {c : ℝ} (h : Chain d ρ C x z c) :
    Chain d ρ C' x z c := by
  induction h with
  | nil => exact .nil x
  | step z _ ih => exact .step z ih
  | cone hE hy hz _ ih => exact .cone (hC hE) hy hz ih

theorem Chain.mul {δ : ℝ} (H : LHyp d δ) (g : Γ) (hg : ∀ E ∈ C, conjS g E ∈ C) {x z : Γ} {c : ℝ}
    (h : Chain d ρ C x z c) : Chain d ρ C (g * x) (g * z) c := by
  induction h with
  | nil => exact .nil _
  | @step y c z _ ih =>
    have := Chain.step (g * z) ih
    rwa [H.inv] at this
  | cone hE hy hz _ ih =>
    exact .cone (hg _ hE) ((mem_ax_conjS H).2 hy) ((mem_ax_conjS H).2 hz) ih

-- Splitting a chain at a specified cone.
theorem Chain.split (E : Subgroup Γ) {x z : Γ} {c : ℝ} (h : Chain d ρ C x z c) :
    Chain d ρ (C \ {E}) x z c ∨ ∃ (u u' : Γ) (c₁ c₂ : ℝ), u ∈ ax d E ∧ u' ∈ ax d E ∧ E ∈ C ∧
      Chain d ρ C x u c₁ ∧ Chain d ρ C u' z c₂ ∧ c = c₁ + 2 * ρ + c₂ := by
  induction h with
  | nil => exact .inl (.nil x)
  | @step y c z h ih =>
    rcases ih with ih | ⟨u, u', c₁, c₂, h1, h2, h3, h4, h5, rfl⟩
    · exact .inl (.step z ih)
    · exact .inr ⟨u, u', c₁, c₂ + d y z, h1, h2, h3, h4, .step z h5, by ring⟩
  | @cone y z c E' hE hy hz h ih =>
    by_cases hEE : E' = E
    · subst hEE
      exact .inr ⟨y, z, c, 0, hy, hz, hE, h, .nil z, by ring⟩
    · rcases ih with ih | ⟨u, u', c₁, c₂, h1, h2, h3, h4, h5, rfl⟩
      · exact .inl (.cone ⟨hE, hEE⟩ hy hz ih)
      · exact .inr ⟨u, u', c₁, c₂ + 2 * ρ, h1, h2, h3, h4, .cone hE hy hz h5, by ring⟩

section Basic

variable {δ : ℝ} (H : LHyp d δ) (hρ : 0 ≤ ρ)
include H hρ

theorem Chain.nonneg {x z : Γ} {c : ℝ} (h : Chain d ρ C x z c) : 0 ≤ c := by
  induction h with
  | nil => exact le_rfl
  | step z _ ih => exact add_nonneg ih (H.hyp.nonneg _ _)
  | cone _ _ _ _ ih => linarith

theorem df_le_of_chain {x z : Γ} {c : ℝ} (h : Chain d ρ C x z c) : df d ρ C x z ≤ c :=
  csInf_le ⟨0, fun _ h => h.nonneg H hρ⟩ h

omit H hρ in
theorem le_df_of_chain {x z : Γ} {b : ℝ} (h : ∀ c, Chain d ρ C x z c → b ≤ c) :
    b ≤ df d ρ C x z := le_csInf ⟨_, .single x z⟩ h

theorem df_nonneg (x z : Γ) : 0 ≤ df d ρ C x z := le_df_of_chain fun _ h => h.nonneg H hρ

theorem df_le (x z : Γ) : df d ρ C x z ≤ d x z := df_le_of_chain H hρ (.single x z)

theorem df_le_cone {x z : Γ} {E : Subgroup Γ} (hE : E ∈ C) (hx : x ∈ ax d E) (hz : z ∈ ax d E) :
    df d ρ C x z ≤ 2 * ρ := df_le_of_chain H hρ (.single_cone hE hx hz)

theorem df_self (x : Γ) : df d ρ C x x = 0 :=
  le_antisymm (df_le_of_chain H hρ (.nil x)) (df_nonneg H hρ x x)

theorem df_tri (x y z : Γ) : df d ρ C x z ≤ df d ρ C x y + df d ρ C y z := by
  have h1 : ∀ c, Chain d ρ C x y c → df d ρ C x z - c ≤ df d ρ C y z := fun c h =>
    le_df_of_chain fun c' h' => by linarith [df_le_of_chain H hρ (h.trans h')]
  have h2 : df d ρ C x z - df d ρ C y z ≤ df d ρ C x y :=
    le_df_of_chain fun c h => by linarith [h1 c h]
  linarith

theorem df_symm (x z : Γ) : df d ρ C x z = df d ρ C z x :=
  le_antisymm (le_df_of_chain fun _ h => df_le_of_chain H hρ (h.symm H))
    (le_df_of_chain fun _ h => df_le_of_chain H hρ (h.symm H))

theorem df_mono (hC : C ⊆ C') (x z : Γ) : df d ρ C' x z ≤ df d ρ C x z :=
  le_df_of_chain fun _ h => df_le_of_chain H hρ (h.mono hC)

theorem df_mul (hg : ∀ g : Γ, ∀ E ∈ C, conjS g E ∈ C) (g x z : Γ) :
    df d ρ C (g * x) (g * z) = df d ρ C x z := by
  have h1 : ∀ g x z : Γ, df d ρ C (g * x) (g * z) ≤ df d ρ C x z := fun g x z =>
    le_df_of_chain fun _ h => df_le_of_chain H hρ (h.mul H g (hg g))
  refine le_antisymm (h1 g x z) ?_
  have := h1 g⁻¹ (g * x) (g * z)
  rwa [inv_mul_cancel_left, inv_mul_cancel_left] at this

omit H hρ in
-- Lower bounds from functions on the vertices.
theorem le_df {F : Γ → ℝ} (h1 : ∀ y z, F z - F y ≤ d y z)
    (h2 : ∀ E ∈ C, ∀ y ∈ ax d E, ∀ z ∈ ax d E, F z - F y ≤ 2 * ρ) (x z : Γ) :
    F z - F x ≤ df d ρ C x z := by
  refine le_df_of_chain fun c h => ?_
  induction h with
  | nil => simp
  | @step y c z _ ih => linarith [h1 y z]
  | cone hE hy hz _ ih => linarith [h2 _ hE _ hy _ hz]

end Basic

-- Symmetric truncation for nonnegative `b`.
noncomputable def clamp (s b : ℝ) : ℝ := max (-b) (min b s)

theorem clamp_lip {s s' b b' D : ℝ} (h1 : s' - s ≤ D) (h2 : b' - b ≤ D) (h3 : b - b' ≤ D)
    : clamp s' b' - clamp s b ≤ D := by
  unfold clamp
  rcases max_cases (-b') (min b' s') with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
    rcases max_cases (-b) (min b s) with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
    rcases min_cases b' s' with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
    rcases min_cases b s with ⟨f, f'⟩ | ⟨f, f'⟩ <;> linarith

namespace Stage

variable (hS : Stage n L Δ τ d) (hC : Const n L Δ τ) (hρ : 10 * Δ ≤ ρ)
include hS hC hρ

-- Insertion of a point with small excess in the original metric.
theorem insertion (hCl : ∀ E ∈ C, IsClass d n L E) {p q m : Γ}
    (hm : d p m + d m q ≤ d p q + 20) :
    df d ρ C p m + df d ρ C m q ≤ df d ρ C p q + (4 * ρ + 1000) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have H := hS.lhyp
  have hρ0 : 0 ≤ ρ := by linarith
  set B : Γ → ℝ := fun u => max 0 (df d ρ C m u - (2 * ρ + 500)) with hB
  have hB0 : ∀ u, 0 ≤ B u := fun u => le_max_left _ _
  have hBl : ∀ u v, B v - B u ≤ df d ρ C u v := by
    intro u v
    have t := df_tri H hρ0 (C := C) m u v
    have n := df_nonneg H hρ0 (C := C) u v
    simp only [hB]
    rcases max_cases 0 (df d ρ C m v - (2 * ρ + 500)) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rcases max_cases 0 (df d ρ C m u - (2 * ρ + 500)) with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      rw [a, b] <;> linarith
  have hsy := df_symm H hρ0 (C := C)
  -- the Lipschitz function
  have key := le_df (C := C) (ρ := ρ) (d := d)
    (F := fun u => clamp (pos d p q u - pos d p q m) (B u)) (fun y z => by
      have t1 := H.hyp.tri p y z
      have t2 := H.hyp.tri q z y
      have e := H.hyp.symm z y
      refine clamp_lip ?_ ((hBl y z).trans (df_le H hρ0 y z)) ?_
      · unfold pos; linarith
      · refine (hBl z y).trans ?_
        rw [hsy]
        exact df_le H hρ0 y z) (by
    intro E hE y hy z hz
    have hc := df_le_cone H hρ0 (C := C) hE hy hz
    have b1 := (hBl y z).trans hc
    have b2 := hBl z y
    rw [hsy z y] at b2
    replace b2 := b2.trans hc
    by_cases hσ : pos d p q z - pos d p q y ≤ 2 * ρ
    · exact clamp_lip (by linarith) b1 b2
    push Not at hσ
    obtain ⟨t, ht⟩ : ∃ t, t = max (pos d p q y + 2) (min (pos d p q m) (pos d p q z - 2)) :=
      ⟨_, rfl⟩
    have ht1 : pos d p q y + 2 ≤ t := by rw [ht]; exact le_max_left _ _
    have ht2 : t ≤ pos d p q z - 2 := by
      rw [ht]; exact max_le (by linarith) (min_le_right _ _)
    obtain ⟨w, w', w1, w2, w3, w4⟩ := hS.exists_pass hC (hCl E hE) hy hz ht1 ht2
    have c1 := H.hyp.close hm (w1.trans (by linarith) : _ ≤ d p q + 20)
    rw [abs_le] at w2
    have hpm : |d p m - pos d p q m| ≤ 10 := by
      have t1 := H.hyp.tri p m q
      have e := H.hyp.symm m q
      rw [abs_le]; unfold pos; constructor <;> linarith
    rw [abs_le] at hpm
    have hmw : d m w ≤ |pos d p q m - t| + 33 := by
      have : |d p m - d p w| ≤ |pos d p q m - t| + 11 := by
        rcases abs_cases (d p m - d p w) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
          rcases abs_cases (pos d p q m - t) with ⟨b, b'⟩ | ⟨b, b'⟩ <;> rw [a, b] <;> linarith
      linarith
    have hBb : ∀ u ∈ ax d E, B u ≤ max 0 (|pos d p q m - t| - 100) := by
      intro u hu
      have t1 := df_tri H hρ0 (C := C) m w u
      have t2 := df_tri H hρ0 (C := C) w w' u
      have t3 := df_le_cone H hρ0 (C := C) hE w3 hu
      have t4 := df_le H hρ0 (C := C) m w
      have t5 := df_le H hρ0 (C := C) w w'
      exact max_le_max le_rfl (by linarith)
    have B1 := hBb y hy
    have B2 := hBb z hz
    have B3 := hB0 y
    have B4 := hB0 z
    rcases le_total (pos d p q m) (pos d p q y + 2) with hcase | hcase
    · have : t = pos d p q y + 2 := by
        rw [ht]; exact max_eq_left ((min_le_left _ _).trans hcase)
      rw [this, abs_of_nonpos (by linarith)] at B1 B2
      simp only [clamp]
      rcases max_cases 0 (-(pos d p q m - (pos d p q y + 2)) - 100) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
        rw [a] at B1 B2 <;>
      rcases max_cases (-B z) (min (B z) (pos d p q z - pos d p q m)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
      rcases max_cases (-B y) (min (B y) (pos d p q y - pos d p q m)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      rcases min_cases (B z) (pos d p q z - pos d p q m) with ⟨i, i'⟩ | ⟨i, i'⟩ <;>
      rcases min_cases (B y) (pos d p q y - pos d p q m) with ⟨j, j'⟩ | ⟨j, j'⟩ <;> linarith
    · rcases le_total (pos d p q m) (pos d p q z - 2) with hcase' | hcase'
      · have : t = pos d p q m := by
          rw [ht, min_eq_left hcase']; exact max_eq_right hcase
        rw [this, sub_self, abs_zero, max_eq_left (by norm_num)] at B1 B2
        have e1 : B y = 0 := le_antisymm B1 B3
        have e2 : B z = 0 := le_antisymm B2 B4
        rw [e1, e2]
        simp only [clamp, neg_zero, max_eq_left (min_le_left _ _), sub_self]
        linarith
      · have : t = pos d p q z - 2 := by
          rw [ht, min_eq_right hcase']; exact max_eq_right (by linarith)
        rw [this, abs_of_nonneg (by linarith)] at B1 B2
        simp only [clamp]
        rcases max_cases 0 (pos d p q m - (pos d p q z - 2) - 100) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
          rw [a] at B1 B2 <;>
        rcases max_cases (-B z) (min (B z) (pos d p q z - pos d p q m)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
        rcases max_cases (-B y) (min (B y) (pos d p q y - pos d p q m)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        rcases min_cases (B z) (pos d p q z - pos d p q m) with ⟨i, i'⟩ | ⟨i, i'⟩ <;>
        rcases min_cases (B y) (pos d p q y - pos d p q m) with ⟨j, j'⟩ | ⟨j, j'⟩ <;> linarith) p q
  -- its values at the ends
  have t1 := H.hyp.tri p m q
  have e1 := H.hyp.symm m q
  have e2 := H.hyp.symm p m
  have e3 := H.hyp.symm p q
  have t2 := H.hyp.tri m p q
  have f1 := df_le H hρ0 (C := C) m p
  have f2 := df_le H hρ0 (C := C) m q
  have g1 : df d ρ C p m - (2 * ρ + 500) ≤ - clamp (pos d p q p - pos d p q m) (B p) := by
    rw [hsy p m]
    have hBp : B p ≤ pos d p q m := by
      refine max_le (hS.pos_nonneg p q m) ?_
      unfold pos; linarith
    have hp0 : pos d p q p = 0 := by unfold pos; rw [H.hyp.self]; linarith
    have : df d ρ C m p - (2 * ρ + 500) ≤ B p := le_max_right _ _
    rw [hp0, zero_sub, clamp, max_eq_left]
    · linarith
    · exact (min_le_right _ _).trans (by linarith)
  have g2 : df d ρ C m q - (2 * ρ + 500) ≤ clamp (pos d p q q - pos d p q m) (B q) := by
    have hBq : B q ≤ pos d p q q - pos d p q m := by
      have : pos d p q q = d p q := by unfold pos; rw [H.hyp.self]; ring
      rw [this]
      refine max_le (by linarith [hS.pos_le p q m]) ?_
      unfold pos; linarith
    have : df d ρ C m q - (2 * ρ + 500) ≤ B q := le_max_right _ _
    rw [clamp, min_eq_left hBq]
    exact this.trans (le_max_right _ _)
  linarith

-- Lower bound on cost through a strongly crossed cone.
theorem cut {E : Subgroup Γ} (hE : IsClass d n L E) {x z y y' : Γ} (hy : y ∈ ax d E)
    (hy' : y' ∈ ax d E) (h : 11 * ρ ≤ tw d x z y y') {c : ℝ}
    (hc : Chain d ρ {E | IsClass d n L E} x z c) : ∃ u ∈ ax d E, ∃ u' ∈ ax d E,
      df d ρ {E | IsClass d n L E} x u + 2 * ρ + df d ρ {E | IsClass d n L E} u' z ≤ c := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have H := hS.lhyp
  have hρ0 : 0 ≤ ρ := by linarith
  rcases hc.split E with hc | ⟨u, u', c₁, c₂, h1, h2, -, h3, h4, rfl⟩
  · -- the chain avoids the cone: it is much longer
    have hsub : {E | IsClass d n L E} \ {E} ⊆ {E : Subgroup Γ | IsClass d n L E} := Set.sdiff_subset
    have hcl : ∀ F ∈ {E : Subgroup Γ | IsClass d n L E} \ {E}, IsClass d n L F := fun F hF => hF.1
    obtain ⟨m, m', a1, a2, a3, a4⟩ := hS.exists_pass hC hE hy hy' (p := x) (q := z)
      (t := pos d x z y + 2) le_rfl (by unfold tw at h; linarith)
    obtain ⟨w, w', b1, b2, b3, b4⟩ := hS.exists_pass hC hE hy hy' (p := x) (q := z)
      (t := pos d x z y' - 2) (by unfold tw at h; linarith) le_rfl
    unfold tw at h
    rw [abs_le] at a2 b2
    have k1 := H.hyp.close a1 b1
    have t1 := H.hyp.tri x m z
    have k2 : d m w ≤ d x w - d x m + 3 := by
      rcases abs_cases (d x m - d x w) with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a] at k1 <;> linarith
    have i1 := hS.insertion hC hρ hcl (p := x) (q := z) (m := m) (by linarith)
    have i2 := hS.insertion hC hρ hcl (p := m) (q := z) (m := w) (by linarith)
    have low := le_df (C := {E | IsClass d n L E} \ {E}) (ρ := ρ) (d := d)
      (F := fun u => (d u m' - d u w') / 2) (fun u v => by
        have t1 := H.hyp.tri v u m'
        have t2 := H.hyp.tri u v w'
        have e := H.hyp.symm v u
        linarith) (fun F hF u hu v hv => by
        have := hS.tw_le_of_ne hC hE hF.1 (fun e => hF.2 e.symm) a3 b3 hu hv
        rw [tw_eq] at this
        linarith) m w
    have t2 := H.hyp.tri m w w'
    have t3 := H.hyp.tri m w' w
    have t4 := H.hyp.tri w m' m
    have t5 := H.hyp.tri x m w
    have e1 := H.hyp.symm w' w
    have e2 := H.hyp.symm m' m
    have e3 := H.hyp.symm w m
    refine ⟨m', a3, w', b3, ?_⟩
    have f1 := df_le_of_chain H hρ0 hc
    have f2 := df_mono H hρ0 hsub x m
    have f3 := df_mono H hρ0 hsub w z
    have f4 := df_tri H hρ0 (C := {E | IsClass d n L E}) x m m'
    have f5 := df_tri H hρ0 (C := {E | IsClass d n L E}) w' w z
    have f6 := df_le H hρ0 (C := {E | IsClass d n L E}) m m'
    have f7 := df_le H hρ0 (C := {E | IsClass d n L E}) w' w
    linarith
  · exact ⟨u, h1, u', h2, by linarith [df_le_of_chain H hρ0 h3, df_le_of_chain H hρ0 h4]⟩

-- Comparison after rotating one endpoint.
theorem rotate_le {E : Subgroup Γ} (hE : IsClass d n L E) {x z y y' r : Γ} (hy : y ∈ ax d E)
    (hy' : y' ∈ ax d E) (h : 11 * ρ ≤ tw d x z y y') (hr : r ∈ E) :
    df d ρ {E | IsClass d n L E} x (r * z) ≤ df d ρ {E | IsClass d n L E} x z := by
  have H := hS.lhyp
  have hρ0 : 0 ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge]
  refine le_df_of_chain fun c hc => ?_
  obtain ⟨u, hu, u', hu', h1⟩ := hS.cut hC hρ hE hy hy' h hc
  have t1 := df_tri H hρ0 (C := {E | IsClass d n L E}) x u (r * z)
  have t2 := df_tri H hρ0 (C := {E | IsClass d n L E}) u (r * u') (r * z)
  have t3 := df_le_cone H hρ0 (C := {E | IsClass d n L E}) hE hu
    (hS.ax_mul (fun _ hs _ ht => hS.class_commute hC hE hs ht) hu' hr)
  have e := df_mul H hρ0 (C := {E | IsClass d n L E}) (fun g E hE => hE.conjS H g) r u' z
  linarith

omit hC hρ in
-- If `d y z + d x w ≤ d x y + d z w`, some `m` is almost on a geodesic from `x` to `y` (error 1)
-- and almost on one from `z` to `w` (error 12).
theorem exists_center (x y z w : Γ) (h : d y z + d x w ≤ d x y + d z w) :
    ∃ m, d x m + d m y ≤ d x y + 1 ∧ d z m + d m w ≤ d z w + 12 := by
  have H := hS.lhyp
  obtain ⟨m, h1, h2, h3⟩ := hS.exists_pos x y (pos d x y z) (hS.pos_nonneg x y z) (hS.pos_le x y z)
  refine ⟨m, h1, ?_⟩
  rw [abs_le] at h2 h3
  have t := H.hyp.tri x m y
  have e1 := H.hyp.symm m z
  have e2 := H.hyp.symm y m
  have e3 := H.hyp.symm y w
  have e4 := H.hyp.symm z y
  have e5 := H.hyp.symm w y
  have e6 := H.hyp.symm z m
  unfold pos at h2 h3
  rcases H.hyp.four x y z w with a | a <;> rcases H.hyp.four x m y w with b | b <;>
    rcases H.hyp.four x m y z with c | c <;> linarith

-- Four-point estimate after coning off.
theorem df_hyp (hCl : ∀ E ∈ C, IsClass d n L E) : Hyp (df d ρ C) (9 * ρ) := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have hs := df_symm H hρ0 (C := C)
  have ht := df_tri H hρ0 (C := C)
  refine ⟨df_self H hρ0, hs, ht, fun a b c e => ?_⟩
  rcases le_total (d b c + d a e) (d a b + d c e) with h | h
  · left
    obtain ⟨m, h1, h2⟩ := hS.exists_center a b c e h
    have i1 := hS.insertion hC hρ hCl (p := a) (q := b) (m := m) (by linarith)
    have i2 := hS.insertion hC hρ hCl (p := c) (q := e) (m := m) (by linarith)
    linarith [ht a m c, ht b m e, hs m c, hs b m]
  · right
    have e1 := H.hyp.symm c e
    have e2 := H.hyp.symm a b
    have e3 := H.hyp.symm a e
    obtain ⟨m, h1, h2⟩ := hS.exists_center b c e a (by linarith)
    have i1 := hS.insertion hC hρ hCl (p := b) (q := c) (m := m) (by linarith)
    have i2 := hS.insertion hC hρ hCl (p := e) (q := a) (m := m) (by linarith)
    linarith [ht a m c, ht b m e, hs m c, hs b m, hs a m, hs m e, hs a e, hs m a, hs e a]

end Stage

end MathlibExt.GroupTheory.BoundedBurnside

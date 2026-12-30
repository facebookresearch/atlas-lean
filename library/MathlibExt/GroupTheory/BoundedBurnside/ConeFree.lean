/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Unbounded
import Mathlib.Tactic

/-!
# Segments that follow no axis for a long time
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

-- The upper bound on every signed projection difference is `100 * ρ`.
def ConeFree (d : Γ → Γ → ℝ) (n : ℕ) (L ρ : ℝ) (a b : Γ) : Prop :=
  ∀ E, IsClass d n L E → ∀ y ∈ ax d E, ∀ y' ∈ ax d E, tw d a b y y' ≤ 100 * ρ

namespace Stage

variable (hS : Stage n L Δ τ d) (hC : SConst n L Δ τ ρ)
include hS hC

-- A common lift for the two displacement bounds.
theorem coherent_lift {a b g : Γ} (hf : ConeFree d n L ρ a b) {A : ℝ}
    (ha : dq d n L ρ a (g * a) + 1 ≤ A) (hb : dq d n L ρ b (g * b) + 1 ≤ A) :
    ∃ k ∈ rel d n L, dc d n L ρ a (k * g * a) ≤ A ∧ dc d n L ρ b (k * g * b) ≤ A := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  obtain ⟨l, hl, h1⟩ := exists_lift (d := d) (n := n) (L := L) (ρ := ρ) b (g * b) one_pos
  obtain ⟨m, hm, h2⟩ := exists_lift (d := d) (n := n) (L := L) (ρ := ρ) (l * (g * a)) a one_pos
  rw [dq_rel_left H hρ0 hl, dq_symm H hρ0] at h2
  have key : ∀ l ∈ rel d n L, dc d n L ρ b (l * g * b) ≤ A → dc d n L ρ (l * g * a) (m * a) ≤ A →
      ∃ k ∈ rel d n L, dc d n L ρ (k * g * a) a ≤ A ∧ dc d n L ρ b (k * g * b) ≤ A := by
    refine hS.relator_induction hC.toConst (by linarith [hC.T_ge]) a (P := fun m =>
      ∀ l ∈ rel d n L, dc d n L ρ b (l * g * b) ≤ A → dc d n L ρ (l * g * a) (m * a) ≤ A →
        ∃ k ∈ rel d n L, dc d n L ρ (k * g * a) a ≤ A ∧ dc d n L ρ b (k * g * b) ≤ A) ?_ ?_ hm
    · intro l hl h1 h2
      rw [one_mul] at h2
      exact ⟨l, hl, h2, h1⟩
    · rintro k E r hE hr hr1 ⟨y, hy, y', hy', h⟩ hP l hl h1 h2
      obtain ⟨p, hp⟩ := hS.ax_nonempty hC.toConst hE
      have h3 := h p hp
      have h4 := hS.le_rot hC hE hr hr1 p
      have hrE := hS.rotE_le_class hC.toConst hE hr
      have h5 := hf E hE y hy y' hy'
      have h6 : tw d (l * g * b) (l * g * a) y y' ≤ 100 * ρ := by
        have e := H.tw_mul (l * g) b a ((l * g)⁻¹ * y) ((l * g)⁻¹ * y')
        rw [mul_inv_cancel_left, mul_inv_cancel_left] at e
        rw [e, tw_swap a b]
        exact hf _ (hE.conjS H (l * g)⁻¹) _ ((mem_ax_conjS H).2 hy') _ ((mem_ax_conjS H).2 hy)
      rw [tw_add a b, tw_add b (l * g * b), tw_add (l * g * b) (l * g * a)] at h3
      by_cases c : 11 * ρ ≤ tw d b (l * g * b) y y'
      · have r1 := hS.rotate_le hC.toConst (ρ := ρ) (by linarith) hE hy hy' c hrE
        refine hP (r * l) (mul_mem (rotE_le E hr) hl) ?_ ?_
        · rw [mul_assoc r, mul_assoc r]
          exact r1.trans h1
        · rw [mul_assoc r, mul_assoc r, mul_assoc r, dc_mul H hρ0]
          exact h2
      · push Not at c
        have r1 := hS.rotate_le hC.toConst (ρ := ρ) (by linarith) hE hy hy'
          (x := l * g * a) (z := k * a) (by linarith) hrE
        refine hP l hl h1 ?_
        rw [mul_assoc r]
        exact r1.trans h2
  obtain ⟨k, hk, k1, k2⟩ := key l hl (by rw [mul_assoc]; linarith) (by rw [mul_assoc]; linarith)
  exact ⟨k, hk, by rw [dc_symm H hρ0]; exact k1, k2⟩

omit hC in
theorem pos_le_dc {a b : Γ} (hf : ConeFree d n L ρ a b) (u v : Γ) :
    pos d a b v - pos d a b u ≤ 50 * dc d n L ρ u v := by
  have H := hS.lhyp
  have h := le_df (C := {E | IsClass d n L E}) (ρ := ρ) (d := d) (F := fun u => pos d a b u / 50)
    (fun u v => by
      have t1 := H.hyp.tri a u v
      have t2 := H.hyp.tri b v u
      have e := H.hyp.symm v u
      have h3 := H.hyp.nonneg u v
      have : pos d a b v - pos d a b u ≤ d u v := by unfold pos; linarith
      linarith) (fun E hE u hu v hv => by
      have := hf E hE u hu v hv
      unfold tw at this
      linarith) u v
  linarith

-- Displacement bound in the original metric for points away from both ends.
theorem shift_le {a b g : Γ} (hf : ConeFree d n L ρ a b) {A : ℝ}
    (ha : dc d n L ρ a (g * a) ≤ A) (hb : dc d n L ρ b (g * b) ≤ A) {v : Γ}
    (hv : d a v + d v b ≤ d a b + 1) (h1 : 50 * A + 10 ≤ d a v) (h2 : 50 * A + 10 ≤ d v b) :
    d v (g * v) ≤ 50 * A + 30 := by
  have H := hS.lhyp
  have hρ0 : 0 ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  have hf' : ConeFree d n L ρ (g * a) (g * b) := fun E hE y hy y' hy' => by
    have e := H.tw_mul g a b (g⁻¹ * y) (g⁻¹ * y')
    rw [mul_inv_cancel_left, mul_inv_cancel_left] at e
    rw [e]
    exact hf _ (hE.conjS H g⁻¹) _ ((mem_ax_conjS H).2 hy) _ ((mem_ax_conjS H).2 hy')
  have p1 := hS.pos_le_dc hf' (g * a) a
  have p2 := hS.pos_le_dc hf' b (g * b)
  rw [dc_symm H hρ0] at p1
  have e1 : pos d (g * a) (g * b) (g * a) = 0 := by
    unfold pos; rw [H.hyp.self, H.hyp.symm (g * b)]; ring
  have e2 : pos d (g * a) (g * b) (g * b) = d a b := by
    unfold pos; rw [H.hyp.self, H.inv]; ring
  have e3 : pos d (g * a) (g * b) (g * v) = (d a v - d v b + d a b) / 2 := by
    unfold pos; rw [H.inv, H.inv, H.inv, H.hyp.symm b v]
  have t0 := H.hyp.tri a v b
  have b1 := H.hyp.between (p := g * a) (q := g * b) (m := g * v) (u := a) (u' := b) (e := 1)
    (by rw [H.inv, H.inv, H.inv]; exact hv) (by linarith) (by linarith) (by linarith)
  have t1 := H.hyp.tri (g * a) a (g * v)
  have t2 := H.hyp.tri (g * b) (g * v) a
  have q1 : pos d (g * a) (g * b) (g * v) - pos d (g * a) (g * b) a ≤ d a (g * v) := by
    have t3 := H.hyp.symm (g * v) a
    unfold pos; linarith
  have q2 : pos d (g * a) (g * b) b - pos d (g * a) (g * b) (g * v) ≤ d (g * v) b := by
    have t3 := H.hyp.tri (g * a) (g * v) b
    have t4 := H.hyp.tri (g * b) b (g * v)
    have t5 := H.hyp.symm (g * v) b
    unfold pos; linarith
  have c := H.hyp.close (x := a) (y := b) (a := v) (b := g * v) (e := 8) (by linarith) (by linarith)
  rcases abs_cases (d a v - d a (g * v)) with ⟨f, f'⟩ | ⟨f, f'⟩ <;> rw [f] at c <;> linarith

theorem eq_one_of_coneFree {a b s v w : Γ} (hf : ConeFree d n L ρ a b)
    (hv : d a v + d v b ≤ d a b + 20) (hw : d a w + d w b ≤ d a b + 20)
    (hsv : d v (s * v) ≤ L) (hsw : d w (s * w) ≤ L) (hvw : 200 * ρ ≤ d v w) : s = 1 := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have H := hS.lhyp
  by_contra hs
  have hsn : s ^ n ≠ 1 := fun h => hs (hS.torsion s v w h (by linarith) (by linarith)
    (by linarith))
  have hE : IsClass d n L (Subgroup.centralizer {s}) := ⟨s, v, hsv, hsn, rfl⟩
  have hsE : s ∈ Subgroup.centralizer {s} :=
    Subgroup.mem_centralizer_singleton_iff.2 (Commute.refl s)
  obtain ⟨y, hy, h1⟩ := hS.near_ax hC.toConst hE hsE hs (p := v) (by linarith)
  obtain ⟨y', hy', h2⟩ := hS.near_ax hC.toConst hE hsE hs (p := w) (by linarith)
  have f1 := hf _ hE y hy y' hy'
  have f2 := hf _ hE y' hy' y hy
  have c := H.hyp.close hv hw
  simp only [tw, pos] at f1 f2
  have t1 := H.hyp.tri a v y
  have t2 := H.hyp.tri a y v
  have t3 := H.hyp.tri a w y'
  have t4 := H.hyp.tri a y' w
  have t5 := H.hyp.tri b v y
  have t6 := H.hyp.tri b y v
  have t7 := H.hyp.tri b w y'
  have t8 := H.hyp.tri b y' w
  have t9 := H.hyp.tri a v b
  have t10 := H.hyp.tri a w b
  have e1 := H.hyp.symm y v
  have e2 := H.hyp.symm y' w
  have e3 := H.hyp.symm v b
  have e4 := H.hyp.symm w b
  rcases abs_cases (d a v - d a w) with ⟨f, f'⟩ | ⟨f, f'⟩ <;> rw [f] at c <;> linarith

theorem rel_long' (x : Γ) {k : Γ} (hk : k ∈ rel d n L) : k = 1 ∨ ∃ E, IsClass d n L E ∧
    ∃ y ∈ ax d E, ∃ y' ∈ ax d E, τ * n - 1300 * Δ ≤ tw d x (k * x) y y' := by
  refine hS.relator_induction hC.toConst (by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge, hC.T_ge]) x
    (P := fun k => k = 1 ∨ ∃ E, IsClass d n L E ∧ ∃ y ∈ ax d E, ∃ y' ∈ ax d E,
      τ * n - 1300 * Δ ≤ tw d x (k * x) y y') (.inl rfl) ?_ hk
  rintro k E r hE hr hr1 ⟨y, hy, y', hy', h⟩ -
  obtain ⟨p, hp⟩ := hS.ax_nonempty hC.toConst hE
  exact .inr ⟨E, hE, y, hy, y', hy', by
    linarith [h p hp, hS.le_dist_rotE hC.toConst hE hr hr1 p]⟩

theorem exists_inside {a b : Γ} {A : ℝ} (hA : 0 ≤ A) (hD : 1000 * A + 1000 * ρ ≤ d a b) :
    ∃ x y v w : Γ, (d a x + d x b ≤ d a b + 1 ∧ 50 * A + 10 ≤ d a x ∧ 50 * A + 10 ≤ d x b) ∧
      (d a y + d y b ≤ d a b + 1 ∧ 50 * A + 10 ≤ d a y ∧ 50 * A + 10 ≤ d y b) ∧
      (d x v + d v y ≤ d x y + 1 ∧ 150 * A + 900 ≤ d x v ∧ 150 * A + 900 ≤ d v y ∧
        d a v + d v b ≤ d a b + 20) ∧
      (d x w + d w y ≤ d x y + 1 ∧ 150 * A + 900 ≤ d x w ∧ 150 * A + 900 ≤ d w y ∧
        d a w + d w b ≤ d a b + 20) ∧ 200 * ρ ≤ d v w := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have H := hS.lhyp
  obtain ⟨x, x1, x2, -⟩ := hS.exists_pos a b (100 * A + 300) (by linarith) (by linarith)
  obtain ⟨y, y1, y2, -⟩ := hS.exists_pos a b (d a b - 100 * A - 300) (by linarith) (by linarith)
  rw [abs_le] at x2 y2
  have t1 := H.hyp.tri a x b
  have t2 := H.hyp.tri a y b
  have t3 := H.hyp.tri a x y
  have c := H.hyp.close x1 y1
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at c
  have ins : ∀ v, d x v + d v y ≤ d x y + 1 → d a v + d v b ≤ d a b + 20 := fun v hv => by
    have t4 := H.hyp.tri a x v
    have t5 := H.hyp.tri v y b
    linarith
  obtain ⟨v, v1, v2, -⟩ := hS.exists_pos x y (150 * A + 1000) (by linarith) (by linarith)
  obtain ⟨w, w1, w2, -⟩ := hS.exists_pos x y (d x y - 150 * A - 1000) (by linarith) (by linarith)
  rw [abs_le] at v2 w2
  have t4 := H.hyp.tri x v y
  have t5 := H.hyp.tri x w y
  have t6 := H.hyp.tri x v w
  exact ⟨x, y, v, w, ⟨x1, by linarith, by linarith⟩, ⟨y1, by linarith, by linarith⟩,
    ⟨v1, by linarith, by linarith, ins v v1⟩, ⟨w1, by linarith, by linarith, ins w w1⟩,
    by linarith⟩

omit hC in
-- Displacement of a commutator in the middle of a segment.
theorem comm_small {x y v g h : Γ} {B : ℝ} (hgx : d x (g * x) ≤ B) (hgy : d y (g * y) ≤ B)
    (hhx : d x (h * x) ≤ B) (hhy : d y (h * y) ≤ B) (hv : d x v + d v y ≤ d x y + 1)
    (h1 : 3 * B + 100 ≤ d x v) (h2 : 3 * B + 100 ≤ d v y) :
    d (h * (g * v)) (g * (h * v)) ≤ 40 := by
  have H := hS.lhyp
  have hB : 0 ≤ B := (H.hyp.nonneg _ _).trans hgx
  have bd : ∀ {k : Γ}, d y (k * y) ≤ B → |d x (k * y) - d x y| ≤ B := fun {k} hk => by
    have t1 := H.hyp.tri x y (k * y)
    have t2 := H.hyp.tri x (k * y) y
    have e := H.hyp.symm (k * y) y
    rw [abs_le]; constructor <;> linarith
  have b1 := abs_le.1 (bd hgy)
  have b2 := abs_le.1 (bd hhy)
  have t1 := H.hyp.tri x (g * v) y
  have t2 := H.hyp.tri x (h * v) y
  have t3 := H.hyp.tri x v y
  obtain ⟨p1, p2, p3⟩ := H.hyp.shift (v := v) (v' := g * v) hgx hgy (H.inv _ _ _) (H.inv _ _ _)
    (H.inv _ _ _) hv (by linarith) (by linarith)
  obtain ⟨q1, q2, q3⟩ := H.hyp.shift (v := v) (v' := h * v) hhx hhy (H.inv _ _ _) (H.inv _ _ _)
    (H.inv _ _ _) hv (by linarith) (by linarith)
  obtain ⟨r1, r2, r3⟩ := H.hyp.shift (v := g * v) (v' := h * (g * v)) (e := 5) hhx hhy
    (H.inv _ _ _) (H.inv _ _ _) (H.inv _ _ _) (by linarith) (by linarith) (by linarith)
  obtain ⟨s1, s2, s3⟩ := H.hyp.shift (v := h * v) (v' := g * (h * v)) (e := 5) hgx hgy
    (H.inv _ _ _) (H.inv _ _ _) (H.inv _ _ _) (by linarith) (by linarith) (by linarith)
  have c := H.hyp.close (x := x) (y := y) (a := h * (g * v)) (b := g * (h * v)) (e := 9)
    (by linarith) (by linarith)
  rcases abs_cases (d x (h * (g * v)) - d x (g * (h * v))) with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
    rw [f] at c <;> linarith

-- Overlap along a cone-free segment.
theorem overlap_coneFree {a b g h : Γ} (hf : ConeFree d n L ρ a b) {A : ℝ}
    (hga : dq d n L ρ a (g * a) + 1 ≤ A) (hgb : dq d n L ρ b (g * b) + 1 ≤ A)
    (hha : dq d n L ρ a (h * a) + 1 ≤ A) (hhb : dq d n L ρ b (h * b) + 1 ≤ A)
    (hD : 1000 * A + 1000 * ρ ≤ d a b) : ∃ k ∈ rel d n L, g * h = k * (h * g) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  have hN := rel_normal (n := n) (L := L) H
  have hA : 0 ≤ A := by linarith [dq_nonneg (n := n) (L := L) H hρ0 a (g * a)]
  obtain ⟨k, hk, k1, k2⟩ := hS.coherent_lift hC hf hga hgb
  obtain ⟨l, hl, l1, l2⟩ := hS.coherent_lift hC hf hha hhb
  obtain ⟨x, y, v, w, ⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩, ⟨v1, v2, v3, v4⟩, ⟨w1, w2, w3, w4⟩, hvw⟩ :=
    hS.exists_inside hC hA hD
  have s1 := hS.shift_le hC hf k1 k2 x1 x2 x3
  have s2 := hS.shift_le hC hf k1 k2 y1 y2 y3
  have s3 := hS.shift_le hC hf l1 l2 x1 x2 x3
  have s4 := hS.shift_le hC hf l1 l2 y1 y2 y3
  have disp : ∀ v : Γ, d v (((l * h) * (k * g))⁻¹ * ((k * g) * (l * h)) * v) =
      d (l * h * (k * g * v)) (k * g * (l * h * v)) := fun v => by
    rw [← H.inv ((l * h) * (k * g))]
    congr 1 <;> group
  have c1 := hS.comm_small s1 s2 s3 s4 v1 (by linarith) (by linarith)
  have c2 := hS.comm_small s1 s2 s3 s4 w1 (by linarith) (by linarith)
  have h1 := hS.eq_one_of_coneFree hC hf v4 w4 (by rw [disp]; linarith) (by rw [disp]; linarith)
    hvw
  rw [inv_mul_eq_one] at h1
  refine ⟨(k * (g * l * g⁻¹))⁻¹ * (l * (h * k * h⁻¹)), mul_mem (inv_mem (mul_mem hk
    (hN.conj_mem l hl g))) (mul_mem hl (hN.conj_mem k hk h)), ?_⟩
  have h2 : l * (h * k * h⁻¹) * (h * g) = k * (g * l * g⁻¹) * (g * h) := by
    calc l * (h * k * h⁻¹) * (h * g) = l * h * (k * g) := by group
      _ = k * g * (l * h) := h1
      _ = _ := by group
  rw [mul_assoc, h2, inv_mul_cancel_left]

-- Torsion along a cone-free segment.
theorem torsion_coneFree {a b u : Γ} (hf : ConeFree d n L ρ a b) {A : ℝ} (hu : u ^ n ∈ rel d n L)
    (hua : dq d n L ρ a (u * a) + 1 ≤ A) (hub : dq d n L ρ b (u * b) + 1 ≤ A)
    (hD : 1000 * A + 1000 * ρ ≤ d a b) (hT : 1000 * A + 1000 * ρ ≤ τ * n) : u ∈ rel d n L := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  have hN := rel_normal (n := n) (L := L) H
  have hA : 0 ≤ A := by linarith [dq_nonneg (n := n) (L := L) H hρ0 a (u * a)]
  obtain ⟨k, hk, k1, k2⟩ := hS.coherent_lift hC hf hua hub
  obtain ⟨x, y, v, w, ⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩, ⟨v1, v2, v3, v4⟩, ⟨w1, w2, w3, w4⟩, hvw⟩ :=
    hS.exists_inside hC hA hD
  have s1 := hS.shift_le hC hf k1 k2 x1 x2 x3
  have s2 := hS.shift_le hC hf k1 k2 y1 y2 y3
  set g := k * u with hg
  have hgn : g ^ n ∈ rel d n L := by
    have hpow : ∀ m : ℕ, ∃ k' ∈ rel d n L, g ^ m = k' * u ^ m := by
      intro m
      induction m with
      | zero => exact ⟨1, one_mem _, by simp⟩
      | succ m ih =>
        obtain ⟨k', hk', e⟩ := ih
        refine ⟨k' * (u ^ m * k * (u ^ m)⁻¹), mul_mem hk' (hN.conj_mem k hk _), ?_⟩
        rw [pow_succ, e, pow_succ, hg]
        group
    obtain ⟨k', hk', e⟩ := hpow n
    rw [e]
    exact mul_mem hk' hu
  have hfin : g = 1 → u ∈ rel d n L := fun h => by
    have : u = k⁻¹ := (inv_eq_of_mul_eq_one_right (hg.symm.trans h)).symm
    rw [this]
    exact inv_mem hk
  have bd : |d x (g * y) - d x y| ≤ 50 * A + 30 := by
    have t1 := H.hyp.tri x y (g * y)
    have t2 := H.hyp.tri x (g * y) y
    have e := H.hyp.symm (g * y) y
    rw [abs_le]; constructor <;> linarith
  rw [abs_le] at bd
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = d x (g * y) - d x y := ⟨_, rfl⟩
  -- displacements of the points inside
  have ins : ∀ v, d x v + d v y ≤ d x y + 1 → 150 * A + 900 ≤ d x v → 150 * A + 900 ≤ d v y →
      d v (g * v) ≤ |σ| + 10 ∧ (L / 2 < |σ| → OnAx d 40 g v) := by
    intro v h0 h1 h2
    have t1 := H.hyp.tri x (g * v) y
    have t3 := H.hyp.tri x v y
    obtain ⟨p1, p2, p3⟩ := H.hyp.shift (v := v) (v' := g * v) s1 s2 (H.inv _ _ _) (H.inv _ _ _)
      (H.inv _ _ _) h0 (by linarith) (by linarith)
    obtain ⟨r1, r2, r3⟩ := H.hyp.shift (v := g * v) (v' := g * (g * v)) (e := 5) s1 s2
      (H.inv _ _ _) (H.inv _ _ _) (H.inv _ _ _) (by linarith) (by linarith) (by linarith)
    have c := H.hyp.close (x := x) (y := y) (a := v) (b := g * v) (e := 5)
      (by linarith) (by linarith)
    have t4 := H.hyp.tri x v (g * v)
    have t5 := H.hyp.tri x (g * v) v
    have t6 := H.hyp.tri x v (g * (g * v))
    have t7 := H.hyp.tri x (g * (g * v)) v
    have e1 := H.hyp.symm (g * v) v
    have e2 := H.hyp.symm (g * (g * v)) v
    have c1 : d v (g * v) ≤ |σ| + 10 := by
      rcases abs_cases (d x v - d x (g * v)) with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
      rcases abs_cases σ with ⟨q, q'⟩ | ⟨q, q'⟩ <;> rw [f] at c <;> rw [q] <;> linarith
    refine ⟨c1, fun hs => ⟨?_, ?_⟩⟩
    · rcases abs_cases σ with ⟨q, q'⟩ | ⟨q, q'⟩ <;> rw [q] at hs <;> linarith
    · have e3 : g ^ 2 * v = g * (g * v) := by rw [pow_two, mul_assoc g g v]
      rw [e3]
      rcases abs_cases σ with ⟨q, q'⟩ | ⟨q, q'⟩ <;> rw [q] at c1 <;> linarith
  obtain ⟨i1, i2⟩ := ins v v1 v2 v3
  obtain ⟨j1, j2⟩ := ins w w1 w2 w3
  rcases le_or_gt |σ| (L / 2) with hs | hs
  · exact hfin (hS.eq_one_of_coneFree hC hf v4 w4 (by linarith) (by linarith) hvw)
  exfalso
  have hav := i2 hs
  have haw := j2 hs
  have hgn1 : g ^ n ≠ 1 := by
    intro h0
    have := hav.grow H n
    rw [h0, one_mul, H.hyp.self] at this
    have hn : (0 : ℝ) < n := by exact_mod_cast hC.odd.pos
    linarith
  -- `g` belongs to no class
  have hcl : ∀ E, IsClass d n L E → g ∉ E := by
    intro E hE hgE
    have f1 := hf E hE v ⟨g, hgE, hav⟩ w ⟨g, hgE, haw⟩
    have f2 := hf E hE w ⟨g, hgE, haw⟩ v ⟨g, hgE, hav⟩
    have c := H.hyp.close v4 w4
    simp only [tw, pos] at f1 f2
    have t9 := H.hyp.tri a v b
    have t10 := H.hyp.tri a w b
    have e3 := H.hyp.symm v b
    have e4 := H.hyp.symm w b
    rcases abs_cases (d a v - d a w) with ⟨f, f'⟩ | ⟨f, f'⟩ <;> rw [f] at c <;> linarith
  -- a point of almost minimal displacement
  obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt (show (⨅ p, d p (g * p)) < (⨅ p, d p (g * p)) + 1 by
    linarith)
  have hinf : ∀ y, (⨅ p, d p (g * p)) ≤ d y (g * y) := fun y =>
    ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact H.hyp.nonneg _ _⟩ y
  have hzL : L < d z (g * z) := by
    by_contra hcon
    push Not at hcon
    exact hcl _ ⟨g, z, hcon, hgn1, rfl⟩ (Subgroup.mem_centralizer_singleton_iff.2 (Commute.refl g))
  have hax := hS.onAx_of_min (h := g) (x := z) (by linarith) fun y => by linarith [hinf y]
  obtain ⟨F, hF, y₁, hy₁, y₂, hy₂, h5⟩ := (hS.rel_long' hC z hgn).resolve_left hgn1
  have h6 := (hS.overlap_min hC hax hzL.le hF (hcl F hF) n hy₁ hy₂).1
  have h7 := hinf v
  have h8 : |σ| ≤ 50 * A + 30 := by rw [abs_le]; constructor <;> linarith
  linarith

end Stage

end MathlibExt.GroupTheory.BoundedBurnside

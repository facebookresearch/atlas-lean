/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Strong
import Mathlib.Tactic

/-!
# Stabilizers of two axes modulo the relators
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

abbrev AxisId (d : Γ → Γ → ℝ) (n : ℕ) (L : ℝ) := {E : Subgroup Γ // IsClass d n L E}

def Fixes {δ : ℝ} (H : LHyp d δ) (g : Γ) (E : AxisId d n L) : Prop :=
  ∃ k ∈ rel d n L, cj H k (cj H g E) = E

namespace Stage

variable (hS : Stage n L Δ τ d) (hC : SConst n L Δ τ ρ)
include hS hC

private theorem gate_interval {a b p q : Γ}
    (h1 : d b p + d p a ≤ d b a + 1500) (h2 : d a q + d q p ≤ d a p + 1500)
    (h3 : 20 * Δ ≤ d p q) :
    pos d b a p ≤ d b p ∧ d b p + 19 * Δ ≤ pos d b a q := by
  have H := hS.lhyp.hyp
  have h := H.tri b p a
  have h' := H.tri b q a
  have e := H.symm p a
  have e' := H.symm q a
  have e'' := H.symm q p
  unfold pos
  constructor <;> linarith [hC.L_ge, hC.Δ_ge]

private theorem same_crossing {a b v : Γ} {G F : Subgroup Γ} (hG : IsClass d n L G)
    (hF : IsClass d n L F) (hne : G ≠ F) (hv : v ∈ F) (hb : b ∈ ax d F)
    (hm : ∀ w ∈ ax d F, d a b ≤ d a w + 1) {y y' : Γ} (hy : y ∈ ax d G)
    (hy' : y' ∈ ax d G) (h : 21 * Δ ≤ tw d a b y y')
    (h' : 21 * Δ ≤ tw d (v * b) (v * a) y y') : v = 1 := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have axF : ∀ {s : Γ}, s ∈ F → s * b ∈ ax d F := fun hs =>
    hS.ax_mul (fun _ ht _ hu => hS.class_commute hC.toConst hF ht hu) hb hs
  rw [tw_swap b a] at h
  obtain ⟨p, hp, q, hq, p1, p2, p3, p4⟩ := hS.entry_exit hC hG hy' hy (x := b) (z := a)
    (by linarith)
  obtain ⟨r, hr, s, hs, r1, r2, r3, r4⟩ := hS.entry_exit hC hG hy hy' (x := v * b) (z := v * a)
    (by linarith)
  have inter := hS.gate_interval hC p4 (p2 p hp) (by linarith [p3 y' hy' y hy])
  have inter' := hS.gate_interval hC r4 (r2 r hr) (by linarith [r3 y hy y' hy'])
  have dist : d p r ≤ 3 * Δ := by
    have ht := hS.tw_le_of_ne hC.toConst hG hF hne hp hr hb (axF hv)
    rw [tw_eq] at ht
    linarith [p1 r hr, r1 p hp, H.hyp.symm r p]
  have left : d b p ≤ d (v * b) r + 4 * Δ := by
    have c1 := H.hyp.tri a p (v * b)
    have c2 := H.hyp.tri (v * b) r p
    linarith [hm _ (axF hv), H.hyp.symm b a, H.hyp.symm p a, H.hyp.symm p (v * b),
      H.hyp.symm r p]
  have right : d (v * b) r ≤ d b p + 4 * Δ := by
    have c1 := H.hyp.tri (v * a) r b
    have c2 := H.hyp.tri b p r
    have c3 := hm _ (axF (inv_mem hv))
    have e := H.inv v a (v⁻¹ * b)
    rw [mul_inv_cancel_left] at e
    linarith [H.inv v b a, H.hyp.symm b a, H.hyp.symm r (v * a), H.hyp.symm r b]
  have key : ∀ t, d b p + 6 * Δ ≤ t → t ≤ d b p + 12 * Δ →
      ∃ m u w, d b m + d m a ≤ d b a + 1 ∧ |d b m - t| ≤ 1 ∧ u ∈ ax d G ∧
        w ∈ ax d (conjS v⁻¹ G) ∧ d m u ≤ 357 ∧ d m w ≤ 357 := by
    intro t ht ht'
    obtain ⟨m, h1, h2, h3⟩ := hS.exists_pos b a t (by linarith [H.hyp.nonneg b p])
      (by linarith [hS.pos_le b a q])
    rw [abs_le] at h3
    obtain ⟨u, hu, hmu⟩ := hS.pass hC.toConst hG hp hq h1 (by linarith) (by linarith)
      (by unfold tw; linarith)
    have he : pos d (v * b) (v * a) (v * m) = pos d b a m := by simp only [pos, H.inv]
    obtain ⟨w, hw, hmw⟩ := hS.pass hC.toConst hG hr hs (p := v * b) (q := v * a) (m := v * m)
      (by simpa only [H.inv] using h1) (by linarith) (by linarith) (by unfold tw; linarith)
    refine ⟨m, u, v⁻¹ * w, h1, h2, hu, (mem_ax_conjS H).2 hw, hmu, ?_⟩
    rwa [← H.inv v m _, mul_inv_cancel_left]
  obtain ⟨m, u, w, -, m1, m2, m3, m4, m5⟩ := key (d b p + 6 * Δ) le_rfl (by linarith)
  obtain ⟨m', u', w', -, t1, t2, t3, t4, t5⟩ := key (d b p + 12 * Δ) (by linarith) le_rfl
  rw [abs_le] at m1 t1
  have eg := hS.class_overlap hC.toConst hG (hG.conjS H v⁻¹) m2 t2 m3 t3
    (by linarith : d m u ≤ L) (by linarith : d m' u' ≤ L) (by linarith) (by linarith)
    (by linarith [H.hyp.tri b m m'])
  have hvG : v ∈ G := hS.class_conj hC.toConst hG (by
    intro x hx
    have hx' : x ∈ conjS v⁻¹ G := eg ▸ hx
    simpa only [mem_conjS, inv_inv] using hx')
  by_contra hv1
  exact hne (hS.class_eq hC.toConst hG hF hvG hv hv1)

private theorem product_min {a b : Γ} {E F : Subgroup Γ} (hE : IsClass d n L E)
    (hF : IsClass d n L F) (hne : E ≠ F) (ha : a ∈ ax d E) (hb : b ∈ ax d F)
    (hm : ∀ w ∈ ax d F, d a b ≤ d a w + 1) (hn : Nrm d n L a b)
    {k : Γ} (hk : k ∈ rel d n L) : ∀ u ∈ E, ∀ v ∈ F, k = v * u⁻¹ → u ∈ rel d n L := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  refine hS.relator_induction hC.toConst (by linarith [hC.T_ge]) a (P := fun k =>
    ∀ u ∈ E, ∀ v ∈ F, k = v * u⁻¹ → u ∈ rel d n L) ?_ ?_ hk
  · intro u hu v hv e
    have ev := mul_inv_eq_one.mp e.symm
    by_cases h : u = 1
    · rw [h]; exact one_mem _
    exact absurd (hS.class_eq hC.toConst hE hF hu (ev ▸ hv) h) hne
  rintro k G r hG hr hr1 ⟨y, hy, y', hy', ht⟩ ih u hu v hv e
  by_cases hGF : G = F
  · subst G
    exact ih u hu (r * v) (mul_mem (hS.rotE_le_class hC.toConst hF hr) hv) (by rw [e, mul_assoc])
  have hrK := rotE_le G hr
  by_cases hGE : G = conjS v E
  · have hx := hS.rotE_le_class hC.toConst hG hr
    rw [hGE, mem_conjS] at hx
    have hxK := (rel_normal (n := n) (L := L) H).conj_mem r hrK v⁻¹
    rw [inv_inv] at hxK
    have h := ih (u * (v⁻¹ * r * v)⁻¹) (mul_mem hu (inv_mem hx)) v hv (by rw [e]; group)
    simpa only [inv_mul_cancel_right] using mul_mem h hxK
  obtain ⟨p, hp⟩ := hS.ax_nonempty hC.toConst hG
  have h1 := ht p hp
  have h2 := hS.le_rot hC hG hr hr1 p
  have h3 := hn G hG r hr hr1 y hy y' hy' p hp
  have h4 : tw d (v * b) (v * a) y y' ≤ d p (r * p) / 2 + L := by
    have hr' := rotE_conj H hr v⁻¹
    have hr1' : v⁻¹ * r * v⁻¹⁻¹ ≠ 1 := by
      intro he
      apply hr1
      have := congrArg (fun x => v * x * v⁻¹) he
      simpa [mul_assoc] using this
    have hc := hn _ (hG.conjS H v⁻¹) _ hr' hr1' _ ((mem_ax_conjS H).2 hy') _
      ((mem_ax_conjS H).2 hy) _ ((mem_ax_conjS H).2 hp)
    rw [show v⁻¹ * r * v⁻¹⁻¹ * (v⁻¹ * p) = v⁻¹ * (r * p) by group, H.inv] at hc
    rw [← H.tw_mul v⁻¹, inv_mul_cancel_left, inv_mul_cancel_left, tw_swap a b]
    exact hc
  have hvb := hS.ax_mul (fun _ hs _ ht => hS.class_commute hC.toConst hF hs ht) hb hv
  have hua := hS.ax_mul (fun _ hs _ ht => hS.class_commute hC.toConst hE hs ht) ha (inv_mem hu)
  have h5 := hS.tw_le_of_ne hC.toConst hG hF hGF hy hy' hb hvb
  have h6 := hS.tw_le_of_ne hC.toConst hG (hE.conjS H v) hGE hy hy'
    ((mem_ax_conjS H).2 ha) ((mem_ax_conjS H).2 hua)
  rw [e, mul_assoc, tw_add a b, tw_add b (v * b), tw_add (v * b) (v * a)] at h1
  have hv1 := hS.same_crossing hC hG hF hGF hv hb hm hy hy' (by linarith) (by linarith)
  simp only [hv1, one_mul, tw_self] at h1 h6
  have := tw_add (d := d) a b a y y'
  rw [tw_self] at this
  exfalso
  linarith

omit hC in
theorem fixes_cj {g k : Γ} {F : AxisId d n L} (hf : Fixes hS.lhyp g F)
    (hk : k ∈ rel d n L) : Fixes hS.lhyp g (cj hS.lhyp k F) := by
  obtain ⟨l, hl, he⟩ := hf
  have hm := (rel_normal (n := n) (L := L) hS.lhyp).conj_mem _ (inv_mem hk) g
  refine ⟨k * l * (g * k⁻¹ * g⁻¹), mul_mem (mul_mem hk hl) hm, ?_⟩
  rw [cj_cj, cj_cj, show k * l * (g * k⁻¹ * g⁻¹) * g * k = k * (l * g) by group,
    ← cj_cj, ← cj_cj _ l g, he]

theorem mem_of_fixes {g : Γ} {F : AxisId d n L} (hf : Fixes hS.lhyp g F) :
    ∃ l ∈ rel d n L, l * g ∈ F.1 := by
  obtain ⟨l, hl, he⟩ := hf
  rw [cj_cj] at he
  refine ⟨l, hl, hS.class_conj hC.toConst F.2 ?_⟩
  intro x hx
  have : l * g * x * (l * g)⁻¹ ∈ (cj hS.lhyp (l * g) F).1 := by
    change _ ∈ conjS _ _
    rw [mem_conjS, show (l * g)⁻¹ * (l * g * x * (l * g)⁻¹) * (l * g) = x by group]
    exact hx
  rwa [he] at this

theorem fixed_pair {g : Γ} {E F : AxisId d n L} (he : Fixes hS.lhyp g E)
    (hf : Fixes hS.lhyp g F) (hne : ∀ k ∈ rel d n L, E ≠ cj hS.lhyp k F) : g ∈ rel d n L := by
  have H := hS.lhyp
  obtain ⟨a, ha⟩ := hS.ax_nonempty hC.toConst E.2
  obtain ⟨b₀, hb₀⟩ := hS.ax_nonempty hC.toConst F.2
  let B := {w : Γ | ∃ k ∈ rel d n L, w ∈ ax d (cj H k F).1}
  have : Nonempty B := ⟨⟨b₀, 1, one_mem _, by rwa [cj_one]⟩⟩
  obtain ⟨⟨b, hb⟩, hm⟩ := exists_lt_of_ciInf_lt (show
    (⨅ w : B, d a w) < (⨅ w : B, d a w) + 1 by linarith)
  have least : ∀ w ∈ B, d a b ≤ d a w + 1 := by
    intro w hw
    have h := ciInf_le (f := fun t : B => d a t) ⟨0,
      by rintro _ ⟨t, rfl⟩; exact H.hyp.nonneg _ _⟩ ⟨w, hw⟩
    simp only at h hm
    linarith
  obtain ⟨k, hk, hb⟩ := hb
  let F' := cj H k F
  have hn : Nrm d n L a b := by
    apply hS.nrm_of_min hC
    intro r hr _
    refine least _ ⟨r * k, mul_mem hr hk, ?_⟩
    rw [← cj_cj, mem_ax_cj, inv_mul_cancel_left]
    exact hb
  obtain ⟨l, hl, hu⟩ := hS.mem_of_fixes hC he
  obtain ⟨m, hm', hv⟩ := hS.mem_of_fixes hC (hS.fixes_cj hf hk)
  have hne' : E.1 ≠ F'.1 := fun e => hne k hk (Subtype.ext e)
  have hrel := hS.product_min hC E.2 F'.2 hne' ha hb (fun w hw => least w ⟨k, hk, hw⟩)
    hn (mul_mem hm' (inv_mem hl)) _ hu _ hv (by group)
  simpa only [inv_mul_cancel_left] using mul_mem (inv_mem hl) hrel

end Stage

end MathlibExt.GroupTheory.BoundedBurnside

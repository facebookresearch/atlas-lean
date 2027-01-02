/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.EvenFixed
import Mathlib.Tactic

/-!
# Finite subgroups after adjoining the power relations

For a full stage with `ESConst` and `τ * (10 * ρ) ≤ L / 4`, each finite subgroup of the quotient
lies in a class image or lifts isomorphically.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.EStageFull

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

/-- All signed projection lengths of the segment are at most `30 ρ`. -/
private def Shallow (d : Γ → Γ → ℝ) (n : ℕ) (L ρ : ℝ) (x y : Γ) : Prop :=
  ∀ E, IsEClass d n L E → ∀ p ∈ cax n d E, ∀ q ∈ cax n d E, tw d x y p q ≤ 30 * ρ

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

private def EndSet (d : Γ → Γ → ℝ) (n : ℕ) (L Δ : ℝ) (S : Set Γ) : Prop :=
  ∀ G, IsEClass d n L G → (∀ a ∈ S, ∀ b ∈ S, ∀ p ∈ cax n d G, ∀ q ∈ cax n d G,
    tw d a b p q ≤ 2 * Δ) ∨ (∀ r ∈ rotE d n L G, ∀ a ∈ S, r * a ∈ S)

omit hS hC in
private theorem endSet_point (hΔ : 0 ≤ Δ) (x : Γ) : EndSet d n L Δ {x} := by
  intro G _
  left
  rintro _ rfl _ rfl p _ q _
  rw [tw_eq]; linarith

private theorem endSet_axis (E : EAxisId d n L) : EndSet d n L Δ (cax n d E.1) := by
  intro G hG
  by_cases h : G = E.1
  · subst G
    right
    intro r hr a ha
    have := (cax_conjS_iff (n := n) hS.lhyp (g := r)).2 ha
    rwa [conjS_eq_of_mem (rotE_le_self _ hr)] at this
  · left
    exact fun _ ha _ hb _ hp _ hq => hS.ctw_le_of_ne hC.toEConst hG E.2 h hp hq ha hb

/-- Close the two short legs of a triangle while keeping a normalised base fixed. -/
private theorem align {x y z : Γ} (hn : ENrm d n L x y) {A B : Set Γ}
    (hA : EndSet d n L Δ A) (hB : EndSet d n L Δ B) (hx : x ∈ A) (hy : y ∈ B)
    {R : ℝ} (ha : ∃ a ∈ A, edq d n L ρ z a ≤ R) (hb : ∃ b ∈ B, edq d n L ρ z b ≤ R) :
    ∃ w : Γ, (∀ u, edq d n L ρ w u = edq d n L ρ z u) ∧
      (∃ a ∈ A, edc d n L ρ a w ≤ R + 1) ∧ ∃ b ∈ B, edc d n L ρ w b ≤ R + 1 := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have h0 : 0 ≤ ρ := by linarith
  obtain ⟨a, ha, hza⟩ := ha
  obtain ⟨b, hb, hzb⟩ := hb
  obtain ⟨l, hl, hlz⟩ := eexists_lift (d := d) (n := n) (L := L) (ρ := ρ) a z one_pos
  rw [edq_symm H h0] at hlz
  obtain ⟨k, hk, hkb⟩ := eexists_lift (d := d) (n := n) (L := L) (ρ := ρ) (l * z) b one_pos
  rw [edq_rel_left H h0 hl] at hkb
  let P := fun k : Γ => ∀ a ∈ A, ∀ b ∈ B, ∀ w : Γ, (∀ u, edq d n L ρ w u = edq d n L ρ z u) →
    edc d n L ρ a w ≤ R + 1 → edc d n L ρ w (k * b) ≤ R + 1 →
    ∃ w : Γ, (∀ u, edq d n L ρ w u = edq d n L ρ z u) ∧
      (∃ a ∈ A, edc d n L ρ a w ≤ R + 1) ∧ ∃ b ∈ B, edc d n L ρ w b ≤ R + 1
  refine hS.relator_induction hC.toEConst hC.even (by linarith [hC.T_ge]) y (P := P) ?_ ?_ hk
    a ha b hb (l * z) (edq_rel_left H h0 hl z) (by linarith) (by linarith)
  · intro a ha b hb w hw ha' hb'
    rw [one_mul] at hb'
    exact ⟨w, hw, ⟨a, ha, ha'⟩, b, hb, hb'⟩
  rintro k G r hG hr hr1 ⟨u, hu, v, hv, hot⟩ ih a ha b hb w hw h1 h2
  have hrK := rotE_le G hr
  have hrA := rotE_le_axisSubgroup (d := d) (L := L) (hS.canon G hG) hC.even hC.pos hr
  have hw' : ∀ t, edq d n L ρ (r * w) t = edq d n L ρ z t := by
    intro t; rw [edq_rel_left H h0 hrK, hw]
  have hm : edc d n L ρ (r * w) (r * k * b) ≤ R + 1 := by rw [mul_assoc, edc_mul H h0]; exact h2
  rcases hA G hG with hA | hA
  case inr =>
    exact ih _ (hA r hr a ha) b hb (r * w) hw' (by rw [edc_mul H h0]; exact h1) hm
  have hu' := (cax_conjS_iff (n := n) H (g := k⁻¹)).2 hu
  have hv' := (cax_conjS_iff (n := n) H (g := k⁻¹)).2 hv
  rcases hB _ (hG.conjS H k⁻¹) with hB | hB
  case inr =>
    have hrot := rotE_conj H (inv_mem hr) k⁻¹
    rw [inv_inv] at hrot
    refine ih a ha _ (hB _ hrot b hb) w hw h1 ?_
    rwa [show r * k * (k⁻¹ * r⁻¹ * k * b) = k * b by group]
  have last := hB b hb y hy _ hu' _ hv'
  rw [← H.tw_mul k b y, mul_inv_cancel_left, mul_inv_cancel_left] at last
  have first := hA x hx a ha u hu v hv
  have lo := hot u hu
  have hi := hn G hG r hr hr1 v hv u hu u hu
  rw [tw_swap] at hi
  have big := hS.le_rot hC hG hr hr1 u
  rw [tw_add y x, tw_add x a, tw_add a w, tw_add w (k * b)] at lo
  have rot := fun {s t : Γ} (st : 11 * ρ ≤ tw d s t u v) =>
    hS.rotate_le hC.toEConst (by linarith : 10 * Δ ≤ ρ) hG (hS.ax_of_cax hC.pos hu)
      (hS.ax_of_cax hC.pos hv) st hrA
  by_cases h : 11 * ρ ≤ tw d a w u v
  · exact ih a ha b hb (r * w) hw' ((rot h).trans h1) hm
  · refine ih a ha b hb w hw h1 ?_
    rw [mul_assoc]
    exact (rot (by linarith : 11 * ρ ≤ tw d w (k * b) u v)).trans h2

private theorem short_segment_mono {w a p : Γ} {R : ℝ} (hR : R ≤ 200 * ρ)
    (ha : edc d n L ρ w a ≤ R + 1) (hp : d w p + d p a ≤ d w a + 6 * Δ) :
    edc d n L ρ w p ≤ R + ρ := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt (s := {c | Chain d ρ (econes d n L) w a c})
    ⟨_, .single w a⟩ (show sInf _ < edc d n L ρ w a + 1 by unfold edc df; linarith)
  obtain ⟨N, c', h, hle⟩ := exists_ECN hS.lhyp hc
  have hN : (N : ℝ) ≤ 101 := by
    by_contra! hN
    linarith [h.cost hS.lhyp, mul_lt_mul_of_pos_left hN (by linarith : 0 < 2 * ρ)]
  linarith [hS.emono_CN hC h p (by linarith : 0 ≤ 6 * Δ) hp]

private theorem gate_distance {E F : EAxisId d n L} (hne : E ≠ F) {p q a b : Γ}
    (hp : p ∈ cax n d E.1) (hq : q ∈ cax n d F.1) (ha : a ∈ cax n d E.1)
    (hb : b ∈ cax n d F.1) (hm : ∀ u ∈ cax n d E.1, d p q ≤ d u q + 1) :
    d a p + d p b ≤ d a b + 5 * Δ := by
  have H := hS.lhyp.hyp
  obtain ⟨m, h1, h2, -⟩ := hS.exists_pos p a (pos d p a q) (hS.pos_nonneg _ _ _)
    (hS.pos_le _ _ _)
  obtain ⟨u, hu, h3⟩ := hS.cax_quasiconvex hC.toEConst hp ha (by norm_num) h1
  have key : d a p + d p q ≤ d a q + 1000 := by
    have h4 := H.tri u m q
    have h5 := hm u hu
    have h6 := H.symm m u
    have h7 := H.symm p a
    have h8 := H.symm m a
    have h9 := H.symm a q
    rw [abs_le] at h2
    unfold pos at h2
    rcases H.four p m a q with h | h <;> linarith
  have ht := hS.ctw_le_of_ne hC.toEConst E.2 F.2 (fun h => hne (Subtype.ext h)) hp ha hq hb
  rw [tw_eq] at ht
  linarith [H.symm a b, H.symm a q, H.symm p b, H.symm p q, hC.L_ge, hC.Δ_ge]

private theorem gate_of_two_axes {E F : EAxisId d n L}
    (hne : ∀ k ∈ rel d n L, E ≠ ecj hS.lhyp k F) :
    ∃ p : Γ, ∀ z : Γ, ∀ R : ℝ, R ≤ 200 * ρ →
      (∃ a ∈ cax n d E.1, edq d n L ρ z a ≤ R) →
      (∃ b ∈ cax n d F.1, edq d n L ρ z b ≤ R) → edq d n L ρ z p ≤ R + ρ := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have h0 : 0 ≤ ρ := by linarith [hC.ρ_ge]
  obtain ⟨p₀, hp₀⟩ := hS.cax_nonempty hC.toEConst E.2
  obtain ⟨q₀, hq₀⟩ := hS.cax_nonempty hC.toEConst F.2
  let S : Set ℝ := {r | ∃ p ∈ cax n d E.1, ∃ k ∈ rel d n L, d p (k * q₀) = r}
  have sne : S.Nonempty := ⟨_, p₀, hp₀, 1, one_mem _, rfl⟩
  have sbd : BddBelow S := ⟨0, by rintro _ ⟨p, -, k, -, rfl⟩; exact H.hyp.nonneg _ _⟩
  obtain ⟨_, ⟨p, hp, k, hk, rfl⟩, hmin⟩ := exists_lt_of_csInf_lt sne (lt_add_one (sInf S))
  have hm : ∀ u ∈ cax n d E.1, ∀ l ∈ rel d n L, d p (k * q₀) ≤ d u (l * q₀) + 1 :=
    fun u hu l hl => by linarith [csInf_le sbd (show d u (l * q₀) ∈ S from ⟨u, hu, l, hl, rfl⟩)]
  have hn : ENrm d n L p (k * q₀) := by
    apply hS.nrm_of_min hC
    intro r hr _
    rw [← mul_assoc]; exact hm p hp _ (mul_mem hr hk)
  have hq : k * q₀ ∈ cax n d (ecj H k F).1 := (cax_conjS_iff H).2 hq₀
  refine ⟨p, ?_⟩
  rintro z R hR ha ⟨b, hb, hb'⟩
  obtain ⟨w, hw, ⟨a, ha, ha'⟩, b', hb', hb''⟩ := hS.align hC hn (hS.endSet_axis hC E)
    (hS.endSet_axis hC (ecj H k F)) hp hq ha
    ⟨k * b, (cax_conjS_iff H).2 hb, by rwa [edq_rel_right H h0 hk]⟩
  have h := hS.gate_distance hC (hne k hk) hp hq ha hb' (fun u hu => hm u hu k hk)
  rw [← hw p]
  refine (edq_le_edc H h0 w p).trans ?_
  rw [edc_symm H h0 a w] at ha'
  have h1 := H.hyp.symm w p
  have h2 := H.hyp.symm p a
  have h3 := H.hyp.symm a w
  have h4 := H.hyp.symm w b'
  rcases H.hyp.four a w b' p with t | t
  · exact hS.short_segment_mono hC hR ha' (by linarith [H.hyp.symm p b'])
  · exact hS.short_segment_mono hC hR hb'' (by linarith [H.hyp.symm p b'])

private theorem near_crossed_axis {x y z : Γ} (hn : ENrm d n L x y) {E : EAxisId d n L}
    {p q : Γ} (hp : p ∈ cax n d E.1) (hq : q ∈ cax n d E.1) (ht : 30 * ρ < tw d x y p q)
    {R : ℝ} (hx : edq d n L ρ z x ≤ R) (hy : edq d n L ρ z y ≤ R) :
    ∃ a ∈ cax n d E.1, edq d n L ρ z a ≤ R - 2 * ρ + 2 := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have h0 : 0 ≤ ρ := by linarith
  have hd : 0 ≤ Δ := by linarith
  obtain ⟨w, hw, ⟨x, rfl, hxw⟩, y, rfl, hwy⟩ := hS.align hC hn (endSet_point hd x)
    (endSet_point hd y) rfl rfl ⟨_, rfl, hx⟩ ⟨_, rfl, hy⟩
  have key : ∀ u, edc d n L ρ w u ≤ R + 1 → 11 * ρ ≤ tw d w u p q ∨ 11 * ρ ≤ tw d w u q p →
      ∃ a ∈ cax n d E.1, edq d n L ρ z a ≤ R - 2 * ρ + 2 := by
    intro u hu h
    obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt (s := {c | Chain d ρ (econes d n L) w u c})
      ⟨_, .single w u⟩ (show sInf _ < edc d n L ρ w u + 1 by unfold edc df; linarith)
    have h' : ∃ a ∈ cax n d E.1, ∃ b ∈ cax n d E.1, 11 * ρ ≤ tw d w u a b := by
      rcases h with h | h
      · exact ⟨p, hp, q, hq, h⟩
      · exact ⟨q, hq, p, hp, h⟩
    obtain ⟨a, ha, b, hb, h⟩ := h'
    obtain ⟨a', ha', b', _, hc'⟩ := hS.cut hC.toEConst (by linarith) E.2 (hS.ax_of_cax hC.pos ha)
      (hS.ax_of_cax hC.pos hb) h hc
    refine ⟨a', hS.cax_of_ax hC.pos ha', ?_⟩
    rw [← hw]
    refine (edq_le_edc H h0 w a').trans ?_
    change edc d n L ρ w a' + 2 * ρ + edc d n L ρ b' u ≤ c at hc'
    linarith [df_nonneg H h0 (C := econes d n L) b' u]
  rw [tw_add x w, tw_swap w x] at ht
  rw [edc_symm H h0] at hxw
  rcases le_total (11 * ρ) (tw d w x q p) with h | h
  · exact key x hxw (.inr h)
  · exact key y hwy (.inl (by linarith))

private theorem centre_dichotomy (K : Subgroup Γ) (o : Γ)
    (ho : ∀ g ∈ K, edq d n L ρ o (g * o) ≤ 100 * ρ) :
    (∃ E : EAxisId d n L, ∀ g ∈ K, EFixes hS.lhyp g E) ∨
    ∃ x : Γ, ∀ g ∈ K, ∃ k ∈ rel d n L, Shallow d n L ρ x (k * (g * x)) := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have h0 : 0 ≤ ρ := by linarith
  let S : Set ℝ := {r | ∃ x, ∀ g ∈ K, edq d n L ρ (g * o) x ≤ r}
  have hmem : 100 * ρ ∈ S := ⟨o, fun g hg => by rw [edq_symm H h0]; exact ho g hg⟩
  have hbd : BddBelow S := ⟨0, fun r ⟨x, hx⟩ => (edq_nonneg H h0 _ _).trans (hx 1 K.one_mem)⟩
  obtain ⟨R, ⟨x, hx⟩, hR⟩ := exists_lt_of_csInf_lt (Set.nonempty_of_mem hmem) (lt_add_one (sInf S))
  have hR' : R - 2 * ρ + 2 ≤ 200 * ρ := by linarith [csInf_le hbd hmem]
  by_cases fix : ∃ E : EAxisId d n L, ∀ g ∈ K, EFixes H g E
  · exact .inl fix
  refine .inr ⟨x, ?_⟩
  intro g hg
  obtain ⟨k, hk, -, hn⟩ := hS.exists_nrm hC x (g * x)
  refine ⟨k, hk, ?_⟩
  intro E hE p hp q hq
  by_contra! ht
  let A : EAxisId d n L := ⟨E, hE⟩
  have near : ∀ u ∈ K, ∃ a ∈ cax n d A.1, edq d n L ρ (u * o) a ≤ R - 2 * ρ + 2 := by
    intro u hu
    refine hS.near_crossed_axis hC hn hp hq ht (hx u hu) ?_
    rw [edq_rel_right H h0 hk, ← edq_mul H h0 g⁻¹, inv_mul_cancel_left, ← mul_assoc]
    exact hx _ (K.mul_mem (K.inv_mem hg) hu)
  push Not at fix
  obtain ⟨v, hv, hv'⟩ := fix A
  have hne : ∀ l ∈ rel d n L, A ≠ ecj H l (ecj H v A) := fun l hl e => hv' ⟨l, hl, e.symm⟩
  obtain ⟨c, hc⟩ := hS.gate_of_two_axes hC hne
  have hmem' : R - 2 * ρ + 2 + ρ ∈ S := by
    refine ⟨c, ?_⟩
    intro u hu
    refine hc _ _ hR' (near _ hu) ?_
    obtain ⟨a, ha, h⟩ := near _ (K.mul_mem (K.inv_mem hv) hu)
    refine ⟨v * a, (cax_conjS_iff H).2 ha, ?_⟩
    rw [← edq_mul H h0 v⁻¹, inv_mul_cancel_left, ← mul_assoc]
    exact h
  linarith [csInf_le hbd hmem']

omit hC in
/-- Shallow segments are preserved by left translations. -/
private theorem shallow_mul {x y : Γ} (h : Shallow d n L ρ x y) (g : Γ) :
    Shallow d n L ρ (g * x) (g * y) := by
  intro E hE p hp q hq
  have := h _ (hE.conjS hS.lhyp g⁻¹) _ ((cax_conjS_iff hS.lhyp).2 hp) _
    ((cax_conjS_iff hS.lhyp).2 hq)
  rwa [← hS.lhyp.tw_mul g, mul_inv_cancel_left, mul_inv_cancel_left] at this

variable [(rel d n L).Normal]

/-- The product of two shallow lifts coincides with any shallow lift of the product. -/
private theorem shallow_product {a b c x : Γ} (ha : Shallow d n L ρ x (a * x))
    (hb : Shallow d n L ρ x (b * x)) (hc : Shallow d n L ρ x (c * x))
    (he : QuotientGroup.mk' (rel d n L) (a * b) = QuotientGroup.mk' (rel d n L) c) :
    a * b = c := by
  have h0 : 0 < ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  let k := a * b * c⁻¹
  have hk : k ∈ rel d n L := by
    apply (QuotientGroup.eq_one_iff k).1
    change QuotientGroup.mk' (rel d n L) k = 1
    rw [show k = a * b * c⁻¹ from rfl, map_mul, map_inv, he, mul_inv_cancel]
  rcases hS.rel_long hC x hk with e | ⟨E, hE, p, hp, q, hq, h⟩
  · exact mul_inv_eq_one.mp e
  have h1 := ha E hE p hp q hq
  have h2 := hS.shallow_mul hb a E hE p hp q hq
  have h3 := hS.shallow_mul hc k E hE q hq p hp
  rw [show k * (c * x) = a * (b * x) by dsimp [k]; group, tw_swap] at h3
  rw [tw_add x (a * x), tw_add (a * x) (a * (b * x))] at h
  linarith

private theorem section_of_shallow (H : Subgroup (Γ ⧸ rel d n L)) {x : Γ}
    (hs : ∀ g ∈ H.comap (QuotientGroup.mk' (rel d n L)),
      ∃ k ∈ rel d n L, Shallow d n L ρ x (k * (g * x))) :
    ∃ σ : H →* Γ, ∀ g : H, QuotientGroup.mk' (rel d n L) (σ g) = g := by
  let π := QuotientGroup.mk' (rel d n L)
  have lifts : ∀ g : H, ∃ a : Γ, π a = (g : Γ ⧸ rel d n L) ∧ Shallow d n L ρ x (a * x) := by
    intro g
    obtain ⟨u, hu⟩ := (show Function.Surjective π from QuotientGroup.mk_surjective) g
    obtain ⟨k, hk, hk'⟩ := hs u (show π u ∈ H by rw [hu]; exact g.2)
    exact ⟨k * u, by rw [map_mul, show π k = 1 from (QuotientGroup.eq_one_iff k).2 hk,
      one_mul, hu], by rwa [mul_assoc]⟩
  choose f hf hs' using lifts
  have prod : ∀ a b : H, f (a * b) = f a * f b := by
    intro a b
    exact (hS.shallow_product hC (hs' a) (hs' b) (hs' (a * b)) (show π _ = π _ by
      rw [map_mul, hf, hf, hf]; rfl)).symm
  exact ⟨MonoidHom.mk' f prod, hf⟩

/-- If a subgroup has an orbit of radius at most `100 * ρ` about an orbit point, it is contained
in the image of a class or admits a section of the quotient map. -/
private theorem bounded_subgroup_quotient (H : Subgroup (Γ ⧸ rel d n L))
    (ho : ∃ o : Γ, ∀ g ∈ H.comap (QuotientGroup.mk' (rel d n L)),
      edq d n L ρ o (g * o) ≤ 100 * ρ) :
    (∃ E : Subgroup Γ, IsEClass d n L E ∧ H ≤ E.map (QuotientGroup.mk' (rel d n L))) ∨
      ∃ σ : H →* Γ, ∀ g : H, QuotientGroup.mk' (rel d n L) (σ g) = g := by
  obtain ⟨o, ho⟩ := ho
  rcases hS.centre_dichotomy hC _ o ho with ⟨E, hE⟩ | ⟨x, hx⟩
  · refine .inl ⟨E.1, E.2, ?_⟩
    intro u hu
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨k, hk, hkg⟩ := hS.mem_of_fixes hC (hE g hu)
    exact ⟨k * g, hkg, by rw [map_mul, show QuotientGroup.mk' (rel d n L) k = 1 from
      (QuotientGroup.eq_one_iff k).2 hk, one_mul]; rfl⟩
  · exact .inr (hS.section_of_shallow hC H hx)

/-- When `τ * (10 * ρ) ≤ L / 4`, each finite subgroup of the quotient is contained in the image
of a class or lifts isomorphically to a subgroup of the original group. -/
theorem finite_subgroup_quotient (hsmall : τ * (10 * ρ) ≤ L / 4)
    (H : Subgroup (Γ ⧸ rel d n L)) [Finite H] :
    (∃ E : Subgroup Γ, IsEClass d n L E ∧ H ≤ E.map (QuotientGroup.mk' (rel d n L))) ∨
      ∃ H₀ : Subgroup Γ, H₀.map (QuotientGroup.mk' (rel d n L)) = H ∧
        ∀ g ∈ H₀, QuotientGroup.mk' (rel d n L) g = 1 → g = 1 := by
  have hp : 0 < 10 * ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  let π := QuotientGroup.mk' (rel d n L)
  obtain ⟨δ, hδ, he, -⟩ := hS.next_estage hC hsmall
  obtain ⟨R, hR⟩ := (Set.finite_range (fun g : H => δ 1 (g * (1 : Γ ⧸ rel d n L)))).bddAbove
  obtain ⟨z, hz⟩ := exists_coarse_center hδ.lhyp hδ.geo H 1 (R := R)
    (fun g hg => hR ⟨⟨g, hg⟩, rfl⟩)
  obtain ⟨o, rfl⟩ := QuotientGroup.mk_surjective z
  have ho : ∀ g ∈ H.comap π, edq d n L ρ o (g * o) ≤ 100 * ρ := by
    intro g hg
    have := hz (QuotientGroup.mk g) hg
    rw [← QuotientGroup.mk_mul, he, div_le_iff₀ hp] at this
    linarith
  rcases hS.bounded_subgroup_quotient hC H ⟨o, ho⟩ with h | ⟨σ, hσ⟩
  · exact .inl h
  refine .inr ⟨σ.range, le_antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [hσ]; exact a.2
  · intro g hg
    exact ⟨σ ⟨g, hg⟩, ⟨_, rfl⟩, hσ _⟩
  · rintro _ ⟨a, rfl⟩ ha
    have : a = 1 := Subtype.ext ((hσ a).symm.trans ha)
    rw [this, map_one]

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.EStageFull

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.EvenWindows
public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.CoarseCenter
import Mathlib.Tactic

/-!
# Elements fixing two classes, exponent `2 ^ k`

Let `b` be a nearly closest axis point of `F` to an axis point `a` of a different class `E`,
with the segment from `a` to `b` normalised. Suppose `v ∈ F`, `u ∈ E` and `v * u⁻¹` is a relator.
Either `u` lies in `E ∩ F` up to a relator, or the segment strongly crosses a class `G ≠ F`
containing an element of `F` that agrees with `v` modulo the relators and inverts an axis element
of `G`.

For even exponents distinct classes `elemOf h` may intersect, and reflections can invert axes.

The quotient estimates are for a full stage with `ESConst`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

/-- Moving the two axis points by at most `c` changes a signed position difference by at most
`2 c`. -/
private theorem tw_le_of_dist {δ : ℝ} (H : LHyp d δ) {p q y y' y₁ y₁' : Γ} {c : ℝ} (h1 : d y y₁ ≤ c)
    (h2 : d y' y₁' ≤ c) : tw d p q y₁ y₁' ≤ tw d p q y y' + 2 * c := by
  simp only [tw_eq]
  linarith [H.hyp.tri p y y₁, H.hyp.tri p y₁ y, H.hyp.tri q y y₁, H.hyp.tri q y₁ y,
    H.hyp.tri p y' y₁', H.hyp.tri p y₁' y', H.hyp.tri q y' y₁', H.hyp.tri q y₁' y',
    H.hyp.symm y y₁, H.hyp.symm y' y₁']

/-- Homomorphisms map `elemOf h` into `elemOf` of the image of `h`. -/
theorem map_mem_elemOf {Γ' : Type*} [Group Γ'] (f : Γ →* Γ') {g h : Γ} (hg : g ∈ elemOf h) :
    f g ∈ elemOf (f h) := by
  obtain ⟨m, hm, e | e⟩ := hg
  · exact ⟨m, hm, .inl (by rw [← map_pow, ← map_inv, ← map_mul, ← map_mul, e])⟩
  · exact ⟨m, hm, .inr (by rw [← map_pow, ← map_inv, ← map_mul, ← map_mul, e, map_inv])⟩

/-- In an `EStage` with `0 < n` and `0 < τ`, if the commutator `(h g)⁻¹ (g h)` lies in `elemOf h`,
then so does `g`. -/
theorem EStage.mem_elemOf_of_comm' (hS : EStage n L Δ τ d) (hn : 0 < n) (hτ : 0 < τ) {g h : Γ}
    (hc : (h * g)⁻¹ * (g * h) ∈ elemOf h) : g ∈ elemOf h := by
  have h1 : g⁻¹ * h⁻¹ * g⁻¹⁻¹ * h⁻¹⁻¹ ∈ elemOf h⁻¹ := by
    rw [elemOf_inv]
    convert hc using 1
    group
  have h2 := hS.mem_elemOf_of_comm hn hτ h1
  rw [elemOf_inv] at h2
  simpa using (elemOf h).inv_mem h2

namespace EStageFull

/-- Two classes sharing an element of infinite order are equal. -/
theorem eclass_eq_of_mem (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) {E F : Subgroup Γ}
    (hE : IsEClass d n L E) (hF : IsEClass d n L F) {v : Γ} (hvE : v ∈ E) (hvF : v ∈ F)
    (hvo : ∀ k : ℕ, 0 < k → v ^ k ≠ 1) : E = F := by
  have key : ∀ {G : Subgroup Γ}, IsEClass d n L G → v ∈ G → G = elemOf v := by
    intro G hG hvG
    have hG' := hG
    obtain ⟨h, p, hp, hh, rfl⟩ := hG'
    have hho := hS.toEStage.pow_ne_one_of_lox hC.τ_pos hh
    obtain ⟨a, b, ha, hb, e⟩ := (hS.canon _ hG).commensurable hvG (mem_elemOf_self h) hvo hho hC.pos
    exact (elemOf_eq_of_pow ha hb e).symm
  rw [key hE hvE, key hF hvF]

/-- In a full stage with `EConst`, a finite-order element centralising a `ClassAxis` element of
`G` moves each point of `cax n d G` by at most `184`. -/
private theorem disp_le_cax_of_fix (hS : EStageFull n L Δ τ d)
    (hC : EConst n L Δ τ) {G : Subgroup Γ}
    {w₀ v y : Γ} (hw₀ : ClassAxis n G w₀) (hvw : v * w₀ * v⁻¹ = w₀) (hfin : IsOfFinOrder v)
    (hy : y ∈ cax n d G) : d y (v * y) ≤ 184 := by
  obtain ⟨j, hj1, -, -⟩ := hS.common_axis hC hw₀.lox hw₀.comm (cax_subset_ax hy)
    (cax_subset_ax hy) 0
  have hc : Commute v w₀ := by
    change v * w₀ = w₀ * v
    calc v * w₀ = v * w₀ * v⁻¹ * v := by group
      _ = w₀ * v := by rw [hvw]
  have := disp_le_of_isOfFinOrder hS.lhyp hS.geo (by norm_num) hj1 (hc.pow_right j) hfin
  linarith

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

/-- **Elements of two classes along a nearly shortest segment.** Let `b` be a nearly closest axis
point of `F` to an axis point `a` of a different class `E`, with the segment from `a` to `b`
normalised. If a relator is the quotient `v u⁻¹` of `v ∈ F` by `u ∈ E`, then either `u` lies in
`E ∩ F` up to a relator, or some class `G ≠ F` whose axis the segment crosses strongly contains an
element of `F`, equal to `v` up to a relator, inverting some `ClassAxis` element of `G`. -/
private theorem product_min_even {a b : Γ} {E F : Subgroup Γ} (hE : IsEClass d n L E)
    (hF : IsEClass d n L F) (hne : E ≠ F) (ha : a ∈ cax n d E) (hb : b ∈ cax n d F)
    (hm : ∀ w ∈ cax n d F, d a b ≤ d a w + 1) (hn : ENrm d n L a b)
    {k : Γ} (hk : k ∈ rel d n L) : ∀ u ∈ E, ∀ v ∈ F, k = v * u⁻¹ →
      (∃ w ∈ E, w ∈ F ∧ u * w⁻¹ ∈ rel d n L) ∨
      ∃ G : Subgroup Γ, IsEClass d n L G ∧ G ≠ F ∧
        (∃ y ∈ cax n d G, ∃ y' ∈ cax n d G, 21 * Δ ≤ tw d a b y y') ∧ ∃ s ∈ G, s ∈ F ∧
        s * v⁻¹ ∈ rel d n L ∧ ∃ w₀, ClassAxis n G w₀ ∧ s * w₀ * s⁻¹ = w₀⁻¹ := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  refine hS.relator_induction hC.toEConst hC.even (by linarith [hC.T_ge]) a (P := fun k =>
    ∀ u ∈ E, ∀ v ∈ F, k = v * u⁻¹ → (∃ w ∈ E, w ∈ F ∧ u * w⁻¹ ∈ rel d n L) ∨
      ∃ G : Subgroup Γ, IsEClass d n L G ∧ G ≠ F ∧
        (∃ y ∈ cax n d G, ∃ y' ∈ cax n d G, 21 * Δ ≤ tw d a b y y') ∧ ∃ s ∈ G, s ∈ F ∧
        s * v⁻¹ ∈ rel d n L ∧ ∃ w₀, ClassAxis n G w₀ ∧ s * w₀ * s⁻¹ = w₀⁻¹) ?_ ?_ hk
  · intro u hu v hv e
    have ev : v = u := mul_inv_eq_one.mp e.symm
    exact .inl ⟨u, hu, ev ▸ hv, by rw [mul_inv_cancel]; exact one_mem _⟩
  rintro k G r hG hr hr1 ⟨y, hy, y', hy', ht⟩ ih u hu v hv e
  by_cases hGF : G = F
  · subst hGF
    rcases ih u hu (r * v) (G.mul_mem (rotE_le_self G hr) hv) (by rw [e, mul_assoc]) with
      h | ⟨G', hG', hG'F, hcr, s, hsG, hsF, hsv, w₀, hw₀, hinv⟩
    · exact .inl h
    · refine .inr ⟨G', hG', hG'F, hcr, s, hsG, hsF, ?_, w₀, hw₀, hinv⟩
      have e1 : s * v⁻¹ = s * (r * v)⁻¹ * r := by group
      rw [e1]
      exact mul_mem hsv (rotE_le G hr)
  have hrK := rotE_le G hr
  by_cases hGE : G = conjS v E
  · have hx : r ∈ G := rotE_le_self G hr
    rw [hGE, mem_conjS] at hx
    have hxK := (rel_normal (n := n) (L := L) H).conj_mem r hrK v⁻¹
    rw [inv_inv] at hxK
    rcases ih (u * (v⁻¹ * r * v)⁻¹) (mul_mem hu (inv_mem hx)) v hv (by rw [e]; group) with
      ⟨w, hwE, hwF, hw⟩ | hrefl
    · refine .inl ⟨w, hwE, hwF, ?_⟩
      have e1 : u * w⁻¹ = (u * (v⁻¹ * r * v)⁻¹ * w⁻¹) * (w * (v⁻¹ * r * v) * w⁻¹) := by group
      rw [e1]
      exact mul_mem hw ((rel_normal (n := n) (L := L) H).conj_mem _ hxK w)
    · exact .inr hrefl
  obtain ⟨p, hp⟩ := hS.cax_nonempty hC.toEConst hG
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
    have hc := hn _ (hG.conjS H v⁻¹) _ hr' hr1' _ ((cax_conjS_iff H).2 hy') _
      ((cax_conjS_iff H).2 hy) _ ((cax_conjS_iff H).2 hp)
    rw [show v⁻¹ * r * v⁻¹⁻¹ * (v⁻¹ * p) = v⁻¹ * (r * p) by group, H.inv] at hc
    rw [← H.tw_mul v⁻¹, inv_mul_cancel_left, inv_mul_cancel_left, tw_swap a b]
    exact hc
  have hvb : v * b ∈ cax n d F := by
    have := (cax_conjS_iff (n := n) H (E := F) (g := v) (p := b)).2 hb
    rwa [conjS_eq_of_mem hv] at this
  have hua : u⁻¹ * a ∈ cax n d E := by
    have := (cax_conjS_iff (n := n) H (E := E) (g := u⁻¹) (p := a)).2 ha
    rwa [conjS_eq_of_mem (inv_mem hu)] at this
  have h5 := hS.ctw_le_of_ne hC.toEConst hG hF hGF hy hy' hb hvb
  have h6 := hS.ctw_le_of_ne hC.toEConst hG (hE.conjS H v) hGE hy hy'
    ((cax_conjS_iff H).2 ha) ((cax_conjS_iff H).2 hua)
  rw [e, mul_assoc, tw_add a b, tw_add b (v * b), tw_add (v * b) (v * a)] at h1
  have hvG := hS.same_crossing_even hC hG hF hGF hv hb hm hy hy' (by linarith) (by linarith)
  have hfin : IsOfFinOrder v := by
    by_contra hinf
    exact hGF (hS.eclass_eq_of_mem hC.toEConst hG hF hvG hv fun k hk e =>
      hinf (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, e⟩))
  obtain ⟨w₀, hw₀, hfi⟩ := (hS.canon G hG).exists_classAxis_relator hC.pos
  rcases hfi v hvG with hfix | hinv
  · exfalso
    have hfix' : v⁻¹ * w₀ * v⁻¹⁻¹ = w₀ := by
      rw [inv_inv]
      calc v⁻¹ * w₀ * v = v⁻¹ * (v * w₀ * v⁻¹) * v := by rw [hfix]
        _ = w₀ := by group
    have d1 := hS.disp_le_cax_of_fix hC.toEConst hw₀ hfix' hfin.inv hy
    have d2 := hS.disp_le_cax_of_fix hC.toEConst hw₀ hfix' hfin.inv hy'
    have e1 : tw d (v * b) (v * a) y y' = tw d b a (v⁻¹ * y) (v⁻¹ * y') := by
      have := H.tw_mul v b a (v⁻¹ * y) (v⁻¹ * y')
      rw [mul_inv_cancel_left, mul_inv_cancel_left] at this
      exact this
    have e2 := tw_le_of_dist (p := b) (q := a) H d1 d2
    have e3 : tw d b a y y' = -tw d a b y y' := by
      rw [tw_swap]
      simp only [tw_eq]
      ring
    linarith
  · exact .inr ⟨G, hG, hGF, ⟨y, hy, y', hy', by linarith⟩, v, hvG, hv,
      by rw [mul_inv_cancel]; exact one_mem _, w₀, hw₀, hinv⟩

/-- **Elements fixing two classes.** Suppose `g` fixes two classes modulo the relators and no
relator conjugates one class to the other. After conjugating the second class by a relator,
either `g` lies in the intersection up to a relator, or a segment between points of their axes
strongly crosses a class `G` distinct from the second. In the latter case `G` contains an element
of the second class that agrees with `g` modulo the relators and inverts some `ClassAxis` element
of `G`. -/
theorem fixed_pair_even {g : Γ} {E F : EAxisId d n L} (he : EFixes hS.lhyp g E)
    (hf : EFixes hS.lhyp g F) (hne : ∀ k ∈ rel d n L, E ≠ ecj hS.lhyp k F) :
    ∃ k ∈ rel d n L, ∃ a ∈ cax n d E.1, ∃ b ∈ cax n d (ecj hS.lhyp k F).1,
      (∃ w ∈ E.1, w ∈ (ecj hS.lhyp k F).1 ∧ g * w⁻¹ ∈ rel d n L) ∨
      ∃ G : Subgroup Γ, IsEClass d n L G ∧ G ≠ (ecj hS.lhyp k F).1 ∧
        (∃ y ∈ cax n d G, ∃ y' ∈ cax n d G, 21 * Δ ≤ tw d a b y y') ∧
        ∃ s ∈ G, s ∈ (ecj hS.lhyp k F).1 ∧ s * g⁻¹ ∈ rel d n L ∧
          ∃ w₀, ClassAxis n G w₀ ∧ s * w₀ * s⁻¹ = w₀⁻¹ := by
  have H := hS.lhyp
  obtain ⟨a, ha⟩ := hS.cax_nonempty hC.toEConst E.2
  obtain ⟨b₀, hb₀⟩ := hS.cax_nonempty hC.toEConst F.2
  let B := {w : Γ | ∃ k ∈ rel d n L, w ∈ cax n d (ecj H k F).1}
  have : Nonempty B := ⟨⟨b₀, 1, one_mem _, by rwa [ecj_one]⟩⟩
  obtain ⟨⟨b, hb⟩, hm⟩ := exists_lt_of_ciInf_lt (show
    (⨅ w : B, d a w) < (⨅ w : B, d a w) + 1 by linarith)
  have least : ∀ w ∈ B, d a b ≤ d a w + 1 := by
    intro w hw
    have h := ciInf_le (f := fun t : B => d a t) ⟨0,
      by rintro _ ⟨t, rfl⟩; exact H.hyp.nonneg _ _⟩ ⟨w, hw⟩
    simp only at h hm
    linarith
  obtain ⟨k, hk, hb⟩ := hb
  have hn : ENrm d n L a b := by
    apply hS.nrm_of_min hC
    intro r hr _
    refine least _ ⟨r * k, mul_mem hr hk, ?_⟩
    rw [← ecj_ecj, mem_cax_ecj, inv_mul_cancel_left]
    exact hb
  obtain ⟨l, hl, hu⟩ := hS.mem_of_fixes hC he
  obtain ⟨m, hm', hv⟩ := hS.mem_of_fixes hC (hS.fixes_cj hf hk)
  have hne' : E.1 ≠ (ecj H k F).1 := fun e => hne k hk (Subtype.ext e)
  rcases hS.product_min_even hC E.2 (ecj H k F).2 hne' ha hb (fun w hw => least w ⟨k, hk, hw⟩)
    hn (mul_mem hm' (inv_mem hl)) _ hu _ hv (by group) with ⟨w, hwE, hwF, hw⟩ | hrefl
  · refine ⟨k, hk, a, ha, b, hb, .inl ⟨w, hwE, hwF, ?_⟩⟩
    have e1 : g * w⁻¹ = l⁻¹ * (l * g * w⁻¹) := by group
    rw [e1]
    exact mul_mem (inv_mem hl) hw
  · obtain ⟨G, hG, hGF, hcr, s, hsG, hsF, hsv, w₀, hw₀, hinv⟩ := hrefl
    refine ⟨k, hk, a, ha, b, hb, .inr ⟨G, hG, hGF, hcr, s, hsG, hsF, ?_, w₀, hw₀, hinv⟩⟩
    have e1 : s * g⁻¹ = s * (m * g)⁻¹ * m := by group
    rw [e1]
    exact mul_mem hsv hm'

/-- **Relators in a class are rotations.** A relator lying in a class lies in its rotation
subgroup. -/
theorem mem_rotE_of_rel {E : Subgroup Γ} (hE : IsEClass d n L E) {k : Γ} (hk : k ∈ rel d n L)
    (hkE : k ∈ E) : k ∈ rotE d n L E := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  obtain ⟨a, ha⟩ := hS.cax_nonempty hC.toEConst hE
  refine hS.relator_induction hC.toEConst hC.even (by linarith [hC.T_ge]) a
    (P := fun k => k ∈ E → k ∈ rotE d n L E) (fun _ => one_mem _) ?_ hk hkE
  rintro k G r hG hr hr1 ⟨y, hy, y', hy', ht⟩ ih hkE'
  by_cases hGE : G = E
  · subst hGE
    have h1 := ih (G.mul_mem (rotE_le_self G hr) hkE')
    have h2 := mul_mem (inv_mem hr) h1
    rwa [inv_mul_cancel_left] at h2
  · exfalso
    obtain ⟨p, hp⟩ := hS.cax_nonempty hC.toEConst hG
    have h1 := ht p hp
    have h2 := hS.le_rot hC hG hr hr1 p
    have hka : k * a ∈ cax n d E := by
      have := (cax_conjS_iff (n := n) H (E := E) (g := k) (p := a)).2 ha
      rwa [conjS_eq_of_mem hkE'] at this
    have h3 := hS.ctw_le_of_ne hC.toEConst hG hE hGE hy hy' ha hka
    linarith

/-- **The rotations of a canonical class.** The rotation subgroup of a class is generated by the
`n`-th power of an element sent to the unit translation. -/
theorem rotE_eq_zpowers {E : Subgroup Γ} (hE : IsEClass d n L E) {θ : E →* DihedralGroup 0}
    {P : Type*} [Group P] {ψ : E →* P} (hP : IsTame n P) (hψ : ∀ f, θ f = 1 → ψ f = 1 → f = 1)
    {t : E} (ht : θ t = DihedralGroup.r 1) :
    rotE d n L E = Subgroup.zpowers ((t : Γ) ^ n) := by
  refine le_antisymm (rotE_le_zpowers hP hψ hC.even ht) ?_
  rw [Subgroup.zpowers_le]
  exact hS.mem_rotE_of_rel hC hE (hS.pow_t_mem_rel hC.toEConst hE hP hψ ht) (E.pow_mem t.2 n)

/-- **The image of a class in the quotient is tame.** When `4 ∣ n`, the image of a class in the
quotient by the relators is isomorphic to the class modulo the `n`-th power of its unit
translation, hence tame. -/
theorem isTame_map_mk {E : Subgroup Γ} (hE : IsEClass d n L E) (h4 : 4 ∣ n)
    [(rel d n L).Normal] : IsTame n (E.map (QuotientGroup.mk' (rel d n L))) := by
  obtain ⟨θ, ⟨t, ht⟩, P, _, ψ, hP, hψ⟩ := hS.canon E hE
  have := zpowers_pow_normal hP ht hψ
  have hT := isTame_quotient hP h4 ht hψ
  let f : E →* Γ ⧸ rel d n L := (QuotientGroup.mk' (rel d n L)).comp E.subtype
  have hker : f.ker = Subgroup.zpowers (t ^ n) := by
    ext e
    rw [MonoidHom.mem_ker]
    change (QuotientGroup.mk' (rel d n L)) (e : Γ) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · intro he
      have h1 := hS.mem_rotE_of_rel hC hE he e.2
      rw [hS.rotE_eq_zpowers hC hE hP hψ ht] at h1
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 h1
      exact Subgroup.mem_zpowers_iff.2 ⟨z, Subtype.ext (by simpa using hz)⟩
    · intro he
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 he
      have h1 : (e : Γ) ∈ rotE d n L E := by
        rw [hS.rotE_eq_zpowers hC hE hP hψ ht, ← hz]
        exact Subgroup.mem_zpowers_iff.2 ⟨z, by simp⟩
      exact rotE_le E h1
  have hrange : f.range = E.map (QuotientGroup.mk' (rel d n L)) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  let e1 : E ⧸ f.ker ≃* f.range := QuotientGroup.quotientKerEquivRange f
  let e2 : E ⧸ f.ker ≃* E ⧸ Subgroup.zpowers (t ^ n) := QuotientGroup.quotientMulEquivOfEq hker
  let e3 : f.range ≃* E.map (QuotientGroup.mk' (rel d n L)) := MulEquiv.subgroupCongr hrange
  exact hT.of_injective ((e2.toMonoidHom.comp e1.symm.toMonoidHom).comp e3.symm.toMonoidHom)
    ((e2.injective.comp e1.symm.injective).comp e3.symm.injective)

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

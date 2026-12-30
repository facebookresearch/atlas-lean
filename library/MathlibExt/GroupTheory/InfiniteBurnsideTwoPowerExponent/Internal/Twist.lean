/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.Correct
import Mathlib.Tactic

/-!
# Simultaneous correction of the ends of a six-term chain

For a full stage with `EScale` and `128 ∣ n`, consider a quotient chain satisfying the `ChainSix`
hypotheses with an old finite middle subgroup. Both end extensions can be made old, allowing the
shift to change but not the four middle terms.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {G Q : Type} [Group G] [Group Q] {π : G →* Q}

/-- For surjective `π`, the property of admitting a finite-order lift is invariant under
conjugation. -/
private theorem old_conj (hs : Function.Surjective π) (g x : Q) : Old π
    (g * x * g⁻¹) ↔ Old π x := by
  have aux : ∀ g x : Q, Old π x → Old π (g * x * g⁻¹) := by
    rintro g _ ⟨v, hv, rfl⟩
    obtain ⟨u, rfl⟩ := hs g
    obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hv
    exact ⟨u * v * u⁻¹, isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by
      rw [conj_pow, he, mul_one, mul_inv_cancel]⟩, by rw [map_mul, map_mul, map_inv]⟩
  exact ⟨fun h => by simpa [mul_assoc] using aux g⁻¹ _ h, aux g x⟩

/-- For surjective `π`, the old-element test on a product is independent of the order of the two
factors. -/
private theorem old_swap (hs : Function.Surjective π) (x y : Q) : Old π (x * y) ↔ Old π
    (y * x) := by
  simpa [mul_assoc] using old_conj hs x (y * x)

/-- Conjugating the first term and changing the shift. -/
private theorem ShiftSix.twist {g x a b c d y q : Q} (h : ShiftSix g x a b c d y)
    (qa : Commute q a) (qb : Commute q b) (qc : Commute q c) :
    ShiftSix (g * q) (q⁻¹ * x * q) a b c d (g * (q * d * q⁻¹) * g⁻¹) := by
  have eq : ∀ z, Commute q z → g * q * z * (g * q)⁻¹ = g * z * g⁻¹ := by
    intro z hz
    rw [mul_assoc g q z, hz.eq]; group
  exact ⟨by rw [← h.first]; group, (eq _ qa).trans h.second, (eq _ qb).trans h.third,
    (eq _ qc).trans h.fourth, by group⟩

namespace EStageFull

variable {n : ℕ} {m : ℕ} {d : G → G → ℝ} {L Δ τ ρ : ℝ}
  (hS : EStageFull n L Δ τ d) (hC : EScale n L Δ τ ρ) [(rel d n L).Normal]
local notation "π₀" => QuotientGroup.mk' (rel d n L)
local notation "B" => G ⧸ rel d n L
include hS hC

/-- Any finite subgroup containing a new element lies in a class image. -/
theorem class_of_new {S : Subgroup B} [Finite S] (hne : ¬ ∀ z ∈ S, Old π₀ z) :
    ∃ E : EAxisId d n L, S ≤ E.1.map π₀ := by
  rcases hS.finite_subgroup_quotient hC.toESConst hC.small S with ⟨E, hE, h⟩ | ⟨R, hr, hker⟩
  · exact ⟨⟨E, hE⟩, h⟩
  · obtain ⟨σ, hσ⟩ := section_of_image π₀ S R hr.ge hker
    apply (hne ?_).elim
    intro z hz
    let a : S := ⟨z, hz⟩
    obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite a)
    exact ⟨σ a, isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [← map_pow, he, map_one]⟩, hσ a⟩

/-- A finite subgroup meeting a class image in a new element is contained in it. -/
theorem le_of_new {S : Subgroup B} [Finite S] {E : EAxisId d n L} {z : B}
    (hz : z ∈ S) (he : z ∈ E.1.map π₀) (hne : ¬ Old π₀ z) : S ≤ E.1.map π₀ := by
  obtain ⟨F, hf⟩ := hS.class_of_new hC (S := S) (fun h => hne (h _ hz))
  by_cases hk : ∃ k ∈ rel d n L, E = ecj hS.lhyp k F
  · obtain ⟨k, hk, rfl⟩ := hk
    intro u hu
    obtain ⟨v, hv, rfl⟩ := hf hu
    refine ⟨k * v * k⁻¹, mem_conjS.mpr (by simpa [mul_assoc] using hv), ?_⟩
    rw [map_mul, map_mul, map_inv, show π₀ k = 1 from (QuotientGroup.eq_one_iff k).2 hk]
    simp
  · push Not at hk
    exact (hne (hS.old_of_two_classes hC.toESConst hk he (hf hz))).elim

/-- When `4 ∣ n`, the class image has a dihedral coordinate detecting finite-order lifts. -/
theorem chart_for (h4 : 4 ∣ n) (E : EAxisId d n L) :
    Nonempty (Chart π₀ n (E.1.map π₀)) := by
  obtain ⟨θ, hu, ho⟩ := hS.class_coordinate hC.toESConst h4 E.2
  exact ⟨hS.isTame_map_mk hC.toESConst E.2 h4, θ, hu, ho⟩

private theorem prepare (hn : n = 128 * m) {F : Subgroup B} [Finite F]
    {g x a b c u y : B} (h : ShiftSix g x a b c u y) (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hu : u ∈ F) (hx : EndOf F x) (ho : ∀ z ∈ F, Old π₀ z) (hbad : ¬ OldEnd π₀ F x) :
    ∃ E : EAxisId d n L, ∃ D : Chart π₀ n (E.1.map π₀), F ≤ E.1.map π₀ ∧ x ∈ E.1.map π₀ ∧
      Old π₀ x ∧ a ∈ D.core ∧ b ∈ D.core ∧ c ∈ D.core := by
  obtain ⟨T, hfin, hf, hxt, -⟩ := two_cosets hx.act hx.sq
  obtain ⟨E, hE⟩ := hS.class_of_new hC (S := T)
    (fun h' => hbad (fun f hff => h' _ (T.mul_mem hxt (hf hff))))
  obtain ⟨D⟩ := hS.chart_for hC (by omega) E
  have hide : Old π₀ x := (old_conj QuotientGroup.mk_surjective g x).mp (by
    rw [h.first]; exact ho _ ha)
  have key : ∀ v ∈ F, ∀ w ∈ F, g * v * g⁻¹ = w → v ∈ D.core := by
    intro v hv w hw e
    refine D.trivial_of_old (hf.trans hE) ho (hE hxt) hide hbad hv ?_
    apply (old_conj QuotientGroup.mk_surjective g _).mp
    rw [show g * (x * v) * g⁻¹ = g * x * g⁻¹ * (g * v * g⁻¹) by group, h.first, e]
    exact ho _ (F.mul_mem ha hw)
  exact ⟨E, D, hf.trans hE, hE hxt, hide, key _ ha _ hb h.second, key _ hb _ hc h.third,
    key _ hc _ hu h.fourth⟩

private theorem one_end (hn : n = 128 * m) {F : Subgroup B} [Finite F]
    {g x a b c u y : B} (h : ShiftSix g x a b c u y) (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hu : u ∈ F) (hx : EndOf F x) (ho : ∀ z ∈ F, Old π₀ z) (hxu : Old π₀ (x * u)) :
    ∃ g' x', ShiftSix g' x' a b c u y ∧ EndOf F x' ∧ OldEnd π₀ F x' := by
  by_cases hl : OldEnd π₀ F x
  · exact ⟨g, x, h, hx, hl⟩
  obtain ⟨E, D, hf, hxe, hxo, h1, h2, h3⟩ := hS.prepare hC hn h ha hb hc hu hx ho hl
  have h4 := D.trivial_of_old hf ho hxe hxo hl hu hxu
  obtain ⟨q, hq, qa, qb, qc, qu⟩ := D.quarter hn h1 h2 h3 h4
  obtain ⟨hend, hold, -⟩ := D.correct hn hC.pos hq hf ho hxe hxo hx hl
  have sh := h.twist qa qb qc
  rw [qu.eq, mul_inv_cancel_right, h.last] at sh
  exact ⟨_, _, sh, hend, hold⟩

private theorem coupled (hn : n = 128 * m) {F : Subgroup B} [Finite F]
    {g x a b c u y : B} (h : ShiftSix g x a b c u y) (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hu : u ∈ F) (hx : EndOf F x) (hy : EndOf F y) (ho : ∀ z ∈ F, Old π₀ z)
    (hxu : ¬ Old π₀ (x * u)) : ∃ g' x' y', ShiftSix g' x' a b c u y' ∧ EndOf F x' ∧
      EndOf F y' ∧ OldEnd π₀ F x' ∧ OldEnd π₀ F y' := by
  have hl : ¬ OldEnd π₀ F x := fun h' => hxu (h' _ hu)
  obtain ⟨E, D, hf, hxe, hxo, h1, h2, h3⟩ := hS.prepare hC hn h ha hb hc hu hx ho hl
  obtain ⟨q, hq, qa, qb, qc, -⟩ := D.quarter hn h1 h2 h3 h3
  obtain ⟨hend, hold, -⟩ := D.correct hn hC.pos hq hf ho hxe hxo hx hl
  let e := MulAut.conj g
  let U := F.comap e.toMonoidHom
  have equiv : ∀ t : B, t ∈ U ↔ e t ∈ F := fun _ => Iff.rfl
  have hU : Finite U := Finite.of_injective (fun t : U => (⟨e t, t.2⟩ : F))
    (fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he)))
  have ex : e x = a := h.first
  have eu : e u = y := h.last
  have hux : x ∈ U := (equiv x).mpr (ex.symm ▸ ha)
  have hUo : ∀ t ∈ U, Old π₀ t := fun t ht => (old_conj QuotientGroup.mk_surjective g t).mp
    (ho (e t) ((equiv t).mp ht))
  have he : EndOf U u := by
    constructor
    · intro f hff
      rw [equiv, map_mul, map_mul, map_inv, eu]
      exact hy.act _ ((equiv _).mp hff)
    · rw [equiv, map_mul, eu]; exact hy.sq
  obtain ⟨T, hfin, hut, ht, -⟩ := two_cosets he.act he.sq
  have hte : T ≤ E.1.map π₀ := hS.le_of_new hC (T.mul_mem (hut hux) ht)
    ((E.1.map π₀).mul_mem hxe (hf hu)) hxu
  have hubad : ¬ OldEnd π₀ U u := fun h' => hxu ((old_swap QuotientGroup.mk_surjective u x).mp
    (h' _ hux))
  obtain ⟨hend', hold', hqq⟩ := D.correct hn hC.pos hq (hut.trans hte) hUo
    (hf hu) (ho _ hu) he hubad
  let v := q⁻¹ * u * q
  have sh := h.twist qa qb qc
  rw [hqq] at sh
  refine ⟨g * q, q⁻¹ * x * q, e v, sh, hend, ⟨?_, ?_⟩, hold, ?_⟩
  · intro f hff
    have hm := hend'.act (e.symm f) ((equiv _).mpr (by rwa [e.apply_symm_apply]))
    have h' := (equiv _).mp hm
    rwa [map_mul, map_mul, map_inv, e.apply_symm_apply] at h'
  · rw [← map_mul]; exact (equiv _).mp hend'.sq
  · intro f hff
    have hm := hold' (e.symm f) ((equiv _).mpr (by rwa [e.apply_symm_apply]))
    have h' : Old π₀ (e (v * e.symm f)) := (old_conj QuotientGroup.mk_surjective g _).mpr hm
    rwa [map_mul, e.apply_symm_apply] at h'

/-- For a full stage with `EScale` and `128 ∣ n`, consider a quotient chain satisfying the
`ChainSix` hypotheses with an old finite middle subgroup. If `ChainSix G` holds, the four middle
terms satisfy the six-term relation. -/
theorem chain_old_middle (hn : n = 128 * m) (hchain : ChainSix G)
    {F : Subgroup B} [Finite F] {g x a b c u y : B} (h : ShiftSix g x a b c u y)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hu : u ∈ F) (hx : EndOf F x) (hy : EndOf F y)
    (ho : ∀ z ∈ F, Old π₀ z) : u = b * a⁻¹ * c := by
  have h4 : 4 ∣ n := by omega
  by_cases hxu : Old π₀ (x * u)
  · have hya : Old π₀ (y * a) := by
      apply (old_swap QuotientGroup.mk_surjective a y).mp
      have e := (old_conj (π := π₀) QuotientGroup.mk_surjective g (x * u)).mpr hxu
      rwa [show g * (x * u) * g⁻¹ = g * x * g⁻¹ * (g * u * g⁻¹) by group, h.first, h.last] at e
    obtain ⟨g', x', h', hx', hl⟩ := hS.one_end hC hn h ha hb hc hu hx ho hxu
    obtain ⟨g'', y', h'', hy', hr⟩ := hS.one_end hC hn h'.reverse hu hc hb ha hy ho hya
    exact hS.chain_of_old_ends hC h4 hchain h''.reverse ha hb hc hu hx' hy' ho hl hr
  · obtain ⟨g', x', y', h', hx', hy', hl, hr⟩ := hS.coupled hC hn h ha hb hc hu hx hy ho hxu
    exact hS.chain_of_old_ends hC h4 hchain h' ha hb hc hu hx' hy' ho hl hr

end EStageFull
end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.ClosedSubgroups
public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.NormalizerLine
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Topologically quasinormal subgroups in general position

Let `Q` be a topologically quasinormal subgroup of a locally compact group without small subgroups.
The one-parameter subgroups in the normalizer of `Q` form a linear subspace. This file studies the
situation where every other one-parameter subgroup generates the group together with `Q`: it gives
conditions under which one-parameter subgroups lie in the normalizer or in the core of `Q`.
-/

public section

open Filter Topology MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33Wanted
open scoped Pointwise commutatorElement

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

/-- The subgroup of values of a one-parameter subgroup. -/
@[expose] def Line.range {G : Type} [Group G] [TopologicalSpace G] (b : Line G) : Subgroup G where
  carrier := Set.range b.fn
  one_mem' := ⟨0, b.zero⟩
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, b.add x y⟩
  inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, b.neg x⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] {Q : Subgroup G}

/-- The normalizer. -/
abbrev Nor (Q : Subgroup G) : Subgroup G := Subgroup.normalizer (Q : Set G)

variable [NoSmallSubgroups G]

/-- The one-parameter subgroups that normalize `Q`. -/
@[expose] noncomputable def nLine (hQ : IsTopologicallyQuasinormal Q) : Submodule ℝ (Line G) :=
  lineSub (Nor Q) (isClosed_normalizer hQ.1)

/-- One value at a nonzero time decides whether a one-parameter subgroup normalizes `Q`. -/
lemma mem_nLine_of_ne {hQ : IsTopologicallyQuasinormal Q} {a : Line G} {t : ℝ} (ht : t ≠ 0)
    (h : a.fn t ∈ Nor Q) : a ∈ nLine hQ := line_mem_normalizer hQ a ht h

/-- Elements of the normalizer preserve the one-parameter subgroups that normalize `Q`. -/
lemma Ad_mem_nLine {hQ : IsTopologicallyQuasinormal Q} {a : Line G} (ha : a ∈ nLine hQ) {g : G}
    (hg : g ∈ Nor Q) : Ad g a ∈ nLine hQ := fun t => mul_mem (mul_mem hg (ha t)) (inv_mem hg)

private lemma mem_nLine_of_abelian (hQ : IsTopologicallyQuasinormal Q) {K : Subgroup G}
    [hKn : K.Normal] (hK : IsClosed (K : Set G)) (hQK : Q ≤ K) (hKN : K ≤ Nor Q)
    (hab : ∀ x y : G, ⁅x, y⁆ ∈ K) (a : Line G) : a ∈ nLine hQ := by
  by_contra ha
  have hU : {e : Line G | a - e ∉ nLine hQ} ∈ 𝓝 0 :=
    ((Submodule.isClosed_of_finiteDimensional (nLine hQ)).isOpen_compl.preimage
      (continuous_const.sub continuous_id)).mem_nhds (by simpa using ha)
  obtain ⟨R, hR, hball⟩ := mem_nhds_zero_iff.mp hU
  obtain ⟨W, hW, hWe⟩ := exists_line_of_mem_nhds (G := G) R
  obtain ⟨n, k, hk, hnk, hn⟩ : ∃ n : ℤ, ∃ k ∈ K, a.fn 1 ^ n * k ∈ W ∧ n ≠ 0 := by
    by_contra! hcon
    exact ha (mem_nLine_of_ne one_ne_zero (mem_normalizer_of_escapes hQ
      ⟨W, hW, fun n q hq h => hcon n q (hQK hq) h⟩))
  obtain ⟨e, he, he1⟩ := hWe _ hnk
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hb : (n : ℝ) • a - e ∈ nLine hQ := by
    refine mem_nLine_of_ne one_ne_zero (hKN ?_)
    have h1 := sub_fn_mod hK (x := (n : ℝ) • a) (y := e) (fun s t => hab _ _) 1
    have h2 : ((n : ℝ) • a).fn 1 * (e.fn 1)⁻¹ ∈ K := by
      rw [he1, smul_fn, a.zpow,
        show a.fn 1 ^ n * (a.fn 1 ^ n * k)⁻¹ = a.fn 1 ^ n * k⁻¹ * (a.fn 1 ^ n)⁻¹ by group]
      exact hKn.conj_mem _ (inv_mem hk) _
    exact inv_mem_iff.mp ((K.mul_mem_cancel_right h2).mp h1)
  have hd : a - (n : ℝ)⁻¹ • e ∈ nLine hQ := by
    simpa [smul_sub, smul_smul, hn0] using (nLine hQ).smul_mem (n : ℝ)⁻¹ hb
  refine hball (smul_mem_ball he ?_ : (n : ℝ)⁻¹ • e ∈ ball G R) hd
  rw [abs_inv]
  exact mul_le_of_le_one_left hR.le
    (inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs hn))

/-- General position: there are one-parameter subgroups outside the normalizer of `Q`, and each of
them generates a dense subgroup together with `Q`. -/
structure Full (hQ : IsTopologicallyQuasinormal Q) : Prop where
  /-- One-parameter subgroups outside the normalizer generate a dense subgroup together with `Q`. -/
  dense : ∀ b : Line G, b ∉ nLine hQ → ∀ H : Subgroup G, IsClosed (H : Set G) → Q ≤ H →
    (∀ t, b.fn t ∈ H) → H = ⊤
  /-- Some one-parameter subgroup does not normalize `Q`. -/
  ex : ∃ b : Line G, b ∉ nLine hQ

namespace Full
variable {hQ : IsTopologicallyQuasinormal Q} (h : Full hQ)
include h

private lemma right {b : Line G} (hb : b ∉ nLine hQ) {X : Set G} (hX : IsClosed X)
    (hm : ∀ t, ∀ q ∈ Q, b.fn t * q ∈ X) (g : G) : g ∈ X := by
  have h1 := h.dense b hb (b.range ⊔ Q).topologicalClosure
    (Subgroup.isClosed_topologicalClosure _)
    (le_sup_right.trans (Subgroup.le_topologicalClosure _))
    fun t => (le_sup_left.trans (Subgroup.le_topologicalClosure (b.range ⊔ Q))) ⟨t, rfl⟩
  have h2 : g ∈ ((b.range ⊔ Q).topologicalClosure : Set G) := by rw [h1]; trivial
  rw [coe_closure_sup hQ] at h2
  refine closure_minimal ?_ hX h2
  rintro _ ⟨_, ⟨t, rfl⟩, q, hq, rfl⟩
  exact hm t q hq

private lemma left {b : Line G} (hb : b ∉ nLine hQ) {X : Set G} (hX : IsClosed X)
    (hm : ∀ t, ∀ q ∈ Q, q * b.fn t ∈ X) (g : G) : g ∈ X := by
  have := h.right hb (X := (fun x => x⁻¹) ⁻¹' X) (hX.preimage continuous_inv) (fun t q hq => by
    simpa [b.neg] using hm (-t) q⁻¹ (inv_mem hq)) g⁻¹
  simpa using this

/-- Some conjugate of `Q` does not lie in the normalizer of `Q`. -/
lemma out : ∃ q ∈ Q, ∃ g : G, g * q * g⁻¹ ∉ Nor Q := by
  by_contra! hcon
  obtain ⟨b, hb⟩ := h.ex
  apply hb
  let K := (Nor Q).normalCore
  have hK : IsClosed (K : Set G) := (Nor Q).normalCore_isClosed (isClosed_normalizer hQ.1)
  have hQK : Q ≤ K := fun q hq g => hcon q hq g
  have hmk {x : G} (hx : x ∈ Q) : (QuotientGroup.mk' K) x = 1 :=
    (QuotientGroup.eq_one_iff x).mpr (hQK hx)
  have hcomm {x y : G} : ⁅x, y⁆ ∈ K ↔ Commute (QuotientGroup.mk' K x) (QuotientGroup.mk' K y) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).symm
  have h1 (t : ℝ) (x : G) : ⁅x, b.fn t⁆ ∈ K := by
    refine h.right hb (X := {x | ⁅x, b.fn t⁆ ∈ K}) (hK.preimage
      (f := fun x => ⁅x, b.fn t⁆) (by simp only [commutatorElement_def]; fun_prop))
      (fun s q hq => ?_) x
    change ⁅_, _⁆ ∈ K
    rw [hcomm, map_mul, hmk hq, mul_one, ← hcomm, commutatorElement_eq_one_iff_mul_comm.mpr
      (by rw [← b.add, ← b.add, add_comm])]
    exact K.one_mem
  refine mem_nLine_of_abelian hQ hK hQK (Subgroup.normalCore_le _) (fun x y => ?_) b
  refine h.right hb (X := {y | ⁅x, y⁆ ∈ K}) (hK.preimage
    (f := fun y => ⁅x, y⁆) (by simp only [commutatorElement_def]; fun_prop)) (fun s q hq => ?_) y
  change ⁅_, _⁆ ∈ K
  rw [hcomm, map_mul, hmk hq, mul_one, ← hcomm]
  exact h1 s x

/-- If all one-parameter subgroups normalize every topologically quasinormal subgroup with more of
them than `Q`, then those whose conjugates all normalize `Q` lie in `Q`. -/
lemma core (hcod : ∀ (R : Subgroup G) (hR : IsTopologicallyQuasinormal R),
      lineSub Q hQ.1 < lineSub R hR.1 → ∀ a, a ∈ nLine hR)
    {a : Line G} (ha : ∀ g, Ad g a ∈ nLine hQ) : a ∈ lineSub Q hQ.1 := by
  by_contra hna
  obtain ⟨b, hb⟩ := h.ex
  let K := (Nor Q).normalCore
  have hR := isTopologicallyQuasinormal_sup hQ K
  set R := (Q ⊔ K).topologicalClosure
  have hQR : Q ≤ R := le_sup_left.trans (Subgroup.le_topologicalClosure _)
  have hKR : K ≤ R := le_sup_right.trans (Subgroup.le_topologicalClosure _)
  have hRN : R ≤ Nor Q := Subgroup.topologicalClosure_minimal _
    (sup_le Subgroup.le_normalizer (Subgroup.normalCore_le _)) (isClosed_normalizer hQ.1)
  have hall := hcod R hR (lt_of_le_of_ne (fun c hc t => hQR (hc t)) fun he => hna (by
    rw [he]; exact fun t => hKR fun g => ha g t))
  have htop : Nor R = ⊤ := h.dense b hb _ (isClosed_normalizer hR.1)
    (hQR.trans Subgroup.le_normalizer) (hall b)
  obtain ⟨q, hq, g, hg⟩ := h.out
  have hgR : g ∈ Nor R := by rw [htop]; trivial
  exact hg (hRN ((Subgroup.mem_normalizer_iff.mp hgR q).mp (hQR hq)))

private lemma conj_all {q : G} {x : Line G} (hx : x ∉ nLine hQ)
    (hc : ∀ t, (x.fn t)⁻¹ * q * x.fn t ∈ Nor Q) (g : G) : g * q * g⁻¹ ∈ Nor Q := by
  have := h.right hx (X := {g | g⁻¹ * q * g ∈ Nor Q}) ((isClosed_normalizer hQ.1).preimage
    (f := fun g => g⁻¹ * q * g) (by fun_prop)) (fun t r hr => ?_) g⁻¹
  · simpa using this
  · have hr' := Subgroup.le_normalizer (H := Q) hr
    change _ ∈ Nor Q
    rw [show (x.fn t * r)⁻¹ * q * (x.fn t * r) = r⁻¹ * ((x.fn t)⁻¹ * q * x.fn t) * r by group]
    exact mul_mem (mul_mem (inv_mem hr') (hc t)) hr'

/-- An element of `Q` with a conjugate outside the normalizer fixes, modulo a closed normal subgroup
in the normalizer, only one-parameter subgroups that normalize `Q`. -/
lemma mem_nLine_of_fixed {K : Subgroup G} [hKn : K.Normal] {hK : IsClosed (K : Set G)}
    (hKN : K ≤ Nor Q) {q : G} (hq : q ∈ Q) (hout : ∃ g, g * q * g⁻¹ ∉ Nor Q) {x : Line G}
    (hx : Ad q x - x ∈ lineSub K hK) : x ∈ nLine hQ := by
  by_contra hxn
  obtain ⟨g, hg⟩ := hout
  refine hg (h.conj_all hxn (fun t => ?_) g)
  have h1 := mul_inv_mem_of_sub_mem hx t
  rw [Ad_fn] at h1
  rw [show (x.fn t)⁻¹ * q * x.fn t =
    (x.fn t)⁻¹ * (q * x.fn t * q⁻¹ * (x.fn t)⁻¹) * ((x.fn t)⁻¹)⁻¹ * q by group]
  exact mul_mem (hKN (hKn.conj_mem _ h1 _)) (Subgroup.le_normalizer hq)

/-- If brackets with a one-parameter subgroup outside the normalizer preserve a subspace of the
normalizer, then all conjugates of this subspace normalize `Q`. -/
lemma Ad_mem_of_stable {S : Submodule ℝ (Line G)} (hS : S ≤ nLine hQ) {x : Line G}
    (hx : ∀ s ∈ S, ⁅x, s⁆ ∈ S) (hxn : x ∉ nLine hQ) {s : Line G} (hs : s ∈ S) (g : G) :
    Ad g s ∈ nLine hQ := by
  intro t
  refine h.left hxn (X := {g | g * s.fn t * g⁻¹ ∈ Nor Q}) ((isClosed_normalizer hQ.1).preimage
    (f := fun g => g * s.fn t * g⁻¹) (by fun_prop)) (fun r q hq => ?_) g
  have h1 := Ad_mem_nLine (hS (Ad_mem_of_lie_mem hx r hs)) (Subgroup.le_normalizer hq) t
  change _ ∈ Nor Q
  rwa [← Ad_mul, Ad_fn] at h1

/-- If `b` does not normalize `Q`, then `b 1` and `Q` generate a dense subgroup. -/
lemma hull_eq_top {b : Line G} (hb : b ∉ nLine hQ) : hull Q (b.fn 1) = ⊤ := by
  have hJ := isClosed_hull Q (b.fn 1)
  set J := hull Q (b.fn 1)
  let P : Subgroup G := ⨅ t : ℝ, J.comap (MulAut.conj (b.fn t)).toMonoidHom
  have hmem {y : G} : y ∈ P ↔ ∀ t, b.fn t * y * (b.fn t)⁻¹ ∈ J := Subgroup.mem_iInf
  have hP : IsClosed (P : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun t =>
      hJ.preimage (show Continuous fun y => b.fn t * y * (b.fn t)⁻¹ by fun_prop)
  have hQP : Q ≤ P := fun q hq => hmem.mpr fun t => by
    simpa [b.neg] using conj_mem_of_line hQ hJ (le_hull _ _) b one_ne_zero (mem_hull _ _) (-t) hq
  have hPn : P.Normal := by
    refine ⟨fun y hy g => h.right hb (X := {g | g * y * g⁻¹ ∈ P}) (hP.preimage
      (f := fun g => g * y * g⁻¹) (by fun_prop)) (fun t q hq => hmem.mpr fun s => ?_) g⟩
    have h2 := hmem.mp (mul_mem (mul_mem (hQP hq) hy) (inv_mem (hQP hq))) (s + t)
    rw [b.add] at h2
    convert h2 using 1
    group
  by_cases hl : ∃ a ∈ lineSub P hP, a ∉ nLine hQ
  · obtain ⟨a, ha, han⟩ := hl
    exact top_le_iff.mp ((h.dense a han P hP hQP ha).symm.le.trans fun y hy => by
      simpa [b.zero] using hmem.mp hy 0)
  -- otherwise small elements of `P` lie in the core of the normalizer
  exfalso
  push Not at hl
  obtain ⟨W, hW, hWP⟩ := exists_mem_lineSub hP
  have hWK {y : G} (hy : y ∈ P) (hyW : y ∈ W) : y ∈ (Nor Q).normalCore := by
    obtain ⟨a, ha, rfl⟩ := hWP y hy hyW
    exact fun g => hl (Ad g a) (Ad_mem_lineSub ha g) 1
  obtain ⟨q, hq, g, hg⟩ := h.out
  refine hg (h.conj_all hb (fun t => ?_) g)
  let f : ℝ → G := fun t => (b.fn t)⁻¹ * q * b.fn t * q⁻¹
  have hf : Continuous f := by have := b.cont; fun_prop
  have hfP (t : ℝ) : f t ∈ P :=
    mul_mem (by simpa using hPn.conj_mem q (hQP hq) (b.fn t)⁻¹) (inv_mem (hQP hq))
  have hopen (t : ℝ) : ∀ᶠ s in 𝓝 t, f s * (f t)⁻¹ ∈ (Nor Q).normalCore := by
    have h1 : Tendsto (fun s => f s * (f t)⁻¹) (𝓝 t) (𝓝 1) := by
      simpa using (hf.tendsto t).mul_const (f t)⁻¹
    filter_upwards [h1 hW] with s hs using hWK (mul_mem (hfP s) (inv_mem (hfP t))) hs
  have hclopen : IsClopen {t | f t ∈ (Nor Q).normalCore} := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht => ?_),
      isOpen_iff_mem_nhds.mpr fun t ht => ?_⟩
    · filter_upwards [hopen t] with s hs hsK
      exact ht (by simpa using mul_mem (inv_mem hs) hsK)
    · filter_upwards [hopen t] with s hs
      simpa using mul_mem hs ht
  have huniv := hclopen.eq_univ ⟨0, by simp [f, b.zero, one_mem]⟩
  have htK : f t ∈ (Nor Q).normalCore := (huniv ▸ Set.mem_univ t : t ∈ {t | f t ∈ _})
  simpa [f] using mul_mem (Subgroup.normalCore_le _ htK) (Subgroup.le_normalizer hq)

end Full

/-! ### Bounded orbits -/

private lemma exists_small_time {R : ℝ} (hR : 0 < R) {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ ball G R, ∀ s : ℝ, |s| ≤ d → a.fn s ∈ W := by
  obtain ⟨k, hk⟩ := exists_scale_subset hW
  refine ⟨R / (k + 1), by positivity, fun a ha s hs => hk (mem_scale_of_ball ha ?_)⟩
  rw [le_div_iff₀ (by positivity)] at hs
  nlinarith [abs_nonneg s]

/-- One-parameter subgroups with bounded orbits under an element of `Q`, modulo a closed normal
subgroup in `Q`, are fixed modulo the normalizer. -/
lemma sub_mem_nLine_of_bounded (hQ : IsTopologicallyQuasinormal Q) {K : Subgroup G}
    [hKn : K.Normal] (hK : IsClosed (K : Set G)) (hKQ : K ≤ Q) {q : G} (hq : q ∈ Q) {v : Line G}
    (hb : ∀ f : Line G →ₗ[ℝ] ℝ, (∀ z ∈ lineSub K hK, f z = 0) →
      ∃ C, ∀ j : ℤ, |f (Ad (q ^ j) v)| ≤ C) : Ad q v - v ∈ nLine hQ := by
  obtain ⟨E, hE0, hE⟩ := exists_projection (lineSub K hK)
  obtain ⟨R, hR, hball⟩ := exists_ball_of_functionals (u := fun j : ℤ => E (Ad (q ^ j) v))
    fun f => hb (f ∘ₗ E) fun z hz => by rw [LinearMap.comp_apply, hE0 z hz, map_zero]
  obtain ⟨S, hS, hvS⟩ := exists_mem_ball v
  obtain ⟨W, hW, hWQ⟩ := exists_nhds_mul_subgroup hQ.1
  obtain ⟨C, hC, hC1, hCW⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hW)
  obtain ⟨W₁, hW₁, hW₁C⟩ : ∃ W₁ ∈ 𝓝 (1 : G), ∀ u ∈ W₁, ∀ w ∈ W₁, u⁻¹ * w ∈ C := by
    have h1 : Tendsto (fun p : G × G => p.1⁻¹ * p.2) (𝓝 1 ×ˢ 𝓝 1) (𝓝 1) := by
      simpa [nhds_prod_eq] using
        (show Continuous fun p : G × G => p.1⁻¹ * p.2 by fun_prop).tendsto (1, 1)
    obtain ⟨W₁, hW₁, h⟩ := mem_prod_same_iff.mp (h1 (mem_interior_iff_mem_nhds.mp hC1))
    exact ⟨W₁, hW₁, fun u hu w hw => h (Set.mk_mem_prod hu hw)⟩
  obtain ⟨d₁, hd₁, h₁⟩ := exists_small_time hR hW₁
  obtain ⟨d₂, hd₂, h₂⟩ := exists_small_time hS hW₁
  have key : ∀ s : ℝ, |s| ≤ min d₁ d₂ → (v.fn s)⁻¹ * q * v.fn s ∈ Q := by
    intro s hs
    have hsub : (hull Q ((v.fn s)⁻¹ * q * v.fn s) : Set G) ⊆ W * (Q : Set G) := fun x hx => by
      refine Set.mul_subset_mul_right (hCW.trans interior_subset) (mem_of_mem_hull hQ hx
        (IsClosed.mul_left_of_isCompact hQ.1 hC) fun j r hr => ?_)
      have h2 := mul_inv_mem_of_sub_mem (hK := hK) (a := Ad (q ^ j) v) (b := E (Ad (q ^ j) v))
        (by rw [← neg_sub]; exact Submodule.neg_mem _ (hE _)) s
      have hw := h₁ _ (hball j) s (hs.trans (min_le_left _ _))
      set w := (E (Ad (q ^ j) v)).fn s
      refine ⟨(v.fn s)⁻¹ * w, hW₁C _ (h₂ v hvS s (hs.trans (min_le_right _ _))) _ hw,
        w⁻¹ * ((Ad (q ^ j) v).fn s * w⁻¹) * (w⁻¹)⁻¹ * (q ^ j * r),
        mul_mem (hKQ (hKn.conj_mem _ h2 _)) (mul_mem (zpow_mem hq j) hr), ?_⟩
      have h3 := conj_zpow (i := j) (a := (v.fn s)⁻¹) (b := q)
      rw [inv_inv] at h3
      rw [h3, Ad_fn]
      group
    rw [← hWQ _ (le_hull Q _) hsub]
    exact mem_hull Q _
  have hw : -Ad q⁻¹ v + v ∈ nLine hQ := by
    refine fun t => Subgroup.le_normalizer (hQ.1.mem_of_tendsto (add_limit (-Ad q⁻¹ v) v t) ?_)
    have h1 : ∀ᶠ n : ℕ in atTop, |1 / (n : ℝ)| ≤ min d₁ d₂ := by
      have h2 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).abs
      rw [abs_zero] at h2
      exact h2.eventually_le_const (lt_min hd₁ hd₂)
    filter_upwards [Nat.hyperfilter_le_atTop h1] with n hn
    refine zpow_mem ?_ _
    convert mul_mem (inv_mem hq) (key _ hn) using 1
    rw [neg_fn, Ad_fn]
    group
  have h3 := Ad_mem_nLine hw (Subgroup.le_normalizer hq)
  rwa [map_add, map_neg, Ad_Ad_inv, neg_add_eq_sub] at h3

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

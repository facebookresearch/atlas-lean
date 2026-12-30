/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineAdicSpectra
public import MathlibExt.RingTheory.AdicRationalLifts
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Containment of rational domains over an adic ring

On the adic spectrum with the full ring as plus ring, inclusion of annular rational domains
induces a unique continuous coefficient-preserving homomorphism of their chart rings.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibExt.RingTheory.AdicRationalRingModels.AnnularChart

open MathlibExt.AlgebraicGeometry.AffineAdicSpectra
open TopologicalSpace Topology

section Valuations

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

private theorem unit_of_valuations (d : A) (hd : d ∈ Ring.jacobson A) (x : B)
    (h : ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation B Γ),
      (∀ a : A, w (algebraMap A B a) ≤ 1) → w (algebraMap A B d) < 1 → w x ≠ 0) :
    IsUnit x := by
  by_contra hx
  obtain ⟨M, hM, hxM⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (mt Ideal.span_singleton_eq_top.mp hx)
  let _ := Ideal.Quotient.field M
  let f := (Ideal.Quotient.mk M).comp (algebraMap A B)
  have hn : Ideal.span {f.rangeRestrict d} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨z, rfl⟩ := f.rangeRestrict_surjective y
    have hz : f d * f z = 1 := congrArg Subtype.val hy
    have hm := ((Ring.mem_jacobson_iff.mp hd) (-z)).map f
    rw [map_add, map_mul, map_neg, mul_neg, hz, map_one, neg_add_cancel] at hm
    exact hm.ne_zero rfl
  obtain ⟨V, hv, hvd⟩ := Ideal.image_subset_nonunits_valuationSubring _ hn
  apply h (V.valuation.comap (Ideal.Quotient.mk M)) (fun a ↦
    (V.valuation_le_one_iff _).mpr (hv ⟨a, rfl⟩))
    (V.mem_nonunits_iff.mp (hvd ⟨f.rangeRestrict d, Ideal.subset_span rfl, rfl⟩))
  rw [Valuation.comap_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hxM (Ideal.subset_span rfl)),
    map_zero]

open Polynomial in
private theorem integral_of_valuations (x : B)
    (h : ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation B Γ),
      (∀ a : A, w (algebraMap A B a) ≤ 1) → w x ≤ 1) : IsIntegral A x := by
  by_contra hx
  let S : Submonoid B :=
    { carrier := {y | ∃ p : A[X], p.Monic ∧ aeval x p = y}
      one_mem' := ⟨1, monic_one, map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨p * q, hp.mul hq, map_mul _ _ _⟩ }
  have hS : Disjoint ((⊥ : Ideal B) : Set B) (S : Set B) := by
    apply Set.disjoint_left.mpr
    rintro y hy ⟨p, hp, he⟩
    exact hx ⟨p, hp, he.trans (Ideal.mem_bot.mp hy)⟩
  obtain ⟨M, hM, _, hdis⟩ := Ideal.exists_le_prime_disjoint _ _ hS
  let K := FractionRing (B ⧸ M)
  let f := (algebraMap (B ⧸ M) K).comp (Ideal.Quotient.mk M)
  let _ := (f.comp (algebraMap A B)).toAlgebra
  have hn : f x ∉ (integralClosure A K).toSubring := by
    rintro ⟨p, hp, he⟩
    apply Set.disjoint_left.mp hdis _ ⟨p, hp, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective (B ⧸ M) K
    rw [map_zero]
    change f (aeval x p) = 0
    rw [aeval_def, hom_eval₂]
    exact he
  obtain ⟨V, hv, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  exact hxV ((V.valuation_le_one_iff _).mp (h (V.valuation.comap f) (fun a ↦
    (V.valuation_le_one_iff _).mpr (hv ((integralClosure A K).algebraMap_mem a)))))

end Valuations

variable {R : Type} [CommRing R] {I : Ideal R} [TopologicalSpace R]

section Truncation

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

open Classical in
private def cut (δ a : Γ) : Γ := if ∃ n : ℕ, δ ^ n ≤ a then a else 0

private theorem cut_le (δ a : Γ) : cut δ a ≤ a := by
  unfold cut
  split
  · exact le_rfl
  · exact zero_le

private theorem cut_mono (δ : Γ) : Monotone (cut δ) := by
  intro a b hab
  by_cases h : ∃ n : ℕ, δ ^ n ≤ a
  · have hb : ∃ n : ℕ, δ ^ n ≤ b := by
      obtain ⟨n, hn⟩ := h
      exact ⟨n, hn.trans hab⟩
    simpa only [cut, ite_eq_left h, ite_eq_left hb] using hab
  · rw [cut, ite_eq_right h]
    exact zero_le

private theorem cut_mul (δ a b : Γ) (ha : a ≤ 1) (hb : b ≤ 1) :
    cut δ (a * b) = cut δ a * cut δ b := by
  by_cases h : ∃ n : ℕ, δ ^ n ≤ a * b
  · obtain ⟨n, hn⟩ := h
    unfold cut
    rw [ite_eq_left ⟨n, hn⟩, ite_eq_left ⟨n, hn.trans (mul_le_of_le_one_right' hb)⟩,
      ite_eq_left ⟨n, hn.trans (mul_le_of_le_one_left' ha)⟩]
  · unfold cut
    rw [ite_eq_right h]
    split
    · next h₁ =>
      obtain ⟨m, hm⟩ := h₁
      have h₂ : ¬ ∃ n : ℕ, δ ^ n ≤ b := by
        rintro ⟨n, hn⟩
        exact h ⟨m + n, by rw [pow_add]; exact mul_le_mul' hm hn⟩
      rw [ite_eq_right h₂, mul_zero]
    · rw [zero_mul]

private def truncate (v : Valuation R Γ) (hv : ∀ x, v x ≤ 1) (δ : Γ) : Valuation R Γ where
  toFun x := cut δ (v x)
  map_zero' := le_antisymm ((cut_le _ _).trans (map_zero v).le) (zero_le)
  map_one' := by rw [map_one, cut, ite_eq_left ⟨0, (pow_zero _).le⟩]
  map_mul' a b := by rw [map_mul, cut_mul δ _ _ (hv a) (hv b)]
  map_add_le_max' a b := ((cut_mono δ) (v.map_add a b)).trans (cut_mono δ).map_max.le

private theorem cut_pos {δ a : Γ} (h : cut δ a ≠ 0) :
    (∃ n : ℕ, δ ^ n ≤ a) ∧ cut δ a = a := by
  unfold cut at *
  split at h
  · next ha => exact ⟨ha, ite_eq_left ha⟩
  · exact (h rfl).elim

private theorem cut_compare {δ a b : Γ} (h : cut δ b ≠ 0) (hab : cut δ a ≤ cut δ b) :
    a ≤ b := by
  obtain ⟨⟨n, hn⟩, hb⟩ := cut_pos h
  by_contra! h'
  have ha : cut δ a = a := ite_eq_left ⟨n, hn.trans h'.le⟩
  rw [ha, hb] at hab
  exact h'.not_ge hab

private theorem continuous_truncate (hi : IsAdic I) (v : Valuation R Γ) (hv : ∀ x, v x ≤ 1)
    (δ : Γ) (hδ : 0 < δ) (hδ' : δ < 1)
    (hs : ∀ n : ℕ, ∃ m, ∀ x ∈ I ^ m, v x ≤ δ ^ n) :
    IsContinuous (Spectrum.mk (ValuativeRel.ofValuation (truncate v hv δ))) := by
  intro b
  let u := truncate v hv δ
  change IsOpen {a | ¬ u b ≤ u a}
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  have ha' : u a < u b := lt_of_not_ge ha
  have hb : cut δ (v b) ≠ 0 := (lt_of_le_of_lt (zero_le) ha').ne'
  obtain ⟨⟨n, hn⟩, he⟩ := cut_pos hb
  obtain ⟨m, hm⟩ := hs (n + 1)
  apply ((hi.hasBasis_nhds a).mem_iff).mpr
  refine ⟨m, trivial, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : u x < u b := by
    change cut δ (v x) < cut δ (v b)
    rw [he]
    apply lt_of_le_of_lt ((cut_le _ _).trans (hm x hx))
    exact (pow_lt_pow_right_of_lt_one₀ hδ hδ' (Nat.lt_succ_self n)).trans_le hn
  exact not_le.mpr ((u.map_add a x).trans_lt (max_lt ha' hx'))

end Truncation

/-- The rational domain of a chart with numerators $T$ and denominator $s$ consists of the
valuations $v$ with $v(s) \ne 0$ and $v(t) \le v(s)$ for every $t \in T$. -/
@[expose] public def domain (P : AnnularChart R I) (v : Spectrum R) : Prop :=
  ¬ v.relation.vle P.s 0 ∧ ∀ t ∈ P.T, v.relation.vle t P.s

omit [TopologicalSpace R] in
private theorem map_ideal (P : AnnularChart R I) : I.map P.φ = P.J := by
  rw [φ, ← Ideal.map_map]
  rfl

private theorem inequalities (P Q : AnnularChart R I) (hi : IsAdic I)
    (h : ∀ v ∈ Spa (⊤ : Subring R), Q.domain v → P.domain v)
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Q.L Γ)
    (hw : ∀ a, w (Q.inc a) ≤ 1) (hδ : w (Q.inc Q.d) < 1) :
    w (Q.coeff P.s) ≠ 0 ∧ ∀ t ∈ P.T, w (Q.coeff t) ≤ w (Q.coeff P.s) := by
  let v := w.comap Q.coeff
  let δ := v Q.s
  have hδ0 : 0 < δ := pos_iff_ne_zero.mpr
    ((coefficient_denominator R I Q.T Q.s).map w).ne_zero
  have hv (a : R) : v a ≤ 1 := hw (Q.φ a)
  let u := truncate v hv δ
  have hs (n : ℕ) : ∃ m, ∀ x ∈ I ^ m, v x ≤ δ ^ n := by
    obtain ⟨m, hm⟩ := Q.cofinal_completed
    refine ⟨m * n, fun x hx ↦ ?_⟩
    have he : Q.φ x ∈ Ideal.span {Q.d ^ n} := by
      rw [← Ideal.span_singleton_pow]
      apply Ideal.pow_right_mono hm n
      rw [← pow_mul, ← Q.map_ideal, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp he
    change w (Q.inc (Q.φ x)) ≤ w (Q.inc Q.d) ^ n
    rw [hc, map_mul, map_pow, map_mul, map_pow]
    exact mul_le_of_le_one_right' (hw c)
  have hu : (Spectrum.mk (ValuativeRel.ofValuation u)) ∈ Spa (⊤ : Subring R) := by
    refine ⟨continuous_truncate hi v hv δ hδ0 hδ hs, fun x _ ↦ ?_⟩
    change u x ≤ u 1
    rw [map_one]
    exact (cut_le _ _).trans (hv x)
  have hd : u Q.s = δ := ite_eq_left ⟨1, (pow_one _).le⟩
  have hQ : Q.domain (Spectrum.mk (ValuativeRel.ofValuation u)) := by
    change (¬ u Q.s ≤ u 0) ∧ ∀ t ∈ Q.T, u t ≤ u Q.s
    rw [map_zero, hd]
    refine ⟨hδ0.not_ge, fun t ht ↦ ?_⟩
    refine (cut_le δ (v t)).trans ?_
    change w (Q.coeff t) ≤ w (Q.coeff Q.s)
    rw [coeff, fraction_relation R I Q.T Q.s t ht, map_mul]
    exact mul_le_of_le_one_right' (hw _)
  obtain ⟨hne, ht⟩ := h _ hu hQ
  change ¬ u P.s ≤ u 0 at hne
  rw [map_zero] at hne
  have hn : cut δ (v P.s) ≠ 0 := (lt_of_not_ge hne).ne'
  exact ⟨((cut_pos hn).2 ▸ hn : v P.s ≠ 0), fun t h' ↦ cut_compare hn (ht t h')⟩

/-- Let $P,Q$ be annular charts over a commutative ring $R$ with the $I$-adic topology. If every
continuous valuation of $R$ bounded by one on $R$ in the rational domain of $Q$ also belongs to
the domain of $P$, there is a unique continuous ring homomorphism from the chart ring of $P$ to
that of $Q$ commuting with the coefficient maps from $R$. -/
public theorem lift_of_subset (P Q : AnnularChart R I) (hi : IsAdic I)
    (h : ∀ v ∈ Spa (⊤ : Subring R), Q.domain v → P.domain v) :
    ∃! f : P.L →+* Q.L, @Continuous _ _ P.topology Q.topology f ∧ f.comp P.coeff = Q.coeff := by
  have hd : IsUnit ((Q.inc.comp Q.φ) P.s) := unit_of_valuations Q.d Q.mem_jacobson
    (Q.coeff P.s) (fun w hw hδ ↦ (P.inequalities Q hi h w hw hδ).1)
  refine P.existsUnique_lift Q Q.φ Q.map_ideal.le hd ?_
  intro t ht
  let f : Localization.Away P.s →+* Q.L := IsLocalization.Away.lift P.s hd
  let x := f (fraction R P.s t)
  apply integral_of_valuations (A := Q.B) x
  intro Γ _ w hw
  rcases (hw Q.d).eq_or_lt with hδ | hδ
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj Q.d x
    have he := congrArg w ha
    rw [map_mul, map_pow, hδ, one_pow, mul_one] at he
    exact he.trans_le (hw a)
  obtain ⟨hne, hle⟩ := P.inequalities Q hi h w hw hδ
  have he : Q.coeff P.s * x = Q.coeff t := by
    have hf (r : R) : f (algebraMap R (Localization.Away P.s) r) = Q.coeff r :=
      IsLocalization.Away.lift_eq _ _ _
    dsimp only [x, fraction]
    rw [← hf, ← hf, ← map_mul, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]
  have he' := hle t ht
  rw [← he, map_mul] at he'
  exact (mul_le_mul_iff_right₀ (pos_iff_ne_zero.mpr hne)).mp (by rwa [mul_one])

section Basis

open ValuativeRel

omit [TopologicalSpace R] in
private theorem factors (v : Spectrum R) {a b : R} (h : ¬ v.relation.vle (a * b) 0) :
    (¬ v.relation.vle a 0) ∧ ¬ v.relation.vle b 0 := by
  constructor
  · intro ha
    exact h (by simpa only [zero_mul] using v.relation.mul_vle_mul_left ha b)
  · intro hb
    exact h (by simpa only [zero_mul, mul_comm b a] using v.relation.mul_vle_mul_left hb a)

omit [TopologicalSpace R] in
/-- A valuation in an annular chart is nonzero on every factor of the denominator. -/
public theorem factor_ne_zero (P : AnnularChart R I) {v : Spectrum R} (h : P.domain v)
    {a : R} (ha : a ∣ P.s) : ¬ v.relation.vle a 0 := by
  obtain ⟨b, hb⟩ := ha
  exact (factors v (a := a) (b := b) (hb ▸ h.1)).1

omit [TopologicalSpace R] in
private theorem comparisons {U : Set (Spectrum R)} (hU : IsOpen U) (v : Spectrum R) (hv : v ∈ U) :
    ∃ (s : R) (T : Finset R), (¬ v.relation.vle s 0) ∧ (∀ t ∈ T, v.relation.vle t s) ∧
      ∀ w : Spectrum R, (¬ w.relation.vle s 0) → (∀ t ∈ T, w.relation.vle t s) → w ∈ U := by
  classical
  let _ := v.relation
  change GenerateOpen {V | ∃ a b : R, V = basicOpen a b} U at hU
  induction hU with
  | basic U hU =>
    obtain ⟨a, b, rfl⟩ := hU
    exact ⟨b, {a}, hv.2, fun t ht ↦ (Finset.mem_singleton.mp ht).symm ▸ hv.1,
      fun w h hw ↦ ⟨hw a (Finset.mem_singleton_self _), h⟩⟩
  | univ => exact ⟨1, ∅, v.relation.not_vle_one_zero, by simp, fun _ _ _ ↦ trivial⟩
  | inter U V _ _ hU hV =>
    obtain ⟨a, T, ha, ht, hT⟩ := hU hv.1
    obtain ⟨b, S, hb, hs, hS⟩ := hV hv.2
    refine ⟨a * b, T.image (· * b) ∪ S.image (· * a), zero_vlt_mul ha hb, ?_, ?_⟩
    · intro t ht'
      rcases Finset.mem_union.mp ht' with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        exact v.relation.mul_vle_mul_left (ht x hx) b
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        rw [mul_comm a b]
        exact v.relation.mul_vle_mul_left (hs x hx) a
    · intro w hw he
      obtain ⟨ha', hb'⟩ := factors w hw
      refine ⟨hT w ha' (fun t ht' ↦ w.relation.vle_mul_cancel hb' ?_),
        hS w hb' (fun t ht' ↦ w.relation.vle_mul_cancel ha' ?_)⟩
      · exact he _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht'))
      · rw [mul_comm b a]
        exact he _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht'))
  | sUnion S _ ih =>
    obtain ⟨U, hU, hv⟩ := hv
    obtain ⟨a, T, ha, ht, hT⟩ := ih U hU hv
    exact ⟨a, T, ha, ht, fun w hw he ↦ Set.mem_sUnion.mpr ⟨U, hU, hT w hw he⟩⟩

omit [TopologicalSpace R] in
private theorem open_domain (P : AnnularChart R I) : IsOpen {v | P.domain v} := by
  have e : {v | P.domain v} = basicOpen P.s P.s ∩ ⋂ t ∈ P.T, basicOpen t P.s := by
    ext v
    let _ := v.relation
    simp only [Set.mem_ofPred_eq, domain, Set.mem_inter_iff, Set.mem_iInter, basicOpen]
    constructor
    · exact fun h ↦ ⟨⟨vle_rfl, h.1⟩, fun t ht ↦ ⟨h.2 t ht, h.1⟩⟩
    · exact fun h ↦ ⟨h.1.2, fun t ht ↦ (h.2 t ht).1⟩
  rw [e]
  have ho (x : R) : IsOpen (basicOpen x P.s) := isOpen_generateFrom_of_mem ⟨x, P.s, rfl⟩
  exact (ho _).inter (isOpen_biInter_finset fun t _ ↦ ho t)

/-- For a finitely generated ideal of definition `I`, every open neighbourhood in the valuation
spectrum of a continuous valuation nonzero on `e ∈ I` contains an open annular chart around it
whose denominator is divisible by `e`. -/
public theorem exists_domain (hi : IsAdic I) (hfg : I.FG) {e : R} (he : e ∈ I)
    {U : Set (Spectrum R)} (hU : IsOpen U) (v : Spectrum R) (hc : IsContinuous v)
    (hv : v ∈ U) (hne : ¬ v.relation.vle e 0) :
    ∃ P : AnnularChart R I, e ∣ P.s ∧ P.domain v ∧ IsOpen {w | P.domain w} ∧
      {w | P.domain w} ⊆ U := by
  classical
  let _ := v.relation
  obtain ⟨a, T, ha, ht, hT⟩ := comparisons hU v hv
  have hd : ¬ v.relation.vle (a * e) 0 := zero_vlt_mul ha hne
  obtain ⟨m, _, hm⟩ := hi.hasBasis_nhds_zero.mem_iff.mp ((hc (a * e)).mem_nhds hd)
  obtain ⟨S, hS⟩ := Ideal.FG.pow (n := m) hfg
  let P : AnnularChart R I :=
    { T := T.image (· * e) ∪ S
      s := a * e
      fg := hfg
      mem := Ideal.mul_mem_left _ _ he
      isOpen := ⟨m, by
        rw [← hS]
        exact Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_union_right))⟩ }
  refine ⟨P, dvd_mul_left _ _, ⟨hd, ?_⟩, P.open_domain, ?_⟩
  · intro t h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact v.relation.mul_vle_mul_left (ht x hx) e
    · have h' : t ∈ I ^ m := hS ▸ Ideal.subset_span (show t ∈ (S : Set R) from h)
      exact (show v.relation.vlt t (a * e) from hm h').vle
  · intro w hw
    obtain ⟨ha', he'⟩ := factors w (a := a) (b := e) hw.1
    exact hT w ha' (fun t h ↦ w.relation.vle_mul_cancel he'
      (hw.2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))))

end Basis

end MathlibExt.RingTheory.AdicRationalRingModels.AnnularChart

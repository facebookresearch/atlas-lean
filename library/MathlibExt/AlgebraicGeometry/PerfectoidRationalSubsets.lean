/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
import MathlibExt.AlgebraicGeometry.PerfectoidRationalLocalization
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact
import MathlibExt.AlgebraicGeometry.PerfectoidSpaFunctions
import MathlibExt.RingTheory.UniformTatePair

/-!
# Rational subsets of affine perfectoids

Nonempty intersections and inverse images of rational subsets are rational, and a rational subset of
a rational subset is rational in the original space.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidLocalModels

open CategoryTheory ValuativeRel AffinePerfectoidVSite
open MathlibExt.RingTheory.CompleteHuberPairModels
open scoped Pointwise Topology

variable {p : ℕ} [Fact p.Prime] {P Q : Affine p}

private lemma span_top (D : RationalModel p P) : Ideal.span (D.numerators : Set P.ring) = ⊤ :=
  P.eq_top_of_isOpen D.open_ideal

private lemma realize {s : P.ring} {U : Finset P.ring} (hu : Ideal.span (U : Set P.ring) = ⊤)
    {W : Set (Space p P)} (hw : W.Nonempty) (e : rationalSet p P U s = W) :
    ∃ D : RationalModel p P, Set.range D.map.spa = W := by
  obtain ⟨D, hd, hs⟩ := exists_rationalModel P U s (by simp [hu]) (e.symm ▸ hw)
  exact ⟨D, by rw [D.range, hd, hs, e]⟩

/-- A nonempty inverse image of a rational subset is rational. -/
public theorem RationalModel.preimage (D : RationalModel p P) (g : Q ⟶ P)
    (h : (spaceMap p g ⁻¹' Set.range D.map.spa).Nonempty) :
    ∃ E : RationalModel p Q, Set.range E.map.spa = spaceMap p g ⁻¹' Set.range D.map.spa := by
  classical
  refine realize (s := g.hom D.denominator) (U := D.numerators.image g.hom) ?_ h ?_
  · rw [Finset.coe_image, ← Ideal.map_span, span_top, Ideal.map_top]
  · rw [D.range]
    ext x
    change (¬ x.1.relation.vle (g.hom D.denominator) 0 ∧ _) ↔
      (¬ x.1.relation.vle (g.hom D.denominator) (g.hom 0) ∧
        ∀ t ∈ D.numerators, x.1.relation.vle (g.hom t) (g.hom D.denominator))
    rw [map_zero]
    exact and_congr_right' (by simp only [Finset.forall_mem_image])

/-- A nonempty intersection of two rational subsets is rational. -/
public theorem RationalModel.inter (D E : RationalModel p P)
    (h : (Set.range D.map.spa ∩ Set.range E.map.spa).Nonempty) :
    ∃ F : RationalModel p P, Set.range F.map.spa = Set.range D.map.spa ∩ Set.range E.map.spa := by
  classical
  let S := insert D.denominator D.numerators
  let T := insert E.denominator E.numerators
  refine realize (s := D.denominator * E.denominator) (U := S * T) ?_ h ?_
  · have hs : Ideal.span (S : Set P.ring) = ⊤ := top_unique
      ((span_top D).symm.le.trans
        (Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))))
    have ht : Ideal.span (T : Set P.ring) = ⊤ := top_unique
      ((span_top E).symm.le.trans
        (Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))))
    rw [Finset.coe_mul, ← Ideal.span_mul_span, hs, ht, Ideal.top_mul]
  · rw [D.range, E.range]
    ext x
    let _ := x.1.relation
    constructor
    · rintro ⟨h0, hv⟩
      have hd : 0 <ᵥ D.denominator := by
        intro he
        exact h0 (by simpa using mul_vle_mul_left he E.denominator)
      have he : 0 <ᵥ E.denominator := by
        intro he
        exact h0 (by simpa using mul_vle_mul_right he D.denominator)
      refine ⟨⟨hd, fun a ha ↦ (mul_vle_mul_iff_left he).mp ?_⟩,
        ⟨he, fun b hb ↦ (mul_vle_mul_iff_right hd).mp ?_⟩⟩
      · exact hv _ (Finset.mul_mem_mul (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _))
      · exact hv _ (Finset.mul_mem_mul (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hb))
    · rintro ⟨⟨hd, hD⟩, he, hE⟩
      refine ⟨zero_vlt_mul hd he, fun a ha ↦ ?_⟩
      obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_mul.mp ha
      apply mul_vle_mul
      · rcases Finset.mem_insert.mp hb with rfl | h'
        · exact vle_refl _
        · exact hD _ h'
      · rcases Finset.mem_insert.mp hc with rfl | h'
        · exact vle_refl _
        · exact hE _ h'

/-- Some unit of `P` has, at every point of `Q`, an image of value at most that of `b`. -/
public theorem exists_unit_hom_vle (g : Q ⟶ P) (b : Q.ringˣ) :
    ∃ t : P.ringˣ, ∀ v : Space p Q, v.1.relation.vle (g.hom t) b := by
  obtain ⟨n, h⟩ := (Q.eventually_pow_mul_mem (P.parameter_nilpotent.map g.continuous)
    (↑b⁻¹ : Q.ring)).exists
  refine ⟨P.parameter ^ n, fun v ↦ ?_⟩
  have he := v.1.relation.mul_vle_mul_left (v.2.2 _ h) (b : Q.ring)
  simpa only [Units.val_pow_eq_pow_val, map_pow, mul_assoc, Units.inv_mul, mul_one, one_mul]
    using he

private lemma small_difference (P : Affine p) (a : P.ringˣ) {x : P.ring}
    (h : (↑((a * P.parameter)⁻¹) : P.ring) * x ∈ P.plus) (v : Space p P) :
    v.1.relation.vlt x a := by
  let _ := v.1.relation
  have hv : (P.parameter : P.ring) <ᵥ 1 := P.toHuberPair.parameter_vlt_one v
  have ha : 0 <ᵥ (a : P.ring) := (P.toHuberPair.isUnit_iff _).mp a.isUnit v
  have he : x ≤ᵥ (↑(a * P.parameter) : P.ring) := by
    simpa only [Units.mul_inv_cancel_left, mul_one] using
      mul_vle_mul_right (v.2.2 _ h) (↑(a * P.parameter) : P.ring)
  exact he.trans_vlt (by simpa only [Units.val_mul, mul_one] using
    (mul_vlt_mul_iff_right ha).mpr hv)

private lemma perturb {R : Type} [CommRing R] [ValuativeRel R] {d d' t x x' : R}
    (hd : d - d' <ᵥ t) (hx : x' - x <ᵥ t)
    (ht : t ≤ᵥ d) (he : x ≤ᵥ d) : t ≤ᵥ d' ∧ x' ≤ᵥ d' := by
  have h : d ≤ᵥ d' := by
    rcases vle_add_cases (d - d') d' with h | h
    · rw [sub_add_cancel] at h
      exact (hd (ht.trans h)).elim
    · rwa [sub_add_cancel] at h
  have h' : x' ≤ᵥ d := by
    simpa only [sub_add_cancel] using vle_add (hx.vle.trans ht) he
  exact ⟨ht.trans h, h'.trans h⟩

private lemma small_iff {R : Type} [CommRing R] [ValuativeRel R] {ι : Type} {S : Finset ι}
    {d d' t : R} {x x' : ι → R} (hd : d - d' <ᵥ t)
    (hx : ∀ i ∈ S, x i - x' i <ᵥ t) :
    (t ≤ᵥ d ∧ ∀ i ∈ S, x i ≤ᵥ d) ↔ (t ≤ᵥ d' ∧ ∀ i ∈ S, x' i ≤ᵥ d') := by
  have swap {a b : R} (h : a - b <ᵥ t) : b - a <ᵥ t := by
    rw [(valuation R).vlt_iff_lt, (valuation R).map_sub_swap, ← (valuation R).vlt_iff_lt]
    exact h
  have hd' := swap hd
  have hx' i hi := swap (hx i hi)
  constructor
  · rintro ⟨ht, he⟩
    exact ⟨(perturb hd hd' ht (vle_refl d)).1,
      fun i hi ↦ (perturb hd (hx' i hi) ht (he i hi)).2⟩
  · rintro ⟨ht, he⟩
    exact ⟨(perturb hd' hd ht (vle_refl d')).1,
      fun i hi ↦ (perturb hd' (hx i hi) ht (he i hi)).2⟩

private lemma approximate (D : RationalModel p P) (S : Finset D.affine.ring)
    (t : D.affine.ringˣ) :
    ∃ (r : P.ring) (b : D.affine.ring → P.ring) (y : D.affine.ring → D.affine.ring),
      IsUnit (D.map.hom r) ∧ ∀ x ∈ S, D.map.hom (b x) = y x * D.map.hom r ∧
        ∀ v : Space p D.affine, v.1.relation.vlt (x - y x) t := by
  classical
  obtain ⟨u, hu, _⟩ := D.fractions
  let c : D.affine.ring := ↑((t * D.affine.parameter)⁻¹)
  have ha (x : D.affine.ring) : ∃ (a : P.ring) (n : ℕ),
      c * (x - D.map.hom a * (↑u⁻¹ : D.affine.ring) ^ n) ∈ D.affine.plus := by
    have ho : {w : D.affine.ring | c * (x - w) ∈ D.affine.plus} ∈ 𝓝 x :=
      (D.affine.plus_open.preimage
        (continuous_const.mul (continuous_const.sub continuous_id))).mem_nhds (by simp)
    obtain ⟨_, h, ⟨a, n⟩, rfl⟩ := mem_closure_iff_nhds.mp (D.denseRange_fraction u hu x) _ ho
    exact ⟨a, n, h⟩
  choose a n hn using ha
  let N := S.sup n
  let y := fun x ↦ D.map.hom (a x) * (↑u⁻¹ : D.affine.ring) ^ n x
  refine ⟨D.denominator ^ N, fun x ↦ a x * D.denominator ^ (N - n x), y,
    by rw [map_pow, ← hu]; exact u.isUnit.pow _, fun x hx ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · have hle : n x ≤ N := Finset.le_sup hx
    simp only [y, map_mul, map_pow, ← hu, mul_assoc]
    conv_rhs => rw [← Nat.add_sub_of_le hle, pow_add]
    rw [← mul_assoc ((↑u⁻¹ : D.affine.ring) ^ n x), ← mul_pow, Units.inv_mul, one_pow, one_mul]
  · exact small_difference _ t (hn x) v

private lemma on_base (D : RationalModel p P) (E : RationalModel p D.affine) :
    ∃ (S : Finset P.ring) (d : P.ring), Ideal.span (S : Set P.ring) = ⊤ ∧
      ∀ v : Space p D.affine, v ∈ Set.range E.map.spa ↔ D.map.spa v ∈ rationalSet p P S d := by
  classical
  obtain ⟨e, he, _⟩ := E.fractions
  obtain ⟨t, ht⟩ := exists_unit_hom_vle (show E.affine ⟶ P from
    (E.map : E.affine ⟶ D.affine) ≫ D.map) e
  let a := Units.map D.map.hom.toMonoidHom t
  obtain ⟨r, b, y, hr, hb⟩ := approximate D (insert E.denominator E.numerators) a
  obtain ⟨z, hz⟩ := hr
  obtain ⟨w, hw⟩ := exists_unit_hom_vle (show D.affine ⟶ P from D.map) (a * z)
  refine ⟨insert (w : P.ring) (insert ((t : P.ring) * r) (E.numerators.image b)),
    b E.denominator, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span
      (Finset.mem_insert_self _ _)) w.isUnit, fun v ↦ ?_⟩
  let _ := v.1.relation
  have h₀ : 0 <ᵥ (a : D.affine.ring) :=
    (D.affine.toHuberPair.isUnit_iff _).mp a.isUnit v
  have h₁ : 0 <ᵥ D.map.hom r := (D.affine.toHuberPair.isUnit_iff _).mp ⟨z, hz⟩ v
  have h₂ : D.map.hom w ≤ᵥ (a : D.affine.ring) * D.map.hom r := by
    rw [← hz]; exact hw v
  have hE : v ∈ Set.range E.map.spa ↔
      (a : D.affine.ring) ≤ᵥ E.denominator ∧ ∀ x ∈ E.numerators, x ≤ᵥ E.denominator := by
    constructor
    · intro hv
      refine ⟨?_, (show v ∈ rationalSet p D.affine E.numerators E.denominator by
        rwa [← E.range]).2⟩
      obtain ⟨v', rfl⟩ := hv
      have hv' := ht v'
      rw [he] at hv'
      exact hv'
    · rintro ⟨h, hx⟩
      rw [E.range]
      exact ⟨h₀.trans_vle h, hx⟩
  have hd := hb _ (Finset.mem_insert_self _ _)
  have hn (x) (hx : x ∈ E.numerators) := hb x (Finset.mem_insert_of_mem hx)
  refine hE.trans ((small_iff (x := fun x ↦ x) (x' := y) (S := E.numerators)
    (hd.2 v) (fun x hx ↦ (hn x hx).2 v)).trans ?_)
  change _ ↔ (¬ D.map.hom (b E.denominator) ≤ᵥ D.map.hom 0 ∧ ∀ x ∈
    insert (w : P.ring) (insert ((t : P.ring) * r) (E.numerators.image b)),
      D.map.hom x ≤ᵥ D.map.hom (b E.denominator))
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image, map_zero, map_mul, hd.1]
  constructor
  · rintro ⟨ha, hx⟩
    have ha' := mul_vle_mul_left ha (D.map.hom r)
    refine ⟨(zero_vlt_mul h₀ h₁).trans_vle ha', h₂.trans ha', ha', fun x h ↦ ?_⟩
    rw [(hn x h).1]
    exact mul_vle_mul_left (hx x h) _
  · rintro ⟨_, _, ha, hx⟩
    refine ⟨(mul_vle_mul_iff_left h₁).mp ha, fun x h ↦ (mul_vle_mul_iff_left h₁).mp ?_⟩
    rw [← (hn x h).1]
    exact hx h

/-- A rational subset of a rational subset is rational in the original space. -/
public theorem RationalModel.trans (D : RationalModel p P) (E : RationalModel p D.affine) :
    ∃ F : RationalModel p P, Set.range F.map.spa = D.map.spa '' Set.range E.map.spa := by
  obtain ⟨S, d, hs, h⟩ := on_base D E
  obtain ⟨v⟩ := nonempty_space E.affine
  have he : Set.range D.map.spa ∩ rationalSet p P S d = D.map.spa '' Set.range E.map.spa := by
    ext x
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, (h y).mpr hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, (h y).mp hy⟩
  have hv := (h _).mp (Set.mem_range_self (f := E.map.spa) v)
  obtain ⟨G, hG⟩ := realize hs ⟨_, hv⟩ rfl
  obtain ⟨F, hF⟩ := D.inter G (by rw [hG, he]; exact ⟨_, _, ⟨v, rfl⟩, rfl⟩)
  exact ⟨F, by rw [hF, hG, he]⟩

end MathlibExt.AlgebraicGeometry.PerfectoidLocalModels

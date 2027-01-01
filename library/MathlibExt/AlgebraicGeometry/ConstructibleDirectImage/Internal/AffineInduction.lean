/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.AlgebraPoints
public import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.SoftComplex
import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.Projection
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Generic constructibility on the complex points of an algebra

A soft complex on the complex points of an algebra `R` is *generically constructible*
(`GenConst`) if, for each prime `𝔮` of `R`, its stalk cohomology is locally constant along a cell
of `𝔮`, and if it vanishes in large degrees. This property passes to the direct image with proper
supports along the map of complex points induced by a finitely generated algebra over a Noetherian
base algebra (`GenConst.map_of_generators`).
-/

noncomputable section

open Filter hiding comap
open Topology Set Polynomial

namespace MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal

namespace ComplexPts

variable {R : Type} [CommRing R] [Algebra ℂ R]

section Polynomial

/- Evaluation of a polynomial over `R` at a complex point of `R` and a complex number. -/
private def evalAt (x : ComplexPts R) (z : ℂ) (F : R[X]) : ℂ := (F.map (x.ev : R →+* ℂ)).eval z

@[simp] private theorem evalAt_add (x : ComplexPts R) (z : ℂ) (F G : R[X]) :
    evalAt x z (F + G) = evalAt x z F + evalAt x z G := by simp [evalAt]

@[simp] private theorem evalAt_mul (x : ComplexPts R) (z : ℂ) (F G : R[X]) :
    evalAt x z (F * G) = evalAt x z F * evalAt x z G := by simp [evalAt]

@[simp] private theorem evalAt_sub (x : ComplexPts R) (z : ℂ) (F G : R[X]) :
    evalAt x z (F - G) = evalAt x z F - evalAt x z G := by simp [evalAt]

@[simp] private theorem evalAt_pow (x : ComplexPts R) (z : ℂ) (F : R[X]) (n : ℕ) :
    evalAt x z (F ^ n) = evalAt x z F ^ n := by simp [evalAt]

@[simp] private theorem evalAt_C (x : ComplexPts R) (z : ℂ) (r : R) :
    evalAt x z (C r) = x.ev r := by
  simp [evalAt]

private theorem evalAt_prod {ι : Type*} (s : Finset ι) (F : ι → R[X]) (x : ComplexPts R) (z : ℂ) :
    evalAt x z (∏ i ∈ s, F i) = ∏ i ∈ s, evalAt x z (F i) := by
  simp [evalAt, Polynomial.map_prod, Polynomial.eval_prod]

/- The complex points of a polynomial ring in one variable. -/
private def polyEquiv : ComplexPts R[X] ≃ₜ ComplexPts R × ℂ where
  toFun x := (comap (Algebra.algHom ℂ R R[X]) x, x.ev X)
  invFun p := ⟨{ (evalRingHom p.2).comp (mapRingHom (p.1.ev : R →+* ℂ)) with
    commutes' := fun c ↦ by
      change eval p.2 (map (p.1.ev : R →+* ℂ) (algebraMap ℂ R[X] c)) = c
      rw [IsScalarTower.algebraMap_apply ℂ R R[X], Polynomial.algebraMap_apply,
        Algebra.algebraMap_self_apply, map_C, eval_C]
      exact p.1.ev.commutes c }⟩
  left_inv x := by
    refine ext' fun F ↦ ?_
    change eval (x.ev X) (map _ F) = x.ev F
    induction F using Polynomial.induction_on' with
    | add F G hF hG => simp only [Polynomial.map_add, eval_add, hF, hG, map_add]
    | monomial n a =>
      rw [map_monomial, eval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rfl
  right_inv p := by
    refine Prod.ext (ext' fun r ↦ ?_) ?_
    · change eval p.2 (map _ (C r)) = p.1.ev r
      simp
    · change eval p.2 (map _ X) = p.2
      simp
  continuous_toFun := (continuous_comap _).prodMk (continuous_ev X)
  continuous_invFun := continuous_iff.mpr fun F ↦ by
    change Continuous fun p : ComplexPts R × ℂ ↦ eval p.2 (map _ F)
    induction F using Polynomial.induction_on' with
    | add F G hF hG =>
      simp only [Polynomial.map_add, eval_add]
      exact hF.add hG
    | monomial n a =>
      simp only [map_monomial, eval_monomial]
      exact ((continuous_ev a).comp continuous_fst).mul (continuous_snd.pow n)

private theorem continuous_evalAt (F : R[X]) :
    Continuous fun p : ComplexPts R × ℂ ↦ evalAt p.1 p.2 F :=
  (continuous_ev F).comp polyEquiv.symm.continuous

section SpreadingOut

variable (𝔭 : Ideal R) [𝔭.IsPrime]

/- The residue field of a prime, as a fraction field. -/
private abbrev ResidueField : Type := FractionRing (R ⧸ 𝔭)

/- The map from the ring to the residue field of a prime. -/
private abbrev toResidue : R →+* ResidueField 𝔭 :=
  (algebraMap (R ⧸ 𝔭) (ResidueField 𝔭)).comp (Ideal.Quotient.mk 𝔭)

omit [Algebra ℂ R] [𝔭.IsPrime] in
private theorem toResidue_eq_zero_iff {r : R} : toResidue 𝔭 r = 0 ↔ r ∈ 𝔭 := by
  rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ 𝔭) (ResidueField 𝔭)),
    Ideal.Quotient.eq_zero_iff_mem]

/- The reduction of polynomials to the residue field of a prime. -/
private abbrev red : R[X] →+* (ResidueField 𝔭)[X] := mapRingHom (toResidue 𝔭)

variable {𝔭}

private theorem evalAt_eq_zero_of_red_eq_zero {F : R[X]} (hF : red 𝔭 F = 0) {x : ComplexPts R}
    (hx : ∀ f ∈ 𝔭, x.ev f = 0) (z : ℂ) : evalAt x z F = 0 := by
  have : F.map (x.ev : R →+* ℂ) = 0 := by
    ext n
    rw [coeff_map, coeff_zero]
    refine hx _ ((toResidue_eq_zero_iff 𝔭).mp ?_)
    have := congrArg (fun G ↦ G.coeff n) hF
    simpa using this
  rw [evalAt, this, eval_zero]

variable (𝔭) in
omit [Algebra ℂ R] in
/- Polynomials over the residue field have lifts after multiplication by an element outside the
prime. -/
private theorem exists_lift (Q : (ResidueField 𝔭)[X]) :
    ∃ s ∉ 𝔭, ∃ F : R[X], red 𝔭 F = C (toResidue 𝔭 s) * Q := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (R ⧸ 𝔭)) Q
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨F, hF⟩ := Polynomial.map_surjective (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective
    (IsLocalization.integerNormalization (nonZeroDivisors (R ⧸ 𝔭)) Q)
  refine ⟨s, fun hs ↦ nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.mpr hs), F, ?_⟩
  change F.map _ = _
  rw [← Polynomial.map_map, hF, h]
  ext n
  simp [Algebra.smul_def]

variable (𝔭) in
/- The filter of generic points of the closed set defined by a prime. -/
private def generic : Filter (ComplexPts R) where
  sets := {A | ∃ s ∉ 𝔭, cell 𝔭 s ⊆ A}
  univ_sets := ⟨1, (Ideal.ne_top_iff_one 𝔭).mp (Ideal.IsPrime.ne_top ‹_›), subset_univ _⟩
  sets_of_superset := fun ⟨s, hs, h⟩ hAB ↦ ⟨s, hs, h.trans hAB⟩
  inter_sets := fun ⟨s, hs, h⟩ ⟨t, ht, h'⟩ ↦ ⟨s * t,
    fun hst ↦ ((‹𝔭.IsPrime›).mem_or_mem hst).elim hs ht,
    subset_inter ((cell_mul_subset_left 𝔭 s t).trans h) ((cell_mul_subset_right 𝔭 s t).trans h')⟩

private theorem eventually_generic {Q : ComplexPts R → Prop} :
    (∀ᶠ x in generic 𝔭, Q x) ↔ ∃ s ∉ 𝔭, ∀ x ∈ cell 𝔭 s, Q x := Iff.rfl

private theorem eventually_generic_vanish : ∀ᶠ x in generic 𝔭, ∀ f ∈ 𝔭, x.ev f = 0 :=
  ⟨1, (Ideal.ne_top_iff_one 𝔭).mp (Ideal.IsPrime.ne_top ‹_›), fun _ hx ↦ hx.1⟩

private theorem eventually_generic_ne_zero {s : R} (hs : s ∉ 𝔭) : ∀ᶠ x in generic 𝔭, x.ev s ≠ 0 :=
  ⟨s, hs, fun _ hx ↦ hx.2⟩

/- Divisibility over the residue field specializes to an implication between zeros. -/
private theorem eventually_evalAt_eq_zero {F G : R[X]} (h : red 𝔭 F ∣ red 𝔭 G) :
    ∀ᶠ x in generic 𝔭, ∀ z, evalAt x z F = 0 → evalAt x z G = 0 := by
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨s, hs, H, hH⟩ := exists_lift 𝔭 Q
  filter_upwards [eventually_generic_vanish, eventually_generic_ne_zero hs] with x hx hxs z hz
  have h0 : red 𝔭 (C s * G - F * H) = 0 := by
    rw [map_sub, map_mul, map_mul, hQ, hH]
    simp
    ring
  have := evalAt_eq_zero_of_red_eq_zero h0 hx z
  rw [evalAt_sub, evalAt_mul, evalAt_mul, evalAt_C, hz, zero_mul, sub_zero] at this
  exact (mul_eq_zero.mp this).resolve_left hxs

/- Coprimality over the residue field specializes to the absence of common zeros. -/
private theorem eventually_evalAt_ne_zero {F G : R[X]} (h : IsCoprime (red 𝔭 F) (red 𝔭 G)) :
    ∀ᶠ x in generic 𝔭, ∀ z, evalAt x z F = 0 → evalAt x z G ≠ 0 := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨s, hs, A, hA⟩ := exists_lift 𝔭 a
  obtain ⟨t, ht, B, hB⟩ := exists_lift 𝔭 b
  filter_upwards [eventually_generic_vanish, eventually_generic_ne_zero hs,
    eventually_generic_ne_zero ht] with x hx hxs hxt z hz hz'
  have h0 : red 𝔭 (C t * A * F + C s * B * G - C (s * t)) = 0 := by
    have hC (r : R) : red 𝔭 (C r) = C (toResidue 𝔭 r) := map_C _
    rw [map_sub, map_add, map_mul, map_mul, map_mul, map_mul, hA, hB, hC, hC, hC, map_mul, map_mul]
    linear_combination (C (toResidue 𝔭 s) * C (toResidue 𝔭 t)) * hab
  have := evalAt_eq_zero_of_red_eq_zero h0 hx z
  rw [evalAt_sub, evalAt_add, evalAt_mul, evalAt_mul _ _ _ G, hz, hz', evalAt_C, map_mul] at this
  simp only [mul_zero, add_zero, zero_sub, neg_eq_zero, mul_eq_zero] at this
  exact this.elim hxs hxt

/- The generic structure of the zeros of a polynomial `G₀` over a prime `𝔭`: they are zeros of a
polynomial `D` with simple zeros and constant degree, and each zero of `D` lies in the cell of one
of finitely many primes of `R[X]`, separated from each other by polynomials `P i`. -/
private theorem exists_generic_structure [IsNoetherianRing R] (𝔭 : Ideal R) [𝔭.IsPrime] (G₀ : R[X])
    (hG₀ : red 𝔭 G₀ ≠ 0) (G : Ideal R[X] → R[X]) (hG : ∀ 𝔮 : Ideal R[X], 𝔮.IsPrime → G 𝔮 ∉ 𝔮) :
    ∃ (ι : Type) (_ : Finite ι) (𝔮 : ι → Ideal R[X]) (P : ι → R[X]) (D : R[X]) (d : ℕ),
      (∀ i, (𝔮 i).IsPrime) ∧ ∀ᶠ x in generic 𝔭,
        ((D.map (x.ev : R →+* ℂ)).natDegree = d ∧ x.ev (D.coeff d) ≠ 0) ∧
        (∀ z, evalAt x z D = 0 → evalAt x z (derivative D) ≠ 0) ∧
        (∀ z, evalAt x z G₀ = 0 → evalAt x z D = 0) ∧
        (∀ z, evalAt x z D = 0 → ∃ i, evalAt x z (P i) = 0) ∧
        (∀ i j, i ≠ j → ∀ z, evalAt x z (P i) = 0 → evalAt x z (P j) ≠ 0) ∧
        ∀ i z, evalAt x z (P i) = 0 → polyEquiv.symm (x, z) ∈ cell (𝔮 i) (G (𝔮 i)) := by
  classical
  have : CharZero (ResidueField 𝔭) :=
    (((toResidue 𝔭).comp (algebraMap ℂ R)).charZero_iff (RingHom.injective _)).mp inferInstance
  let ι := {Q // Q ∈ (UniqueFactorizationMonoid.normalizedFactors (red 𝔭 G₀)).toFinset}
  have hi (i : ι) : i.1 ∈ UniqueFactorizationMonoid.normalizedFactors (red 𝔭 G₀) :=
    Multiset.mem_toFinset.mp i.2
  have hirr (i : ι) : Irreducible i.1 :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor _ (hi i)
  choose s hs P hP using fun i : ι ↦ exists_lift 𝔭 i.1
  have hu (i : ι) : IsUnit (C (toResidue 𝔭 (s i))) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h ↦ hs i ((toResidue_eq_zero_iff 𝔭).mp h))
  have hass (i : ι) : Associated i.1 (red 𝔭 (P i)) := by
    rw [hP]
    exact associated_unit_mul_right _ _ (hu i)
  have hirr' (i : ι) : Irreducible (red 𝔭 (P i)) := (hass i).irreducible (hirr i)
  have hcop {i j : ι} (hij : i ≠ j) : IsCoprime (red 𝔭 (P i)) (red 𝔭 (P j)) := by
    refine (hirr' i).coprime_iff_not_dvd.mpr fun h ↦ hij (Subtype.ext ?_)
    have h1 : i.1 ∣ j.1 := ((hass i).dvd.trans h).trans (hass j).symm.dvd
    exact ((hirr i).associated_of_dvd (hirr j) h1).eq_of_normalized
      (UniqueFactorizationMonoid.normalize_normalized_factor _ (hi i))
      (UniqueFactorizationMonoid.normalize_normalized_factor _ (hi j))
  let D : R[X] := ∏ i, P i
  have hD : red 𝔭 D = ∏ i, red 𝔭 (P i) := map_prod _ _ _
  have hsep : (red 𝔭 D).Separable := by
    rw [hD]
    exact separable_prod (fun i j hij ↦ hcop hij) fun i ↦ (hirr' i).separable
  let d := (red 𝔭 D).natDegree
  let 𝔮 (i : ι) : Ideal R[X] := Ideal.comap (red 𝔭) (Ideal.span {i.1})
  have h𝔮 (i : ι) : (𝔮 i).IsPrime := by
    have : (Ideal.span {i.1}).IsPrime :=
      (Ideal.span_singleton_prime (hirr i).ne_zero).mpr (hirr i).prime
    exact Ideal.IsPrime.comap _
  have hmem𝔮 (i : ι) (H : R[X]) : H ∈ 𝔮 i ↔ red 𝔭 (P i) ∣ red 𝔭 H := by
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    exact (hass i).dvd_iff_dvd_left
  refine ⟨ι, inferInstance, 𝔮, P, D, d, h𝔮, ?_⟩
  -- the degree of the specializations
  have h1 : ∀ᶠ x in generic 𝔭,
      (D.map (x.ev : R →+* ℂ)).natDegree = d ∧ x.ev (D.coeff d) ≠ 0 := by
    have hd : D.coeff d ∉ 𝔭 := by
      rw [← toResidue_eq_zero_iff, ← coeff_map]
      exact leadingCoeff_ne_zero.mpr hsep.ne_zero
    filter_upwards [eventually_generic_vanish, eventually_generic_ne_zero hd] with x hx hxd
    refine ⟨natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_) (by rwa [coeff_map]), hxd⟩
    rw [coeff_map]
    refine hx _ ((toResidue_eq_zero_iff 𝔭).mp ?_)
    rw [← coeff_map]
    exact coeff_eq_zero_of_natDegree_lt hN
  -- simple zeros
  have h2 : ∀ᶠ x in generic 𝔭, ∀ z, evalAt x z D = 0 → evalAt x z (derivative D) ≠ 0 := by
    refine eventually_evalAt_ne_zero ?_
    have : red 𝔭 (derivative D) = derivative (red 𝔭 D) := (derivative_map D _).symm
    rw [this]
    exact hsep
  -- the zeros of `G₀`
  have h3 : ∀ᶠ x in generic 𝔭, ∀ z, evalAt x z G₀ = 0 → evalAt x z D = 0 := by
    have key (m : Multiset (ResidueField 𝔭)[X]) (hm : ∀ Q ∈ m, Q ∣ red 𝔭 D) :
        m.prod ∣ red 𝔭 D ^ Multiset.card m := by
      induction m using Multiset.induction with
      | empty => simp
      | cons Q m ih =>
        rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact mul_dvd_mul (hm Q (Multiset.mem_cons_self Q m))
          (ih fun Q' hQ' ↦ hm Q' (Multiset.mem_cons_of_mem hQ'))
    have h := key (UniqueFactorizationMonoid.normalizedFactors (red 𝔭 G₀)) fun Q hQ ↦ by
      rw [hD]
      exact (hass ⟨Q, Multiset.mem_toFinset.mpr hQ⟩).dvd.trans
        (Finset.dvd_prod_of_mem (fun i ↦ red 𝔭 (P i)) (Finset.mem_univ _))
    have h' := (UniqueFactorizationMonoid.prod_normalizedFactors hG₀).symm.dvd.trans h
    rw [← map_pow] at h'
    filter_upwards [eventually_evalAt_eq_zero h'] with x hx z hz
    have := hx z hz
    rw [evalAt_pow] at this
    exact eq_zero_of_pow_eq_zero this
  have h4 : ∀ x : ComplexPts R, ∀ z, evalAt x z D = 0 → ∃ i, evalAt x z (P i) = 0 := by
    intro x z hz
    rw [evalAt_prod] at hz
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hz
    exact ⟨i, hi⟩
  have h5 : ∀ᶠ x in generic 𝔭, ∀ i j, i ≠ j → ∀ z, evalAt x z (P i) = 0 → evalAt x z (P j) ≠ 0 := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun x h ↦ absurd hij h
    · exact (eventually_evalAt_ne_zero (hcop hij)).mono fun x hx _ ↦ hx
  have h6 : ∀ᶠ x in generic 𝔭, ∀ i, ∀ z, evalAt x z (P i) = 0 →
      polyEquiv.symm (x, z) ∈ cell (𝔮 i) (G (𝔮 i)) := by
    refine eventually_all.mpr fun i ↦ ?_
    obtain ⟨T, hT⟩ := IsNoetherian.noetherian (𝔮 i)
    have hT1 : ∀ᶠ x in generic 𝔭, ∀ H ∈ T, ∀ z, evalAt x z (P i) = 0 → evalAt x z H = 0 := by
      refine (eventually_all_finset T).mpr fun H hH ↦ eventually_evalAt_eq_zero ?_
      exact (hmem𝔮 i H).mp (hT ▸ Submodule.subset_span hH)
    have hT2 : IsCoprime (red 𝔭 (P i)) (red 𝔭 (G (𝔮 i))) :=
      (hirr' i).coprime_iff_not_dvd.mpr fun h ↦ hG _ (h𝔮 i) ((hmem𝔮 i _).mpr h)
    filter_upwards [hT1, eventually_evalAt_ne_zero hT2] with x hx1 hx2 z hz
    refine ⟨fun H hH ↦ ?_, hx2 z hz⟩
    have : 𝔮 i ≤ RingHom.ker (polyEquiv.symm (x, z)).ev := by
      rw [← hT]
      exact Ideal.span_le.mpr fun H hH ↦ hx1 H hH z hz
    exact this hH
  filter_upwards [h1, h2, h3, h5, h6] with x h1 h2 h3 h5 h6
  exact ⟨h1, h2, h3, h4 x, h5, h6⟩

end SpreadingOut

end Polynomial

end ComplexPts

/- A complex polynomial of positive degree has a zero whose distance to a given number is
controlled by the value there. -/
private theorem exists_root_pow_le {p : ℂ[X]} {d : ℕ} (hd : p.natDegree = d) (hd0 : d ≠ 0) (w : ℂ) :
    ∃ z, p.eval z = 0 ∧ ‖p.coeff d‖ * ‖w - z‖ ^ d ≤ ‖p.eval w‖ := by
  classical
  have hp : p ≠ 0 := by rintro rfl; exact hd0 (by simpa using hd.symm)
  have hs := IsAlgClosed.splits p
  have hcard : Multiset.card p.roots = d := (IsAlgClosed.card_roots_eq_natDegree (p := p)).trans hd
  have hne : p.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    rintro h
    rw [h] at hcard
    exact hd0 (by simpa using hcard.symm)
  obtain ⟨z, hz, hmin⟩ := p.roots.toFinset.exists_min_image (fun z ↦ ‖w - z‖) hne
  refine ⟨z, (mem_roots hp).mp (Multiset.mem_toFinset.mp hz), ?_⟩
  have h1 : ‖p.eval w‖ = ‖p.coeff d‖ * (p.roots.map fun a ↦ ‖w - a‖).prod := by
    rw [hs.eval_eq_prod_roots, norm_mul, ← hd]
    congr 1
    exact p.roots.norm_prod_map fun a ↦ w - a
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h2 := Multiset.prod_map_le_prod_map₀ (s := p.roots) (fun _ ↦ ‖w - z‖) (fun a ↦ ‖w - a‖)
    (fun _ _ ↦ norm_nonneg _) (fun a ha ↦ hmin a (Multiset.mem_toFinset.mpr ha))
  simpa [hcard] using h2

/- Let `p b` be polynomials of constant degree for `b` in `S`, depending continuously on `b` at a
point `b₀` of `S`, with simple zeros at `b₀`. For `b` in `S` near `b₀`, the zeros of `p b` are the
values at `b` of finitely many functions on `S`, continuous at `b₀` and with distinct values there.
These functions depend on `b₀`. -/
private theorem exists_continuous_roots {B : Type*} [TopologicalSpace B] {S : Set B} {b₀ : B}
    (hb₀ : b₀ ∈ S) (p : B → ℂ[X]) (d : ℕ) (hd : ∀ b ∈ S, (p b).natDegree = d)
    (hc : ContinuousWithinAt (fun b ↦ (p b).coeff d) S b₀) (hc₀ : (p b₀).coeff d ≠ 0)
    (hp : ∀ w, ContinuousWithinAt (fun b ↦ (p b).eval w) S b₀)
    (hs : ∀ z, (p b₀).eval z = 0 → (derivative (p b₀)).eval z ≠ 0) :
    ∃ r : Fin d → B → ℂ, (∀ i, ContinuousWithinAt (r i) S b₀) ∧
      (Function.Injective fun i ↦ r i b₀) ∧
      ∀ᶠ b in 𝓝[S] b₀, ∀ z, (p b).eval z = 0 ↔ ∃ i, z = r i b := by
  classical
  have hc' : ∀ᶠ b in 𝓝[S] b₀, (p b).coeff d ≠ 0 := hc.tendsto.eventually_ne hc₀
  rcases eq_or_ne d 0 with rfl | hd0
  · refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    filter_upwards [hc', eventually_mem_nhdsWithin] with b hb hbS z
    refine ⟨fun h ↦ absurd ?_ hb, fun ⟨i, _⟩ ↦ i.elim0⟩
    rw [eq_C_of_natDegree_eq_zero (hd b hbS), eval_C] at h
    exact h
  have hp₀ : p b₀ ≠ 0 := fun h ↦ hc₀ (by rw [h, coeff_zero])
  have hnodup : (p b₀).roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.mpr fun z ↦ ?_
    rw [count_roots]
    by_contra h
    obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hp₀).mp (not_le.mp h)
    exact hs z h1 h2
  have hcard : (p b₀).roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree, hd b₀ hb₀]
  let e := (p b₀).roots.toFinset.equivFinOfCardEq hcard
  let ρ (i : Fin d) : ℂ := (e.symm i).1
  have hρ : Function.Injective ρ := Subtype.val_injective.comp e.symm.injective
  have hρ0 (i : Fin d) : (p b₀).eval (ρ i) = 0 :=
    (mem_roots hp₀).mp (Multiset.mem_toFinset.mp (e.symm i).2)
  have hex (i : Fin d) (b : B) : ∃ z, b ∈ S →
      (p b).eval z = 0 ∧ ‖(p b).coeff d‖ * ‖ρ i - z‖ ^ d ≤ ‖(p b).eval (ρ i)‖ := by
    by_cases hb : b ∈ S
    · obtain ⟨z, hz⟩ := exists_root_pow_le (hd b hb) hd0 (ρ i)
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun h ↦ absurd h hb⟩
  choose r hr using hex
  have hr₀ (i : Fin d) : r i b₀ = ρ i := by
    have h := (hr i b₀ hb₀).2
    rw [hρ0 i, norm_zero] at h
    have h1 : ‖ρ i - r i b₀‖ ^ d ≤ 0 :=
      nonpos_of_mul_nonpos_right h (norm_pos_iff.mpr hc₀)
    have h2 : ‖ρ i - r i b₀‖ = 0 :=
      eq_zero_of_pow_eq_zero (le_antisymm h1 (pow_nonneg (norm_nonneg _) _))
    exact (sub_eq_zero.mp (norm_eq_zero.mp h2)).symm
  have hcont (i : Fin d) : ContinuousWithinAt (r i) S b₀ := by
    change Tendsto (r i) (𝓝[S] b₀) (𝓝 (r i b₀))
    rw [hr₀, Metric.tendsto_nhds]
    intro ε hε
    have h1 : Tendsto (fun b ↦ ‖(p b).eval (ρ i)‖ / ‖(p b).coeff d‖) (𝓝[S] b₀) (𝓝 0) := by
      have := (hp (ρ i)).norm.div hc.norm (norm_ne_zero_iff.mpr hc₀)
      change Tendsto _ _ (𝓝 _) at this
      rwa [Pi.div_apply, hρ0 i, norm_zero, zero_div] at this
    filter_upwards [h1.eventually (gt_mem_nhds (pow_pos hε d)), hc', eventually_mem_nhdsWithin]
      with b hb hbc hbS
    rw [dist_comm, dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ d hε.le (lt_of_le_of_lt ?_ hb)
    rw [le_div_iff₀ (norm_pos_iff.mpr hbc), mul_comm]
    exact (hr i b hbS).2
  refine ⟨r, hcont, by simpa only [hr₀] using hρ, ?_⟩
  have hinj : ∀ᶠ b in 𝓝[S] b₀, ∀ i j, i ≠ j → r i b ≠ r j b := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun b h ↦ absurd hij h
    · have h : r i b₀ - r j b₀ ≠ 0 := by
        rw [hr₀, hr₀]
        exact sub_ne_zero.mpr fun h ↦ hij (hρ h)
      exact (((hcont i).sub (hcont j)).tendsto.eventually_ne h).mono
        fun b h _ ↦ sub_ne_zero.mp h
  filter_upwards [hinj, hc', eventually_mem_nhdsWithin] with b hinj hbc hbS z
  have hpb : p b ≠ 0 := fun h ↦ hbc (by rw [h, coeff_zero])
  refine ⟨fun hz ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ (hr i b hbS).1⟩
  have hsub : Finset.univ.image (fun i ↦ r i b) ⊆ (p b).roots.toFinset := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    exact Multiset.mem_toFinset.mpr ((mem_roots hpb).mpr (hr i b hbS).1)
  have hcard' : (Finset.univ.image fun i ↦ r i b).card = d := by
    rw [Finset.card_image_of_injective _ fun i j h ↦ by_contra fun hij ↦ hinj i j hij h]
    simp
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [hcard']
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hd b hbS).le))
  have hz' : z ∈ (p b).roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hpb).mpr hz)
  rw [← heq] at hz'
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hz'
  exact ⟨i, hi.symm⟩

open ComplexPts SoftComplex

variable {k : Type} [Field k] {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- A soft complex on the complex points of an algebra is generically constructible, with
cohomology in degrees at most `c`, if for each prime `𝔮` its stalk cohomology is locally constant
along a cell of `𝔮`, and if it vanishes in degrees greater than `c`. -/
public structure GenConst (Γ : SoftComplex k (ComplexPts R)) (c : ℤ) : Prop where
  /-- The stalk cohomology vanishes in degrees greater than `c`. -/
  vanishAt : ∀ x, Γ.stalks.VanishAt c x
  /-- The stalk cohomology is locally constant along a cell of each prime. -/
  locConst : ∀ 𝔮 : Ideal R, 𝔮.IsPrime → ∃ g ∉ 𝔮, ∀ x ∈ cell 𝔮 g, Γ.LocConst (cell 𝔮 g) x

/- The direct image along `R → R[X]` has locally constant stalk cohomology along a cell of `𝔭`. Near
each point of the cell, the zeros of a polynomial with simple zeros are distinct and are followed
continuously; no choice of them over the whole cell is made. -/
private theorem GenConst.exists_map_poly [IsNoetherianRing R] {Γ : SoftComplex k (ComplexPts R[X])}
    {c : ℤ} (h : GenConst Γ c) (𝔭 : Ideal R) [𝔭.IsPrime] : ∃ g ∉ 𝔭, ∀ x ∈ cell 𝔭 g,
      (Γ.map (comap (Algebra.algHom ℂ R R[X])) (continuous_comap _)).LocConst (cell 𝔭 g) x ∧
      (Γ.map (comap (Algebra.algHom ℂ R R[X])) (continuous_comap _)).stalks.VanishAt (c + 2) x := by
  have h₀ := h.locConst
  choose! G hG hGl using h₀
  let 𝔮₀ : Ideal R[X] := RingHom.ker (red 𝔭)
  have h𝔮₀ : 𝔮₀.IsPrime := RingHom.ker_isPrime _
  obtain ⟨ι, hι, 𝔮, P, D, d, h𝔮, hgen⟩ := exists_generic_structure 𝔭 (G 𝔮₀) (hG 𝔮₀ h𝔮₀) G hG
  obtain ⟨g, hg, hcell⟩ := eventually_generic.mp hgen
  refine ⟨g, hg, fun x₀ hx₀ ↦ ?_⟩
  have hφ : IsEmbedding (polyEquiv (R := R)) := polyEquiv.isEmbedding
  have hmem (p : ComplexPts R × ℂ) (A : Set (ComplexPts R[X])) (hp : polyEquiv.symm p ∈ A) :
      p ∈ polyEquiv '' A := ⟨_, hp, polyEquiv.apply_symm_apply p⟩
  obtain ⟨r, hr, hinj, hroots⟩ := exists_continuous_roots hx₀
    (fun x : ComplexPts R ↦ D.map (x.ev : R →+* ℂ)) d (fun x hx ↦ (hcell x hx).1.1)
    (by simp only [coeff_map]; exact (continuous_ev _).continuousWithinAt)
    (by rw [coeff_map]; exact (hcell x₀ hx₀).1.2)
    (fun w ↦ ((continuous_evalAt D).comp (Continuous.prodMk_left w)).continuousWithinAt)
    (fun z hz ↦ by
      rw [derivative_map]
      exact (hcell x₀ hx₀).2.1 z hz)
  have hr₀ (i : Fin d) : evalAt x₀ (r i x₀) D = 0 :=
    (hroots.self_of_nhdsWithin hx₀ _).mpr ⟨i, rfl⟩
  choose t ht using fun i ↦ (hcell x₀ hx₀).2.2.2.1 _ (hr₀ i)
  have key := locConst_map_fst_complex (Γ := Γ.map polyEquiv hφ.continuous) (S := cell 𝔭 g)
    (S'' := polyEquiv '' cell 𝔮₀ (G 𝔮₀)) hx₀ (Γ.vanishAt_map hφ h.vanishAt) r
    (fun i ↦ polyEquiv '' cell (𝔮 (t i)) (G (𝔮 (t i)))) hr hinj (fun i ↦ ?_) (fun i ↦ ?_) ?_
  · have e : (Γ.map polyEquiv hφ.continuous).map Prod.fst continuous_fst =
        Γ.map (comap (Algebra.algHom ℂ R R[X])) (continuous_comap _) := map_map Γ _ _ _ _
    rwa [e] at key
  · -- near `x₀`, the zero which continues a zero of `P (t i)` is a zero of the same polynomial
    have hne : ∀ᶠ x in 𝓝[cell 𝔭 g] x₀, ∀ j, t i ≠ j → evalAt x (r i x) (P j) ≠ 0 := by
      refine eventually_all.mpr fun j ↦ ?_
      by_cases hij : t i = j
      · exact Eventually.of_forall fun x h ↦ absurd hij h
      · have hc : ContinuousWithinAt (fun x ↦ evalAt x (r i x) (P j)) (cell 𝔭 g) x₀ :=
          (continuous_evalAt (P j)).continuousAt.comp_continuousWithinAt
            (continuousWithinAt_id.prodMk (hr i))
        exact (hc.tendsto.eventually_ne ((hcell x₀ hx₀).2.2.2.2.1 _ _ hij _ (ht i))).mono
          fun x hx _ ↦ hx
    filter_upwards [hne, hroots, eventually_mem_nhdsWithin] with x hne hroots hx
    obtain ⟨j, hj⟩ := (hcell x hx).2.2.2.1 _ ((hroots _).mpr ⟨i, rfl⟩)
    obtain rfl : t i = j := by_contra fun hij ↦ hne j hij hj
    exact hmem _ _ ((hcell x hx).2.2.2.2.2 _ _ hj)
  · have h1 := (hcell x₀ hx₀).2.2.2.2.2 _ _ (ht i)
    have h2 := (hGl _ (h𝔮 (t i)) _ h1).map hφ
    rwa [polyEquiv.apply_symm_apply] at h2
  · filter_upwards [hroots, eventually_mem_nhdsWithin] with x hroots hx z hz
    have h1 : polyEquiv.symm (x, z) ∈ cell 𝔮₀ (G 𝔮₀) := by
      refine ⟨fun f hf ↦ evalAt_eq_zero_of_red_eq_zero hf hx.1 z, fun h0 ↦ ?_⟩
      obtain ⟨i, hi⟩ := (hroots z).mp ((hcell x hx).2.2.1 z h0)
      exact hz i hi
    refine ⟨hmem _ _ h1, ?_⟩
    have h2 := (hGl _ h𝔮₀ _ h1).map hφ
    rwa [polyEquiv.apply_symm_apply] at h2

/- Generic constructibility passes to the direct image along `R → R[X]`. -/
private theorem GenConst.map_poly [IsNoetherianRing R] {Γ : SoftComplex k (ComplexPts R[X])} {c : ℤ}
    (h : GenConst Γ c) :
    GenConst (Γ.map (comap (Algebra.algHom ℂ R R[X])) (continuous_comap _)) (c + 2) where
  vanishAt x := by
    have : (RingHom.ker x.ev).IsPrime := RingHom.ker_isPrime _
    obtain ⟨g, hg, h⟩ := h.exists_map_poly (RingHom.ker x.ev)
    exact (h x ⟨fun f hf ↦ hf, hg⟩).2
  locConst 𝔭 h𝔭 := by
    obtain ⟨g, hg, h⟩ := h.exists_map_poly 𝔭
    exact ⟨g, hg, fun x hx ↦ (h x hx).1⟩

/- Generic constructibility passes to the direct image along a closed embedding. -/
private theorem GenConst.map_of_surjective {φ : R →ₐ[ℂ] S} (hφ : Function.Surjective φ)
    {Γ : SoftComplex k (ComplexPts S)} {c : ℤ} (h : GenConst Γ c) :
    GenConst (Γ.map (comap φ) (continuous_comap φ)) c where
  vanishAt := Γ.vanishAt_map (isEmbedding_comap hφ) h.vanishAt
  locConst 𝔮 h𝔮 := by
    by_cases hker : RingHom.ker φ ≤ 𝔮
    · have h𝔮' : (𝔮.map φ).IsPrime := Ideal.map_isPrime_of_surjective hφ hker
      obtain ⟨G, hG, hl⟩ := h.locConst _ h𝔮'
      obtain ⟨g, rfl⟩ := hφ G
      have hcell : cell 𝔮 g = comap φ '' cell (𝔮.map φ) (φ g) := by
        ext x
        constructor
        · intro hx
          have hlift (s : S) : ∃ z, ∀ r, φ r = s → x.ev r = z := by
            obtain ⟨r₀, hr₀⟩ := hφ s
            refine ⟨x.ev r₀, fun r hr ↦ sub_eq_zero.mp ?_⟩
            rw [← map_sub]
            exact hx.1 _ (hker (by rw [RingHom.mem_ker, map_sub, hr, hr₀, sub_self]))
          choose f hf using hlift
          have hf' (r : R) : f (φ r) = x.ev r := (hf _ r rfl).symm
          let ψ : S →ₐ[ℂ] ℂ := AlgHom.ofLinearMap
            { toFun := f
              map_add' := fun a b ↦ by
                obtain ⟨a, rfl⟩ := hφ a
                obtain ⟨b, rfl⟩ := hφ b
                rw [← map_add, hf', hf', hf', map_add]
              map_smul' := fun c a ↦ by
                obtain ⟨a, rfl⟩ := hφ a
                rw [← map_smul, hf', hf', map_smul]
                rfl }
            (by
              change f 1 = 1
              rw [← map_one φ, hf', map_one])
            (fun a b ↦ by
              obtain ⟨a, rfl⟩ := hφ a
              obtain ⟨b, rfl⟩ := hφ b
              change f _ = f _ * f _
              rw [← map_mul, hf', hf', hf', map_mul])
          have hψ : comap φ ⟨ψ⟩ = x := ext' fun r ↦ hf' r
          refine ⟨⟨ψ⟩, ⟨fun s hs ↦ ?_, ?_⟩, hψ⟩
          · have : 𝔮.map φ ≤ RingHom.ker ψ := Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
              rw [Ideal.mem_comap, RingHom.mem_ker]
              exact (hf' r).trans (hx.1 r hr)
            exact this hs
          · change f (φ g) ≠ 0
            rw [hf']
            exact hx.2
        · rintro ⟨y, hy, rfl⟩
          exact ⟨fun f hf ↦ hy.1 _ (Ideal.mem_map_of_mem φ hf), hy.2⟩
      refine ⟨g, fun hg ↦ hG (Ideal.mem_map_of_mem φ hg), fun x hx ↦ ?_⟩
      rw [hcell] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := hx
      exact (hl y hy).map (isEmbedding_comap hφ)
    · obtain ⟨g, hg, hg𝔮⟩ := Set.not_subset.mp hker
      have hrange (x) (hx : x ∈ cell 𝔮 g) : x ∉ range (comap φ) := by
        rintro ⟨y, rfl⟩
        refine hx.2 ?_
        rw [comap_ev, show φ g = 0 from hg, map_zero]
      exact ⟨g, hg𝔮, fun x hx ↦
        Γ.locConst_map_of_notMem_range (continuous_comap φ) hrange (hrange x hx)⟩

/-- Generic constructibility passes to the direct image with proper supports along the map of
complex points induced by an algebra generated by `n` elements over a Noetherian algebra. The bound
on the degrees grows by `2 * n`. -/
public theorem GenConst.map_of_generators : ∀ (n : ℕ) {R S : Type} [CommRing R] [Algebra ℂ R]
    [CommRing S] [Algebra ℂ S] [IsNoetherianRing R] (φ : R →ₐ[ℂ] S) (v : Fin n → S)
    (_ : Algebra.adjoin ℂ (range φ ∪ range v) = ⊤) {Γ : SoftComplex k (ComplexPts S)} {c : ℤ}
    (_ : GenConst Γ c), GenConst (Γ.map (comap φ) (continuous_comap φ)) (c + 2 * n)
  | 0, R, S, _, _, _, _, _, φ, v, hv, Γ, c, h => by
    have hφ : Function.Surjective φ := by
      rw [← AlgHom.range_eq_top, ← hv, range_eq_empty v, union_empty]
      exact (Algebra.adjoin_eq φ.range).symm
    simpa using h.map_of_surjective hφ
  | n + 1, R, S, _, _, _, _, _, φ, v, hv, Γ, c, h => by
    let φ' : R[X] →ₐ[ℂ] S :=
      { eval₂RingHom (φ : R →+* S) (v 0) with
        commutes' := fun c ↦ by
          change eval₂ (φ : R →+* S) (v 0) (algebraMap ℂ R[X] c) = algebraMap ℂ S c
          rw [IsScalarTower.algebraMap_apply ℂ R R[X], Polynomial.algebraMap_apply,
            Algebra.algebraMap_self_apply, eval₂_C]
          exact φ.commutes c }
    have hC (r : R) : φ' (C r) = φ r := eval₂_C _ _
    have hX : φ' X = v 0 := eval₂_X _ _
    have hv' : Algebra.adjoin ℂ (range φ' ∪ range (fun i : Fin n ↦ v i.succ)) = ⊤ := by
      refine top_le_iff.mp (hv.ge.trans (Algebra.adjoin_mono ?_))
      rintro _ (⟨r, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨C r, hC r⟩
      · induction i using Fin.cases with
        | zero => exact Or.inl ⟨X, hX⟩
        | succ i => exact Or.inr ⟨i, rfl⟩
    have h1 := (GenConst.map_of_generators n φ' (fun i ↦ v i.succ) hv' h).map_poly
    have e : (Γ.map (comap φ') (continuous_comap φ')).map (comap (Algebra.algHom ℂ R R[X]))
        (continuous_comap _) = Γ.map (comap φ) (continuous_comap φ) := by
      rw [show (Γ.map (comap φ') (continuous_comap φ')).map (comap (Algebra.algHom ℂ R R[X]))
        (continuous_comap _) = _ from map_map Γ _ _ _ _]
      have : comap (Algebra.algHom ℂ R R[X]) ∘ comap φ' = comap φ :=
        funext fun x ↦ ext' fun r ↦ congrArg x.ev (hC r)
      simp only [this]
    rw [e] at h1
    convert h1 using 1
    push_cast
    ring

end MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal

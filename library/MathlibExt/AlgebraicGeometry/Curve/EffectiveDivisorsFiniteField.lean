/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.LPolynomial
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Int.Interval
import MathlibExt.AlgebraicGeometry.Curve.ExistsRestrict
import MathlibExt.AlgebraicGeometry.Curve.IsCurveOverOfTranscendental
import MathlibExt.AlgebraicGeometry.Curve.PointDifference
import MathlibExt.AlgebraicGeometry.Curve.RatFuncGenusExists
import MathlibExt.AlgebraicGeometry.Curve.SeparatingTranscendental

/-!
# Effective divisors and divisor classes over a finite field

Let $K$ be a finite field with $q$ elements and let $F$ be the function field of a curve over $K$
(`AlgebraicCurve.IsCurveOver K F`), finitely generated as a field extension of $K$. This file proves
the classical finiteness results on the places, the effective divisors and the divisor classes of
$F$:

* `AlgebraicCurve.infinite_place`: $F$ has infinitely many places, over any perfect field $K$;
* `AlgebraicCurve.Place.finite_setOf_deg_le`: only finitely many of them have degree at most $d$;
* `AlgebraicCurve.Divisor.finite_setOf_effective_degree_le`: finitely many effective divisors have
  degree at most $d$;
* `AlgebraicCurve.Divisor.exists_natCard_effective_le`: at most $C q^d$ effective divisors have
  degree $d$, for a constant $C$;
* `AlgebraicCurve.Divisor.exists_pow_le_mul_natCard_effective`: at least $q^d / B$ effective
  divisors have degree $d$ if one does, for a constant $B$;
* `AlgebraicCurve.finite_pic0`: the group `AlgebraicCurve.Pic0 K F` of divisor classes of degree
  zero is finite;
* `AlgebraicCurve.Divisor.exists_nsmul_isPrincipal`: one positive integer multiplies every divisor
  of degree zero into a principal divisor.

These results apply to every finite extension $F$ of $K(x)$, with $x$ transcendental over $K$
(`AlgebraicCurve.isCurveOver_of_transcendental_of_perfectField`). The field $K$ need not be the full
field of constants of $F$, and no statement takes the Riemann-Roch formula as a hypothesis.
`AlgebraicCurve.finite_pic0` provides the hypothesis `hPic` of
`AlgebraicCurve.exists_LPolynomial_of_finite_of_riemannRoch`.
-/

@[expose] public section

namespace AlgebraicCurve

open IsDedekindDomain Polynomial

section RationalFunctionField

open RationalFunctionField

variable (K : Type*) [Field K]

private theorem infinite_heightOneSpectrum_polynomial : Infinite (HeightOneSpectrum K[X]) := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have := Fintype.ofFinite (HeightOneSpectrum K[X])
  choose p hp hspan using exists_irreducible_span K
  have hprod : ∏ w, p w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => (hp w).ne_zero
  have hdeg : 0 < (X * ∏ w, p w + 1).natDegree := by
    rw [← C_1, natDegree_add_C, natDegree_X_mul hprod]
    exact Nat.succ_pos _
  obtain ⟨g, hg, hdvd⟩ := exists_irreducible_of_natDegree_pos hdeg
  have hgp : g ∣ p (heightOneSpectrumOfIrreducible K hg) :=
    (Ideal.span_singleton_eq_span_singleton.mp (hspan (heightOneSpectrumOfIrreducible K hg))).dvd
  have h1 : g ∣ X * ∏ w, p w :=
    (hgp.trans (Finset.dvd_prod_of_mem p (Finset.mem_univ _))).mul_left X
  exact hg.not_isUnit (isUnit_of_dvd_one ((dvd_add_right h1).mp hdvd))

private theorem finite_setOf_ratFunc_deg_le [Finite K] (d : ℕ) :
    {v : Place K (RatFunc K) | v.deg ≤ d}.Finite := by
  classical
  have : Finite (degreeLT K (d + 1)) :=
    Finite.of_equiv _ (degreeLTEquiv K (d + 1)).toEquiv.symm
  let g : K[X] → Place K (RatFunc K) := fun p =>
    if h : Irreducible p then finitePlace K h else placeInfty K
  refine (((degreeLT K (d + 1) : Set K[X]).toFinite.image g).insert (placeInfty K)).subset
    fun v hv => ?_
  rcases eq_ofHeightOneSpectrum_or_eq_placeInfty v with ⟨w, rfl⟩ | h
  · obtain ⟨p, hp, hwp⟩ := exists_irreducible_span K w
    refine Or.inr ⟨p, mem_degreeLT.mpr ?_, ?_⟩
    · rw [degree_eq_natDegree hp.ne_zero, ← deg_ofHeightOneSpectrum K hwp]
      exact_mod_cast Nat.lt_succ_of_le hv
    · simp only [g, dite_eq_left hp, finitePlace_def]
      exact congrArg _ (HeightOneSpectrum.ext hwp.symm)
  · exact Or.inl h

end RationalFunctionField

section Principal

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem apply_mul_deg_le_degree {D : Divisor K F} (hD : 0 ≤ D) (v : Place K F) :
    D v * v.deg ≤ Divisor.degree D := by
  classical
  have h := Divisor.degree_nonneg_of_nonneg (E := D.erase v) fun w => by
    rw [Finsupp.erase_apply]
    split_ifs
    · exact le_rfl
    · exact hD w
  have h' := congrArg Divisor.degree (Finsupp.single_add_erase v D)
  rw [map_add, Divisor.degree_single] at h'
  linarith

variable [IsCurveOver K F]

variable (K) in
private noncomputable def divOf (f : F) : Divisor K F :=
  open scoped Classical in
  if hf : f = 0 then 0 else (IsCurveOver.exists_divisor (K := K) f hf).choose

private theorem divOf_apply (f : F) (v : Place K F) : divOf K f v = v.ord f := by
  rw [divOf]
  split_ifs with hf
  · simp [hf]
  · exact (IsCurveOver.exists_divisor (K := K) f hf).choose_spec.1 v

private theorem degree_divOf (f : F) : Divisor.degree (divOf K f) = 0 := by
  rw [divOf]
  split_ifs with hf
  · exact map_zero _
  · exact (IsCurveOver.exists_divisor (K := K) f hf).choose_spec.2

private theorem mem_lSpace_iff_nonneg {D : Divisor K F} {f : F} (hf : f ≠ 0) :
    f ∈ LSpace D ↔ 0 ≤ D + divOf K f := by
  rw [mem_lSpace_iff_ord, or_iff_right hf, Finsupp.le_def]
  refine forall_congr' fun v => ?_
  rw [Finsupp.add_apply, divOf_apply, Finsupp.zero_apply, neg_le_iff_add_nonneg']

private theorem eq_zero_of_mem_lSpace_zero {f : F} (hf : f ∈ LSpace (0 : Divisor K F))
    {v : Place K F} (hv : 0 < v.ord f) : f = 0 := by
  by_contra hf0
  have h := apply_mul_deg_le_degree ((mem_lSpace_iff_nonneg hf0).mp hf) v
  rw [zero_add, degree_divOf, divOf_apply] at h
  have h1 : (1 : ℤ) ≤ v.deg := by exact_mod_cast IsCurveOver.one_le_deg v
  nlinarith

end Principal

section Curve

variable (K F : Type*) [Field K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F]
  [IsCurveOver K F]

/-- **A curve over a perfect field has infinitely many places.** Let $K$ be a perfect field, for
instance a finite field, and let $F$ be the function field of a curve over $K$ (`IsCurveOver K F`),
finitely generated as a field extension of $K$. Then $F$ has infinitely many places over $K$.

Source: H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in
Mathematics 254, Springer, 2009; formalized here. -/
theorem infinite_place [PerfectField K] : Infinite (Place K F) := by
  obtain ⟨t, htr, hfd, hsep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨_, _, _, _, -, -⟩ := exists_ratFunc_algebra_of_transcendental htr hfd hsep
  have := infinite_heightOneSpectrum_polynomial K
  have : Infinite (Place K (RatFunc K)) :=
    Infinite.of_injective _ (Place.ofHeightOneSpectrum_injective (K := K) (R := K[X]))
  exact Infinite.of_surjective (fun w : Place K F => w.restrict (RatFunc K)) fun v =>
    v.exists_restrict_eq

variable [Finite K]

/-- **A curve over a finite field has finitely many places of bounded degree.** Let $K$ be a finite
field and let $F$ be the function field of a curve over $K$ (`IsCurveOver K F`), finitely generated
as a field extension of $K$. For every natural number $d$, there are only finitely many places of
$F$ over $K$ of degree at most $d$, the degree of a place being the dimension of its residue field
over $K$.

Source: M. Rosen, *Number Theory in Function Fields*, 2002; formalized here. -/
theorem Place.finite_setOf_deg_le (d : ℕ) : {v : Place K F | v.deg ≤ d}.Finite := by
  obtain ⟨t, htr, hfd, hsep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨_, _, _, _, -, -⟩ := exists_ratFunc_algebra_of_transcendental htr hfd hsep
  refine ((finite_setOf_ratFunc_deg_le K d).biUnion fun v _ =>
    Place.finite_setOf_restrict_eq (F' := F) v).subset fun w hw => ?_
  refine Set.mem_biUnion (x := w.restrict (RatFunc K)) ?_ rfl
  exact (Nat.le_of_dvd (IsCurveOver.one_le_deg w)
    ⟨_, (w.deg_restrict_mul_inertiaDeg (F := RatFunc K)).symm⟩).trans hw

/-- **A curve over a finite field has finitely many effective divisors of bounded degree.** Let $K$
be a finite field and let $F$ be the function field of a curve over $K$ (`IsCurveOver K F`),
finitely generated as a field extension of $K$. For every integer $d$, there are only finitely many
effective divisors of $F$ (divisors $D \ge 0$) of degree at most $d$. In particular, there are
finitely many effective divisors of each degree.

Source: M. Rosen, *Number Theory in Function Fields*, 2002; formalized here. -/
theorem Divisor.finite_setOf_effective_degree_le (d : ℤ) :
    {D : Divisor K F | 0 ≤ D ∧ Divisor.degree D ≤ d}.Finite := by
  classical
  let S := (Place.finite_setOf_deg_le K F d.toNat).toFinset
  refine (Set.finite_Icc 0 (Finsupp.indicator S fun _ _ => d)).subset
    fun D hD => ⟨hD.1, fun v => ?_⟩
  have h1 := apply_mul_deg_le_degree hD.1 v
  have h2 : (1 : ℤ) ≤ v.deg := by exact_mod_cast IsCurveOver.one_le_deg v
  have h3 : 0 ≤ D v := hD.1 v
  have h4 := hD.2
  by_cases hv : v ∈ S
  · rw [Finsupp.indicator_of_mem hv]
    nlinarith
  · rw [Finsupp.indicator_of_notMem hv]
    by_contra! h5
    refine hv ((Set.Finite.mem_toFinset _).mpr ?_)
    change v.deg ≤ d.toNat
    have : (v.deg : ℤ) ≤ d := by nlinarith
    omega

private theorem finite_effective (d : ℤ) :
    Finite {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = d} := by
  have h : {D : Divisor K F | 0 ≤ D ∧ Divisor.degree D = d}.Finite :=
    (Divisor.finite_setOf_effective_degree_le K F d).subset fun D hD => ⟨hD.1, hD.2.le⟩
  exact h.to_subtype

private theorem finite_lSpace_zero : Finite (LSpace (0 : Divisor K F)) := by
  have := infinite_place K F
  obtain ⟨P⟩ : Nonempty (Place K F) := inferInstance
  have : Finite P.ResidueField := Module.finite_of_finite K
  have hmem (f : LSpace (0 : Divisor K F)) : (f : F) ∈ P.toValuationSubring := by
    rcases eq_or_ne (f : F) 0 with h | h
    · rw [h]
      exact zero_mem _
    · exact P.mem_of_ord_nonneg h (by simpa using (mem_lSpace_iff_ord.mp f.2).resolve_left h P)
  refine Finite.of_injective (fun f : LSpace (0 : Divisor K F) =>
    IsLocalRing.residue P.toValuationSubring ⟨f, hmem f⟩) fun f g h => ?_
  by_contra hfg
  have h0 : (f : F) - g ≠ 0 := fun h => hfg (Subtype.ext (sub_eq_zero.mp h))
  refine h0 (eq_zero_of_mem_lSpace_zero (Submodule.sub_mem _ f.2 g.2) (v := P) ?_)
  rw [← P.mem_maximalIdeal_iff_ord_pos h0 (sub_mem (hmem f) (hmem g)),
    ← IsLocalRing.residue_eq_zero_iff]
  exact (map_sub (IsLocalRing.residue P.toValuationSubring) ⟨f, hmem f⟩ ⟨g, hmem g⟩).trans
    (sub_eq_zero.mpr h)

private theorem finite_lSpace (D : Divisor K F) : Finite (LSpace D) :=
  have := finite_lSpace_zero K F
  have := finiteDimensional_lSpace D
  Module.finite_of_finite K

private theorem natCard_lSpace (D : Divisor K F) :
    Nat.card (LSpace D) = Nat.card K ^ ell D :=
  have := finite_lSpace K F D
  Module.natCard_eq_pow_finrank

private theorem riemannGenusBounded_of_finite : RiemannGenusBounded K F := by
  classical
  obtain ⟨t, htr, hfd, hsep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨_, _, _, _, -, -⟩ := exists_ratFunc_algebra_of_transcendental htr hfd hsep
  have := infinite_place K F
  have := finite_lSpace_zero K F
  obtain ⟨-, -, γ, _, h⟩ := RationalFunctionField.stichtenothGenusExists_of_ratFunc_tower K F
  exact ⟨γ - 1, h.isMax⟩

private theorem exists_forall_exists_effective : ∃ D₁ : Divisor K F, ∀ D : Divisor K F,
    Divisor.degree D = Divisor.degree D₁ → ∃ g : F, g ≠ 0 ∧ 0 ≤ D + divOf K g := by
  have := infinite_place K F
  obtain ⟨P⟩ : Nonempty (Place K F) := inferInstance
  obtain ⟨γ, hγ⟩ := riemannGenusBounded_of_finite K F
  have hP : (1 : ℤ) ≤ P.deg := by exact_mod_cast IsCurveOver.one_le_deg P
  refine ⟨Finsupp.single P (γ.toNat + 1 : ℤ), fun D hD => ?_⟩
  have h1 := hγ D
  rw [hD, Divisor.degree_single] at h1
  have h2 := Int.self_le_toNat γ
  have h3 : LSpace D ≠ ⊥ := fun h => by
    rw [ell, h, finrank_bot] at h1
    push_cast at h1
    nlinarith
  obtain ⟨g, hgD, hg0⟩ := (Submodule.ne_bot_iff _).mp h3
  exact ⟨g, hg0, (mem_lSpace_iff_nonneg hg0).mp hgD⟩

variable {K F}

private theorem natCard_lSpace_le {D : Divisor K F} {d : ℕ} (hD : Divisor.degree D = d) :
    Nat.card (LSpace D) ≤ Nat.card K ^ d * Nat.card (LSpace (0 : Divisor K F)) := by
  have := finite_lSpace_zero K F
  by_cases hbot : ∃ g ∈ LSpace D, g ≠ 0
  · obtain ⟨g, hgD, hg0⟩ := hbot
    have := finite_lSpace K F (D + divOf K g)
    have hle : Nat.card (LSpace D) ≤ Nat.card (LSpace (D + divOf K g)) := by
      refine Nat.card_le_card_of_injective
        (fun f : LSpace D => (⟨f * g⁻¹, mul_mem_lSpace_add f.2 ?_⟩ : LSpace (D + divOf K g)))
        fun f f' h => Subtype.ext (mul_right_cancel₀ (inv_ne_zero hg0) (congrArg Subtype.val h))
      exact mem_lSpace_iff_ord.mpr (Or.inr fun v => by rw [divOf_apply, v.ord_inv])
    have h := ell_le_degree_add_ellZero ((mem_lSpace_iff_nonneg hg0).mp hgD)
    rw [map_add, degree_divOf, add_zero, hD] at h
    refine hle.trans ?_
    rw [natCard_lSpace, natCard_lSpace, ← pow_add]
    exact Nat.pow_le_pow_right Nat.card_pos (by exact_mod_cast h)
  · push Not at hbot
    have : Subsingleton (LSpace D) :=
      ⟨fun a b => Subtype.ext ((hbot a a.2).trans (hbot b b.2).symm)⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr this).trans
      (Nat.mul_pos (pow_pos Nat.card_pos d) Nat.card_pos)

private theorem natCard_lSpace_le_mul {D : Divisor K F} (hD : 0 ≤ D) {d : ℕ}
    (hd : Divisor.degree D = d) :
    Nat.card (LSpace D) ≤ Nat.card {E : Divisor K F // 0 ≤ E ∧ Divisor.degree E = d} *
      Nat.card (LSpace (0 : Divisor K F)) := by
  let S := {E : Divisor K F // 0 ≤ E ∧ Divisor.degree E = d}
  have := finite_effective K F d
  have := finite_lSpace_zero K F
  have hg : ∀ E : S, ∃ g : F, ∀ f : F, f ≠ 0 → D + divOf K f = E → g ≠ 0 ∧ D + divOf K g = E := by
    intro E
    by_cases h : ∃ g : F, g ≠ 0 ∧ D + divOf K g = E
    · obtain ⟨g, hg⟩ := h
      exact ⟨g, fun _ _ _ => hg⟩
    · exact ⟨0, fun f hf hfE => absurd ⟨f, hf, hfE⟩ h⟩
  choose g hg using hg
  have key : ∀ f : LSpace D, ∃ p : S × LSpace (0 : Divisor K F), (f : F) = p.2 * g p.1 := by
    intro f
    rcases eq_or_ne (f : F) 0 with hf | hf
    · exact ⟨(⟨D, hD, hd⟩, 0), by simp [hf]⟩
    · let E : S := ⟨D + divOf K (f : F), (mem_lSpace_iff_nonneg hf).mp f.2, by
        rw [map_add, degree_divOf, add_zero, hd]⟩
      obtain ⟨hg0, hgE⟩ := hg E f hf rfl
      refine ⟨(E, ⟨f * (g E)⁻¹, mem_lSpace_iff_ord.mpr (Or.inr fun v => ?_)⟩),
        (inv_mul_cancel_right₀ hg0 _).symm⟩
      have h := DFunLike.congr_fun (add_left_cancel hgE) v
      rw [divOf_apply, divOf_apply] at h
      rw [v.ord_mul hf (inv_ne_zero hg0), v.ord_inv, h, add_neg_cancel]
      exact le_rfl
  choose p hp using key
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective p fun f f' h => Subtype.ext (by rw [hp f, hp f', h])

variable (K F)

/-- **Upper bound for the number of effective divisors over a finite field.** Let $K$ be a finite
field with $q$ elements and let $F$ be the function field of a curve over $K$ (`IsCurveOver K F`),
finitely generated as a field extension of $K$. There is a constant $C$ such that, for every natural
number $d$, there are at most $C q^d$ effective divisors of $F$ (divisors $D \ge 0$) of degree $d$.

Source: M. Rosen, *Number Theory in Function Fields*, 2002; formalized here. -/
theorem Divisor.exists_natCard_effective_le : ∃ C : ℕ, ∀ d : ℕ,
    Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = d} ≤ C * Nat.card K ^ d := by
  obtain ⟨D₁, hD₁⟩ := exists_forall_exists_effective K F
  let S := {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = Divisor.degree D₁}
  have := finite_effective K F (Divisor.degree D₁)
  have : Fintype S := Fintype.ofFinite S
  refine ⟨Nat.card S * Nat.card (LSpace (0 : Divisor K F)), fun d => ?_⟩
  let T := {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = d}
  rcases isEmpty_or_nonempty T with hT | ⟨⟨D₀, -, hD₀⟩⟩
  · exact (Nat.card_of_isEmpty (α := T)).trans_le (Nat.zero_le _)
  have key : ∀ D : T, ∃ p : Σ E : S, LSpace (E.1 + (D₀ - D₁)),
      D.1 = p.1.1 + (D₀ - D₁) + divOf K (p.2 : F) := by
    rintro ⟨D, hD, hDd⟩
    obtain ⟨g, hg0, hg⟩ := hD₁ (D - (D₀ - D₁)) (by simp [hDd, hD₀])
    have h : D = D - (D₀ - D₁) + divOf K g + (D₀ - D₁) + divOf K g⁻¹ := by
      ext v
      simp only [Finsupp.add_apply, Finsupp.sub_apply, divOf_apply, v.ord_inv]
      ring
    exact ⟨⟨⟨D - (D₀ - D₁) + divOf K g, hg, by simp [hDd, hD₀, degree_divOf]⟩,
      ⟨g⁻¹, (mem_lSpace_iff_nonneg (inv_ne_zero hg0)).mpr (h ▸ hD)⟩⟩, h⟩
  choose p hp using key
  have (E : S) : Finite (LSpace (E.1 + (D₀ - D₁))) := finite_lSpace K F _
  calc Nat.card T ≤ Nat.card (Σ E : S, LSpace (E.1 + (D₀ - D₁))) :=
        Nat.card_le_card_of_injective p fun D D' h => Subtype.ext (by rw [hp D, hp D', h])
    _ = ∑ E : S, Nat.card (LSpace (E.1 + (D₀ - D₁))) := Nat.card_sigma
    _ ≤ ∑ _E : S, Nat.card K ^ d * Nat.card (LSpace (0 : Divisor K F)) :=
        Finset.sum_le_sum fun E _ => natCard_lSpace_le (by simp [E.2.2, hD₀])
    _ = Nat.card S * Nat.card (LSpace (0 : Divisor K F)) * Nat.card K ^ d := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
        ring

/-- **Lower bound for the number of effective divisors over a finite field.** Let $K$ be a finite
field with $q$ elements and let $F$ be the function field of a curve over $K$ (`IsCurveOver K F`),
finitely generated as a field extension of $K$. There is a constant $B$ such that $q^d \le B A_d$
for every natural number $d$ that is the degree of an effective divisor of $F$ (a divisor
$D \ge 0$), where $A_d$ is the number of effective divisors of degree $d$. For instance, $d$ can be
any multiple of the degree of a place.

Source: M. Rosen, *Number Theory in Function Fields*, 2002; formalized here. -/
theorem Divisor.exists_pow_le_mul_natCard_effective : ∃ B : ℕ, ∀ (d : ℕ) (D : Divisor K F),
    0 ≤ D → Divisor.degree D = d →
      Nat.card K ^ d ≤ B * Nat.card {E : Divisor K F // 0 ≤ E ∧ Divisor.degree E = d} := by
  obtain ⟨γ, hγ⟩ := riemannGenusBounded_of_finite K F
  refine ⟨Nat.card K ^ γ.toNat * Nat.card (LSpace (0 : Divisor K F)), fun d D hD hd => ?_⟩
  have h : d ≤ γ.toNat + ell D := by
    have h1 := hγ D
    have h2 := Int.self_le_toNat γ
    omega
  calc Nat.card K ^ d ≤ Nat.card K ^ (γ.toNat + ell D) := Nat.pow_le_pow_right Nat.card_pos h
    _ = Nat.card K ^ γ.toNat * Nat.card (LSpace D) := by rw [pow_add, natCard_lSpace]
    _ ≤ _ := (Nat.mul_le_mul_left _ (natCard_lSpace_le_mul hD hd)).trans_eq (by ring)

/-- **The degree-zero divisor class group of a curve over a finite field is finite.** Let $K$ be a
finite field and let $F$ be the function field of a curve over $K$ (`IsCurveOver K F`), finitely
generated as a field extension of $K$. Then the group `Pic0 K F` of divisors of $F$ of degree zero
modulo principal divisors is finite. The field $K$ need not be the full field of constants of $F$.

Source: M. Rosen, *Number Theory in Function Fields*, 2002; formalized here. -/
theorem finite_pic0 : Finite (Pic0 K F) := by
  obtain ⟨D₁, hD₁⟩ := exists_forall_exists_effective K F
  let S := {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = Divisor.degree D₁}
  have := finite_effective K F (Divisor.degree D₁)
  refine Finite.of_surjective (fun E : S => Pic0.mk ⟨E.1 - D₁, by
    rw [Divisor.mem_degZero, map_sub, E.2.2, sub_self]⟩) fun c => ?_
  obtain ⟨⟨D, hD⟩, rfl⟩ := Pic0.mk_surjective c
  rw [Divisor.mem_degZero] at hD
  obtain ⟨g, hg0, hg⟩ := hD₁ (D + D₁) (by rw [map_add, hD, zero_add])
  refine ⟨⟨D + D₁ + divOf K g, hg, by rw [map_add, map_add, hD, degree_divOf, zero_add,
    add_zero]⟩, ?_⟩
  refine sub_eq_zero.mp ((Pic0.mk_eq_zero_iff (_ - _)).mpr ⟨g, hg0, fun v => ?_⟩)
  simp only [AddSubgroup.coe_sub, Finsupp.sub_apply, Finsupp.add_apply, divOf_apply]
  ring

/-- **Over a finite field, one positive multiple makes every divisor of degree zero principal.** Let
$K$ be a finite field and let $F$ be the function field of a curve over $K$ (`IsCurveOver K F`),
finitely generated as a field extension of $K$. There is a positive integer $h$ such that, for every
divisor $D$ of $F$ of degree zero, $h D$ is principal, that is, the divisor of a nonzero element of
$F$.

Source: M. Rosen, *Number Theory in Function Fields*, 2002; formalized here. -/
theorem Divisor.exists_nsmul_isPrincipal : ∃ h : ℕ, 0 < h ∧ ∀ D : Divisor K F,
    Divisor.degree D = 0 → Divisor.IsPrincipal (h • D) := by
  have := finite_pic0 K F
  refine ⟨Nat.card (Pic0 K F), Nat.card_pos, fun D hD => ?_⟩
  have h : Pic0.mk (Nat.card (Pic0 K F) • (⟨D, hD⟩ : Divisor.degZero (K := K) (F := F))) = 0 :=
    card_nsmul_eq_zero' (x := Pic0.mk (⟨D, hD⟩ : Divisor.degZero (K := K) (F := F)))
  exact (Pic0.mk_eq_zero_iff _).mp h

end Curve

end AlgebraicCurve

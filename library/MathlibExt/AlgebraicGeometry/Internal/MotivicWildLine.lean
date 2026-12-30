/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicWildSplit

/-!
# A line test for the wild twists

Over a field `K` of characteristic five with `Split K`, adjoin a fifth root of a non-fifth-power
coefficient `a`. Use a derivation on the extended line to test constancy of `x` in the equations
`C a = S x ^ m * u ^ 5` for `m = 1` or `2`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

namespace Wild

open Polynomial TrivSqZeroExt

variable {K E : Type} [Field K] [Field E]

private instance primeFiveLine : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem derivation_of_root [CharP K 5] {a : K} (ha : ∀ y, y ^ 5 ≠ a) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (d : Derivation K E E) (b : E),
      b ^ 5 = algebraMap K E a ∧ d b = b := by
  let p := X ^ 5 - C a
  have hp : Fact (Irreducible p) := ⟨irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 5) ha⟩
  let E := AdjoinRoot p
  let b := AdjoinRoot.root p
  have hb : b ^ 5 = algebraMap K E a := by
    have h : AdjoinRoot.mk p (X ^ 5 - C a) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, sub_eq_zero] at h
    exact h
  have hp' : CharP E 5 := charP_of_injective_ringHom (algebraMap K E).injective 5
  let z : TrivSqZeroExt E E := (b, b)
  let i := Algebra.ofId K (TrivSqZeroExt E E)
  have hz : p.eval₂ i.toRingHom z = 0 := by
    change (X ^ 5 - C a).eval₂ i.toRingHom z = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    apply TrivSqZeroExt.ext
    · rw [fst_pow]; exact hb
    · rw [snd_pow, nsmul_eq_mul, CharP.cast_eq_zero E 5, zero_mul]; rfl
  let f := AdjoinRoot.liftAlgHom p i z hz
  have hf : f b = z := AdjoinRoot.liftAlgHom_root p i z hz
  have hfst : (fstHom K E E).comp f = AlgHom.id K E := by
    apply AdjoinRoot.algHom_ext
    change (f b).fst = b
    rw [hf]; rfl
  have hid : IsFractionRing E E := IsFractionRing.of_field E E (fun x => ⟨x, 1, by simp⟩)
  obtain ⟨d, hd⟩ := Elliptic.derive_of_dual f (fun x => DFunLike.congr_fun hfst x)
  refine ⟨E, inferInstance, inferInstance, d, b, hb, ?_⟩
  exact (hd b).trans (by rw [hf]; rfl)

private theorem line_lift [Algebra K E] (d : Derivation K E E) :
    ∃ (f : RatFunc K →+* RatFunc E) (D : Derivation K (RatFunc E) (RatFunc E)),
      (∀ c, f (RatFunc.C c) = RatFunc.C (algebraMap K E c)) ∧ f RatFunc.X = RatFunc.X ∧
      (∀ c, D (RatFunc.C c) = RatFunc.C (d c)) ∧ D RatFunc.X = 0 ∧ ∀ y, D (f y) = 0 := by
  let j := algebraMap K E
  let l := (algebraMap E[X] (RatFunc E)).comp (mapRingHom j)
  have hl : Function.Injective l := (RatFunc.algebraMap_injective _).comp
    (Polynomial.map_injective j j.injective)
  let f : RatFunc K →+* RatFunc E := IsFractionRing.lift hl
  have hf (p : K[X]) : f (algebraMap K[X] (RatFunc K) p) =
      algebraMap E[X] (RatFunc E) (p.map j) := IsFractionRing.lift_algebraMap hl p
  have hc (c : K) : f (RatFunc.C c) = RatFunc.C (j c) := by
    rw [← RatFunc.algebraMap_C, hf, map_C, RatFunc.algebraMap_C]
  have hx : f RatFunc.X = RatFunc.X := by
    rw [← RatFunc.algebraMap_X, hf, Polynomial.map_X, RatFunc.algebraMap_X]
  obtain ⟨D, hD, hz⟩ := rational_extension d 0
  have hd (c : K) : D (f (algebraMap K (RatFunc K) c)) = 0 := by
    rw [RatFunc.algebraMap_eq_C, hc, hD, d.map_algebraMap, map_zero]
  have hg : Generate K (RatFunc.X : RatFunc K) RatFunc.X := by
    intro F h _
    apply top_unique
    rw [← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
    exact h
  have ht : D (f RatFunc.X) = 0 := by rw [hx, hz]
  exact ⟨f, D, hc, hx, hD, hz, all_killed hg f D hd ht ht⟩

private theorem reflects_C [Algebra K E] (f : RatFunc K →+* RatFunc E)
    (hc : ∀ c, f (RatFunc.C c) = RatFunc.C (algebraMap K E c)) (hx : f RatFunc.X = RatFunc.X)
    {x : RatFunc K} {b : E} (h : f x = RatFunc.C b) : ∃ a, x = RatFunc.C a := by
  let i := algebraMap K E
  let j := algebraMap K[X] (RatFunc K)
  let l := algebraMap E[X] (RatFunc E)
  have he (p : K[X]) : f (j p) = l (p.map i) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        show j X = RatFunc.X from RatFunc.algebraMap_X, hx,
        show j (C c) = RatFunc.C c from RatFunc.algebraMap_C _, hc,
        Polynomial.map_mul, Polynomial.map_pow, map_C, Polynomial.map_X, map_mul, map_pow]
      rw [show l X = RatFunc.X from RatFunc.algebraMap_X,
        show l (C (i c)) = RatFunc.C (i c) from RatFunc.algebraMap_C _]
  have hq : j x.denom ≠ 0 :=
    (map_ne_zero_iff j (RatFunc.algebraMap_injective _)).mpr x.denom_ne_zero
  have hpq : x.num.map i = x.denom.map i * C b := by
    apply RatFunc.algebraMap_injective E
    change l _ = l _
    rw [map_mul, ← he, ← he, show l (C b) = RatFunc.C b from RatFunc.algebraMap_C _, ← h, ← map_mul]
    exact congrArg f (mul_div_cancel₀ (j x.num) hq |>.symm.trans
      (congrArg (j x.denom * ·) x.num_div_denom))
  have h₁ := congrArg (fun p : E[X] => p.coeff x.denom.natDegree) hpq
  rw [coeff_map, coeff_mul_C, coeff_map, coeff_natDegree, x.monic_denom.leadingCoeff, map_one,
    one_mul] at h₁
  exact ⟨x.num.coeff x.denom.natDegree, f.injective (by rw [h, hc, ← h₁])⟩

/-- Over a characteristic-five field `K` with `Split K`, if `a` is not a fifth power and
`C a = S x ^ 2 * u ^ 5` in `RatFunc K`, then `x` is constant. -/
private theorem rational_constant [CharP K 5] (hsp : Split K) {a : K} (ha : ∀ y, y ^ 5 ≠ a)
    {x u : RatFunc K} (he : RatFunc.C a = S x ^ 2 * u ^ 5) : ∃ c, x = RatFunc.C c := by
  by_contra hnc
  have ht := RatFunc.transcendental_of_ne_C x hnc
  obtain ⟨_, hs, _, hx⟩ := nonzero_at_transcendental ht
  have hn : a ≠ 0 := fun h => ha 0 (by simp [h])
  have hu : u ≠ 0 := fun h => (_root_.map_ne_zero RatFunc.C).mpr hn (he.trans (by simp [h]))
  obtain ⟨E, _, _, d, b, hb, hd⟩ := derivation_of_root ha
  have hchar : CharP E 5 := charP_of_injective_ringHom (algebraMap K E).injective 5
  obtain ⟨f, D, hc, hX, hD, hDX, hkill⟩ := line_lift d
  have he' : (RatFunc.C b : RatFunc E) ^ 5 = S (f x) ^ 2 * f u ^ 5 := by
    rw [← map_pow, hb, ← hc, he]
    simp only [S, map_mul, map_add, map_pow]
  have hs' : S (f x) ≠ 0 := by
    simpa only [S, map_add, map_pow, map_zero] using f.injective.ne hs
  have hx' : 2 * f x - S (f x) ≠ 0 := by
    simpa only [S, map_sub, map_mul, map_ofNat, map_add, map_pow, map_zero] using f.injective.ne hx
  have hu' := (_root_.map_ne_zero f).mpr hu
  obtain ⟨g, hg, hbg, hsg⟩ := recover hx' hs' hu' he'
  let j := algebraMap E[X] (RatFunc E)
  have hd' : D (RatFunc.C b) = j (C 1) * RatFunc.C b := by
    rw [hD, hd, map_one, map_one, one_mul]
  have hparam := parameter_equation D hu' hsg (hkill u) hd' hbg
  have hreg : Scaled D j 1 := by
    apply scaled_of_generators
    · intro a
      exact ⟨d a, by unfold j; rw [RatFunc.algebraMap_C, hD, RatFunc.algebraMap_C]⟩
    · exact ⟨0, by unfold j; rw [RatFunc.algebraMap_X, hDX, mul_zero, map_zero]⟩
  have h₂ : (2 : E) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff E 5 2).not.mpr (by decide)
  obtain ⟨c, hgc⟩ := constant_in_free_variable (RatFunc.algebraMap_injective E) hreg
    (hsp.map (algebraMap K E)) h₂ g.isCoprime_num_denom g.denom_ne_zero one_ne_zero
    g.num_div_denom.symm hsg hparam
  rw [hgc, RatFunc.algebraMap_C, ← map_pow] at hg
  exact hnc (reflects_C f hc hX hg.symm)

/-- Over a characteristic-five field `K` with `Split K`, if `a` is not a fifth power and
`C a = S x ^ m * u ^ 5` in `RatFunc K` for `m = 1` or `2`, then `x` is constant. -/
theorem rational_constant_both [CharP K 5] (hsp : Split K) {a : K} (ha : ∀ y, y ^ 5 ≠ a)
    {x u : RatFunc K} {m : ℕ} (hm : m = 1 ∨ m = 2) (he : RatFunc.C a = S x ^ m * u ^ 5) :
    ∃ c, x = RatFunc.C c := by
  rcases hm with rfl | rfl
  · have ha' (y : K) : y ^ 5 ≠ a ^ 2 := by
      intro h
      obtain ⟨r, _, hr⟩ := (pow_eq_pow_iff_of_coprime (by decide : Nat.Coprime 5 2)).mp h
      exact ha r hr.symm
    apply rational_constant hsp ha' (u := u ^ 2)
    rw [map_pow, he, pow_one]; ring
  · exact rational_constant hsp ha he

end Wild

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

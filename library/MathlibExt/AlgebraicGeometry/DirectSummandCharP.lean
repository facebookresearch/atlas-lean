/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DirectSummandNormal
public import MathlibExt.RingTheory.MiracleFlatnessMiracleFlatness
public import MathlibExt.RingTheory.Depth.FiniteLocalHom
public import MathlibExt.RingTheory.Depth.QuotSMulTop

/-!
# Splittings over regular local rings of prime characteristic

If a regular local ring `R` of prime characteristic acts faithfully on a finite `R`-algebra `S`,
then some `R`-linear map `S → R` sends `1` to `1` (`split_charP`).

Let `S` be module-finite over a Noetherian local ring `R`, and let `f : R →+* T` be flat. If an
`R`-linear map `S → T` for the action via `f` sends `1` outside the extension of the maximal ideal
of `R`, then `R → S` has an `R`-linear retraction (`split_of_flat_target`).

The splitting in prime characteristic is a theorem of Hochster. It rests here on the flatness of
Frobenius on regular local rings, a theorem of Kunz.

Source: M. Hochster, *Contracted ideals from integral extensions of regular rings* (Nagoya Math. J.
51, 1973, 25–43).

Source: E. Kunz, *Characterizations of regular local rings of characteristic p* (Amer. J. Math. 91,
1969).

Source: cf. B. Bhatt, *On the direct summand conjecture and its derived variant*
(arXiv:1608.08882v2, 2017, §1 and Remark 5.5).
-/

open IsLocalRing
open scoped Pointwise nonZeroDivisors

namespace DirectSummandAux.Internal

private theorem depth_eq_rank (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    depth (ModuleCat.of R R) = (maximalIdeal R).spanFinrank := by
  induction hd : (maximalIdeal R).spanFinrank using Nat.strong_induction_on generalizing R with
  | ind d ih =>
    by_cases hd0 : d = 0
    · rw [hd0, Nat.cast_zero]
      have hm : maximalIdeal R = ⊥ :=
        (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp (hd.trans hd0)
      by_contra h
      obtain ⟨x, hx, hr⟩ := one_le_depth_iff.mp (Order.one_le_iff_ne_zero.mpr h)
      rw [hm, Ideal.mem_bot] at hx
      subst x
      exact zero_ne_one (hr (show (0 : R) • (0 : R) = (0 : R) • (1 : R) by simp))
    have hpos : 0 < ringKrullDim R := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hd]
      exact_mod_cast Nat.pos_of_ne_zero hd0
    obtain ⟨x, hx, hx2, hmin⟩ :=
      exists_mem_maximalIdeal_notMem_sq_forall_minimalPrimes_notMem R hpos
    let Q := R ⧸ Ideal.span {x}
    have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hx)
    have : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk _)
      Ideal.Quotient.mk_surjective
    obtain ⟨hq, he⟩ :=
      IsRegularLocalRing.quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem
        R hx hx2 hmin
    have : IsRegularLocalRing Q := hq
    have e : (maximalIdeal Q).spanFinrank + 1 = d := he.trans hd
    have hqdepth := ih _ (Nat.lt_of_succ_le e.le) Q rfl
    have : IsLocalHom (algebraMap R Q) := Function.Surjective.isLocalHom _
      Ideal.Quotient.mk_surjective
    have := IsRegularLocalRing.isDomain R
    have hx0 : x ≠ 0 := fun e => hx2 (e ▸ Ideal.zero_mem _)
    have hspan : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    have heq : depth (ModuleCat.of R (QuotSMulTop x R)) = depth (ModuleCat.of R Q) :=
      depth_eq_of_linearEquiv (Submodule.quotEquivOfEq _ _ hspan)
    rw [← depth_quotSMulTop_add_one hx (IsSMulRegular.of_ne_zero hx0), heq,
      depth_eq_depth_of_finite_of_isLocalHom (S := Q), hqdepth, ← e, Nat.cast_add, Nat.cast_one]

private theorem flat_of_zero_dim_fiber {R T : Type*} [CommRing R] [CommRing T]
    [IsRegularLocalRing R] [IsRegularLocalRing T] (f : R →+* T) [IsLocalHom f]
    (he : ringKrullDim R = ringKrullDim T)
    (hm : maximalIdeal T ≤ ((maximalIdeal R).map f).radical) : f.Flat := by
  let := f.toAlgebra
  have hneq : (maximalIdeal R).map f ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top (map_maximalIdeal_le f)
  have : Nontrivial (T ⧸ (maximalIdeal R).map f) := Ideal.Quotient.nontrivial_iff.mpr hneq
  have hfib : ringKrullDim (T ⧸ (maximalIdeal R).map f) = 0 := by
    apply ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
    apply Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr
    intro P hP
    have h : maximalIdeal T ≤ P := hm.trans ((Ideal.radical_mono hP.le).trans_eq
      hP.isPrime.radical)
    rw [le_antisymm (le_maximalIdeal hP.isPrime.ne_top) h]
    infer_instance
  apply MathlibExt.RingTheory.MiracleFlatnessMiracleFlatness.miracleFlatness R T
  · rw [depth_eq_rank, ← IsRegularLocalRing.spanFinrank_maximalIdeal]
    simp
  · change ringKrullDim T = ringKrullDim R + ringKrullDim (T ⧸ (maximalIdeal R).map f)
    rw [hfib, he, add_zero]

private theorem flat_iterateFrobenius (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (p n : ℕ) [ExpChar R p] (hp : p ≠ 0) : (iterateFrobenius R p n).Flat := by
  have : IsLocalHom (iterateFrobenius R p n) := by
    constructor
    intro x hx
    rw [iterateFrobenius_def] at hx
    exact (isUnit_pow_iff (pow_ne_zero n hp)).mp hx
  refine flat_of_zero_dim_fiber _ rfl fun x hx => ⟨p ^ n, ?_⟩
  rw [← iterateFrobenius_def]
  exact Ideal.mem_map_of_mem _ hx

private theorem nonzero_functional (R S : Type*) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] [Module.Finite R S] [FaithfulSMul R S] :
    ∃ ψ : S →ₗ[R] R, ψ 1 ≠ 0 := by
  have := Module.finitePresentation_of_finite R S
  let K := FractionRing R
  let L := Localization (Algebra.algebraMapSubmonoid S R⁰)
  let f : S →ₗ[R] L := (IsScalarTower.toAlgHom R S L).toLinearMap
  let g := Algebra.linearMap R K
  have hinj : Function.Injective (Algebra.linearMap K L) :=
    localizationAlgebra_injective K L (FaithfulSMul.algebraMap_injective R S)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  have h1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  obtain ⟨⟨ψ, d⟩, hψ⟩ := IsLocalizedModule.surj R⁰
    (IsLocalizedModule.mapExtendScalars R⁰ f g K) π
  refine ⟨ψ, fun hz => ?_⟩
  have h := LinearMap.congr_fun hψ (f 1)
  have hf : f 1 = 1 := map_one (IsScalarTower.toAlgHom R S L)
  rw [IsLocalizedModule.mapExtendScalars_apply_apply, IsLocalizedModule.map_apply, hf,
    Submonoid.smul_def, LinearMap.smul_apply, h1, hz, map_zero, Algebra.smul_def, mul_one] at h
  exact (IsLocalization.map_units K d).ne_zero h

/-- A functional into a flat `T` sending `1` outside `𝔪 T` gives a retraction of `R → S`. -/
public theorem split_of_flat_target {R S T : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] [Module.Finite R S] [CommRing T]
    (f : R →+* T) (hf : f.Flat) (ψ : S →+ T) (hψ : ∀ r s, ψ (r • s) = f r * ψ s)
    (h1 : ψ 1 ∉ (maximalIdeal R).map f) : ∃ π : S →ₗ[R] R, π 1 = 1 := by
  let := f.toAlgebra
  have : Module.Flat R T := hf
  have := Module.finitePresentation_of_finite R S
  let φ : S →ₗ[R] T := { ψ with map_smul' := fun r s => hψ r s }
  obtain ⟨k, u, v, huv⟩ := Module.Flat.exists_factorization_of_finitePresentation φ
  have hex : ∃ i : Fin k, IsUnit (u 1 i) := by
    by_contra! hall
    apply h1
    change φ 1 ∈ _
    rw [huv, LinearMap.comp_apply, ← (u 1).sum_single, Finsupp.sum, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (show u 1 i ∈ maximalIdeal R from hall i))
  obtain ⟨i, hi⟩ := hex
  obtain ⟨r, hr⟩ := hi.exists_left_inv
  exact ⟨r • (Finsupp.lapply i ∘ₗ u), hr⟩

/-- A regular local ring of characteristic `p` is a direct summand of its finite extensions. -/
public theorem split_charP (R S : Type*) [CommRing R] [IsRegularLocalRing R]
    (p : ℕ) (hp : p.Prime) [CharP R p] [CommRing S] [Algebra R S] [Module.Finite R S]
    [FaithfulSMul R S] : ∃ π : S →ₗ[R] R, π 1 = 1 := by
  have := IsRegularLocalRing.isDomain R
  have : ExpChar R p := .prime hp
  have : ExpChar S p := ExpChar.of_injective_algebraMap' R p
  obtain ⟨ψ, hψ⟩ := nonzero_functional R S
  have hex : ∃ n : ℕ, ψ 1 ∉ maximalIdeal R ^ n := by
    by_contra! h
    have ht : ψ 1 ∈ ⨅ n : ℕ, maximalIdeal R ^ n := Ideal.mem_iInf.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top,
      Ideal.mem_bot] at ht
    exact hψ ht
  obtain ⟨n, hn⟩ := hex
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt n hp.one_lt
  let F := iterateFrobenius R p e
  let G := iterateFrobenius S p e
  apply split_of_flat_target F (flat_iterateFrobenius R p e hp.ne_zero)
    (ψ.toAddMonoidHom.comp G.toAddMonoidHom)
  · intro r s
    change ψ (G (r • s)) = F r * ψ (G s)
    rw [show G (r • s) = F r • G s by
      simp only [F, G, iterateFrobenius_def, Algebra.smul_def, mul_pow, map_pow],
      map_smul, smul_eq_mul]
  · change ψ (G 1) ∉ _
    rw [map_one]
    have hle : (maximalIdeal R).map F ≤ maximalIdeal R ^ n := by
      refine Ideal.map_le_iff_le_comap.mpr fun x hx => Ideal.mem_comap.mpr ?_
      exact Ideal.pow_le_pow_right he.le (Ideal.pow_mem_pow hx _)
    exact fun h => hn (hle h)

end DirectSummandAux.Internal

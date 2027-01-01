/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import MathlibExt.NumberTheory.FrobeniusDensity

/-!
# A prime modulo which a given prime is not a power

Let `p` and `q` be primes and `s ≥ 1`. If `p` is odd, there is a prime `ℓ ≡ 1` modulo `q * p ^ s`
such that `q` is not a `p`-th power modulo `ℓ`. If `p = 2`, there is a prime `ℓ ≡ 1` modulo
`q * 2 ^ (s + 1)` such that `q` is not a fourth power modulo `ℓ` (`exists_auxiliary_prime`).

Let `K` be the cyclotomic field of level `N`, the modulus above, `r = p` or `r = 4`, and `L` the
extension of `K` by the `r`-th roots of `q`. It is not `K`, because `K` is abelian over the rational
numbers and `r > 2`. By the density of primes of degree one, some large prime `ℓ` has fewer than
twice as many of them in `L` as in `K`, and at least one in `K`. Then `ℓ ≡ 1` modulo `N`, and some
prime of `K` over `ℓ` does not split completely in `L`, so `q` is not an `r`-th power modulo `ℓ`.
-/

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

open NumberField Polynomial

private theorem no_radical_in_abelian (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] {r q : ℕ} (hr : 2 < r) (hq : q.Prime) (x : K) :
    x ^ r ≠ (q : K) := by
  intro hx
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let : Algebra K ℂ := ι.toRingHom.toAlgebra
  let : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun a => (ι.commutes a).symm
  let c := Complex.conjAe.restrictScalars ℚ
  let τ := c.restrictNormal K
  have hτ (y : K) : ι (τ y) = starRingEnd ℂ (ι y) := c.restrictNormal_commutes K y
  have hfixed (σ : Gal(K/ℚ)) : σ (x * τ x) = x * τ x := by
    have hcomm : σ (τ x) = τ (σ x) := by
      exact congrArg (fun f : Gal(K/ℚ) => f x) (IsMulCommutative.is_comm.comm σ τ)
    have he : ‖ι (σ x)‖ = ‖ι x‖ := by
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega : r ≠ 0)).mp
      rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, ← map_pow, hx, map_natCast]
    apply ι.injective
    change ι (σ (x * τ x)) = ι (x * τ x)
    rw [map_mul σ, hcomm, map_mul ι, map_mul ι, hτ, hτ, Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, he]
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) _).mpr hfixed
  have he : a ^ r = (q : ℚ) ^ 2 := by
    apply (algebraMap ℚ K).injective
    rw [map_pow, map_pow, map_natCast, ha, mul_pow, ← map_pow, hx, map_natCast, sq]
  let : Fact q.Prime := ⟨hq⟩
  have hv := congrArg (padicValRat q) he
  rw [padicValRat.pow, padicValRat.pow, padicValRat.self hq.one_lt, mul_one] at hv
  have hd : r ∣ 2 := by exact_mod_cast (show (r : ℤ) ∣ ((2 : ℕ) : ℤ) from ⟨_, hv.symm⟩)
  exact hr.not_ge (Nat.le_of_dvd (by decide) hd)

private theorem radical_generator (K L : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] [Field L] [Algebra K L] [NumberField L] [IsGalois K L]
    [Module.Finite K L] {r q : ℕ} (hr : 2 < r) (hq : q.Prime) [NeZero r]
    {ζ : K} (hζ : IsPrimitiveRoot ζ r)
    [IsSplittingField K L (X ^ r - C (q : K))] :
    2 ≤ Nat.card Gal(L/K) ∧ ∃ t : 𝓞 L, t ^ r = ((q : ℤ) : 𝓞 L) ∧
      ∀ σ : Gal(L/K), σ (t : L) = t → σ = 1 := by
  let f : K[X] := X ^ r - C (q : K)
  have hs : (X ^ r - C (q : L)).Splits := by
    have h := IsSplittingField.splits L f
    dsimp only [f] at h
    rwa [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_natCast] at h
  obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by
    rw [degree_X_pow_sub_C (by omega : 0 < r)]; exact_mod_cast NeZero.ne r)
  have ha' : a ^ r = (q : L) := by simpa [sub_eq_zero] using ha
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (NeZero.ne r)] at ha'
    exact hq.ne_zero (Nat.cast_eq_zero.mp ha'.symm)
  constructor
  · by_contra h
    have hcard : Nat.card Gal(L/K) = 1 := by
      have : 0 < Nat.card Gal(L/K) := Nat.card_pos
      omega
    obtain ⟨σ, hσ⟩ := Nat.card_eq_one_iff_exists.mp hcard
    have hfix (τ : Gal(L/K)) : τ a = a := by rw [(hσ τ).trans (hσ 1).symm]; rfl
    obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) a).mpr hfix
    apply no_radical_in_abelian K hr hq b
    apply (algebraMap K L).injective
    rw [map_pow, hb, ha', map_natCast]
  let t : 𝓞 L := ⟨a, IsIntegral.of_pow (by omega : 0 < r)
    (ha'.symm ▸ isIntegral_natCast (R := ℤ) (B := L) q)⟩
  refine ⟨t, ?_, ?_⟩
  · apply RingOfIntegers.coe_injective
    rw [map_pow, Int.cast_natCast, map_natCast]
    exact ha'
  intro σ hσ
  change σ a = a at hσ
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet L f)
  intro y hy
  have hy' : y ^ r = (q : L) := by simpa [f, sub_eq_zero] using (mem_rootSet.mp hy).2
  have hratio : (y / a) ^ r = 1 := by
    rw [div_pow, hy', ← ha', div_self (pow_ne_zero _ ha0)]
  obtain ⟨i, _, hi⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hratio
  change σ y = y
  rw [(div_eq_iff ha0).mp hi.symm, map_mul, map_pow, AlgEquiv.commutes, hσ]

private theorem congruence_of_degree_one {K : Type} [Field K] [NumberField K]
    {N ℓ : ℕ} [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hℓ : ℓ.Prime)
    (hcop : ℓ.Coprime N) (P : Ideal (𝓞 K)) [P.IsPrime]
    (hcard : Nat.card (𝓞 K ⧸ P) = ℓ) : N ∣ ℓ - 1 := by
  have hnorm : Ideal.absNorm P = ℓ := by rw [Ideal.absNorm_apply]; exact hcard
  have hζ' := hζ.toInteger_isPrimitiveRoot.idealQuotient_mk (I := P)
    (by rw [hnorm]; exact hℓ.ne_one) (by rwa [hnorm])
  have hne : P ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (by rw [hnorm]; exact hℓ.ne_zero)
  let : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hne
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hℓ.ne_zero)
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  apply hζ'.dvd_of_pow_eq_one
  rw [← hcard, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one _ (hζ'.ne_zero (NeZero.ne N))

open Filter Topology Asymptotics FrobeniusDensity

private theorem sparse_prime (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    (b : ℕ) : ∃ ℓ > b, ℓ.Prime ∧ degOneCount L ℓ < 2 * degOneCount K ℓ := by
  by_contra! h
  let T := Finset.range (b + 1)
  let term (c : ℕ → ℕ) (s : ℝ) (n : ℕ) :=
    (if n ∈ T then 0 else (c n : ℝ)) * (n : ℝ) ^ (-s)
  have hK := degOneSum_add_log_isBigO K T
  obtain ⟨B, hB⟩ := isBigO_iff.mp ((hK.add hK).sub (degOneSum_add_log_isBigO L T))
  have hs : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun s hs => sub_pos.mpr hs⟩
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1 : ℝ))
      ((tendsto_id (α := ℝ) (x := 𝓝 1)).sub_const 1))
  obtain ⟨s, hs1, hc, hlog⟩ := (eventually_mem_nhdsWithin.and
    (hB.and ((Real.tendsto_log_nhdsGT_zero.comp hs).eventually (eventually_lt_atBot (-B))))).exists
  change 1 < s at hs1
  change Real.log (s - 1) < -B at hlog
  have hsum : Summable (term (degOneCount K) s) := summable_degOne_term K T hs1
  have hle : (∑' n, term (degOneCount K) s n) + (∑' n, term (degOneCount K) s n) ≤
      ∑' n, term (degOneCount L) s n := by
    rw [← hsum.tsum_add hsum]
    apply (hsum.add hsum).tsum_le_tsum _ (summable_degOne_term L T hs1)
    intro n
    dsimp only [term]
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases hn : n ∈ T
    · simp [hn]
    simp only [ite_eq_right hn, ← Nat.cast_add]
    by_cases hp : n.Prime
    · exact_mod_cast (show degOneCount K n + degOneCount K n ≤ degOneCount L n by
        rw [← two_mul]; exact h n (by simpa [T] using hn) hp)
    simp [degOneCount_of_not_prime _ hp]
  simp only [Real.norm_eq_abs, abs_one, mul_one] at hc
  dsimp only [term] at hle
  linarith only [(abs_le.mp hc).1, hle, hlog]

private theorem pow_lift_unique {A B : Type} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] {x y : A} {r : ℕ} (hpow : x ^ r = y ^ r)
    (π : A →+* B) (hr : (r : B) ≠ 0) (hy : π y ≠ 0) (hxy : π x = π y) : x = y := by
  have hfac := geom_sum₂_mul x y r
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp (hfac.trans (sub_eq_zero.mpr hpow))).resolve_left ?_
  intro hzero
  apply mul_ne_zero hr (pow_ne_zero (r - 1) hy)
  simpa only [map_sum, map_mul, map_pow, hxy, geom_sum₂_self, map_zero] using congrArg π hzero

private theorem prime_field_value {A : Type} [CommRing A] [IsDomain A]
    {ℓ r q : ℕ} [CharP A ℓ] (hp : ℓ.Prime) (hd : r ∣ ℓ - 1)
    (htest : (q : ZMod ℓ) ^ ((ℓ - 1) / r) = 1) {y : A} (hy : y ^ r = (q : A)) :
    ∃ n : ℕ, y = (n : A) := by
  let : Fact ℓ.Prime := ⟨hp⟩
  let j := ZMod.castHom (dvd_refl ℓ) A
  have he : y ^ (ℓ - 1) = 1 := by
    have h := congrArg j htest
    rw [map_one, map_pow, map_natCast, ← hy, ← pow_mul, Nat.mul_div_cancel' hd] at h
    exact h
  let : NeZero (ℓ - 1) := ⟨by have := hp.one_lt; omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod ℓ)ˣ)
  have hroot := (IsPrimitiveRoot.orderOf (g : ZMod ℓ)).map_of_injective j.injective
  rw [orderOf_units, hg, Nat.card_eq_fintype_card, ZMod.card_units] at hroot
  obtain ⟨i, _, hi⟩ := hroot.eq_pow_of_pow_eq_one he
  refine ⟨((g : ZMod ℓ) ^ i).val, ?_⟩
  rw [← hi, ← map_pow, ZMod.castHom_apply, ZMod.cast_eq_val]

open Ideal
open scoped Pointwise

private theorem trivial_stabilizer {K L : Type} [Field K]
    [Field L] [Algebra K L]
    {ℓ r q : ℕ} (hp : ℓ.Prime) (hd : r ∣ ℓ - 1) (hqr : ¬ ℓ ∣ q) (hr : 0 < r)
    (htest : (q : ZMod ℓ) ^ ((ℓ - 1) / r) = 1)
    (t : 𝓞 L) (ht : t ^ r = (q : 𝓞 L)) (hgen : ∀ σ : Gal(L/K), σ (t : L) = t → σ = 1)
    (J : Ideal (𝓞 L)) [J.IsPrime] [J.LiesOver (ratPrimeIdeal ℓ)] :
    Nat.card (MulAction.stabilizer Gal(L/K) J) = 1 := by
  have : CharP (𝓞 L ⧸ J) ℓ := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    have hmem : (ℓ : ℤ) ∈ J.under ℤ := by
      rw [← J.over_def (ratPrimeIdeal ℓ)]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hcast : (ℓ : 𝓞 L) ∈ J := by simpa using (Ideal.mem_under ℤ J).mp hmem
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hcast
  let π := Ideal.Quotient.mk J
  have ht' : π t ^ r = (q : 𝓞 L ⧸ J) := by rw [← map_pow, ht, map_natCast]
  obtain ⟨n, hn⟩ := prime_field_value hp hd htest ht'
  have hne : π t ≠ 0 := by
    intro hz
    rw [hz, zero_pow hr.ne'] at ht'
    exact hqr ((CharP.cast_eq_zero_iff _ ℓ _).mp ht'.symm)
  have hr' : (r : 𝓞 L ⧸ J) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ ℓ]
    exact Nat.not_dvd_of_pos_of_lt hr ((Nat.le_of_dvd (by have := hp.one_lt; omega) hd).trans_lt
      (Nat.sub_lt hp.pos (by decide)))
  refine Nat.card_eq_one_iff_exists.mpr ⟨1, fun σ => Subtype.ext (hgen σ.val ?_)⟩
  let f := MulSemiringAction.toRingHom Gal(L/K) (𝓞 L) σ.val
  have hf : f t ^ r = t ^ r := by rw [← map_pow, ht, map_natCast]
  have hmem : t - (n : 𝓞 L) ∈ J := Ideal.Quotient.eq.mp (by rw [map_natCast]; exact hn)
  have hσ : f (t - (n : 𝓞 L)) ∈ J := by
    have h := J.smul_mem_pointwise_smul σ.val _ hmem
    rwa [MulAction.mem_stabilizer_iff.mp σ.property] at h
  rw [map_sub, map_natCast] at hσ
  have heq := pow_lift_unique hf π hr' hne
    ((Ideal.Quotient.eq.mpr hσ).trans (Ideal.Quotient.eq.mpr hmem).symm)
  exact congrArg (algebraMap (𝓞 L) L) heq

private theorem sparse_fiber {A B : Type} [Finite B] (f : B → A) (S : Set A)
    (h : Nat.card B < 2 * S.ncard) :
    ∃ x ∈ S, ∀ y z : B, f y = x → f z = x → y = z := by
  classical
  by_contra! hbad
  have hex (x : S) : ∃ u : Fin 2 → B, Function.Injective u ∧ ∀ i, f (u i) = x := by
    obtain ⟨y, z, hy, hz, hne⟩ := hbad x x.property
    refine ⟨fun i => if i = 0 then y else z, ?_, fun i => by dsimp; split <;> assumption⟩
    intro i j heq
    dsimp only at heq
    split_ifs at heq with hi hj hj
    · exact hi.trans hj.symm
    · exact (hne heq).elim
    · exact (hne heq.symm).elim
    · omega
  choose u hu hfu using hex
  have hinj : Function.Injective (fun p : Fin 2 × S => u p.2 p.1) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ (he : u x i = u y j)
    have he' : x = y := Subtype.ext ((hfu x i).symm.trans ((congrArg f he).trans (hfu y j)))
    subst y
    rw [hu x he]
  have he := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq] at he
  exact h.not_ge he

private theorem sparse_place (K L : Type) [Field K] [Field L] [NumberField L]
    [Algebra K L] {ℓ : ℕ} (hp : ℓ.Prime) (h : degOneCount L ℓ < 2 * degOneCount K ℓ) :
    ∃ P ∈ (ratPrimeIdeal ℓ).primesOver (𝓞 K), Nat.card (𝓞 K ⧸ P) = ℓ ∧
      ∀ Q ∈ P.primesOver (𝓞 L), ∀ J ∈ P.primesOver (𝓞 L),
        Nat.card (𝓞 L ⧸ Q) = ℓ → Nat.card (𝓞 L ⧸ J) = ℓ → Q = J := by
  let T := {Q ∈ (ratPrimeIdeal ℓ).primesOver (𝓞 L) | Nat.card (𝓞 L ⧸ Q) = ℓ}
  have hfin : T.Finite := (Algebra.QuasiFinite.finite_primesOver _).subset
    (show T ⊆ (ratPrimeIdeal ℓ).primesOver (𝓞 L) from fun _ hx => hx.1)
  let : Finite T := hfin.to_subtype
  rw [degOneCount_of_prime L hp, degOneCount_of_prime K hp, ← Nat.card_coe_set_eq] at h
  obtain ⟨P, ⟨hP, hc⟩, hu⟩ := sparse_fiber (fun Q : T => Q.val.under (𝓞 K)) _ h
  refine ⟨P, hP, hc, ?_⟩
  have : P.LiesOver (ratPrimeIdeal ℓ) := hP.2
  intro Q hQ J hJ hQc hJc
  have : Q.LiesOver P := hQ.2
  have : J.LiesOver P := hJ.2
  exact congrArg Subtype.val (hu ⟨Q, ⟨hQ.1, LiesOver.trans Q P _⟩, hQc⟩
    ⟨J, ⟨hJ.1, LiesOver.trans J P _⟩, hJc⟩ (Q.over_def P).symm (J.over_def P).symm)

private theorem exists_prime_nonpower (N r q : ℕ) [NeZero N] (hr : 2 < r)
    (hrN : r ∣ N) (hq : q.Prime) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≡ 1 [MOD N] ∧ (q : ZMod ℓ) ^ ((ℓ - 1) / r) ≠ 1 := by
  classical
  let : NeZero (N : ℚ) := ⟨by exact_mod_cast NeZero.ne N⟩
  let : NeZero r := ⟨by omega⟩
  let K := CyclotomicField N ℚ
  let : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  let : NumberField K := IsCyclotomicExtension.numberField {N} ℚ K
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {N} ℚ K
  let ζ := IsCyclotomicExtension.zeta N ℚ K
  have hζ : IsPrimitiveRoot ζ N := IsCyclotomicExtension.zeta_spec N ℚ K
  have hz := hζ.pow (NeZero.pos N) (Nat.div_mul_cancel hrN).symm
  let f : K[X] := X ^ r - C (q : K)
  let L := SplittingField f
  let : Module.Finite K L := IsSplittingField.finiteDimensional L f
  let : NumberField L := NumberField.of_module_finite K L
  have : IsGalois K L := IsGalois.of_separable_splitting_field (p := f)
    (separable_X_pow_sub_C _ (by exact_mod_cast NeZero.ne r) (by exact_mod_cast hq.ne_zero))
  obtain ⟨hdeg, t, ht, hgen⟩ := radical_generator K L hr hq hz
  obtain ⟨ℓ, hbig, hp, hs⟩ := sparse_prime K L (N + q)
  obtain ⟨P, hP, hc, huniq⟩ := sparse_place K L hp hs
  have : P.IsPrime := hP.1
  have : P.LiesOver (ratPrimeIdeal ℓ) := hP.2
  have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos N)
    (show N < ℓ by omega))
  have hN := congruence_of_degree_one hζ hp hcop P hc
  refine ⟨ℓ, hp, ((Nat.modEq_iff_dvd' hp.one_le).mpr hN).symm, ?_⟩
  intro htest
  have hP0 : P ≠ ⊥ := absNorm_eq_zero_iff.not.mp (by
    rw [absNorm_apply, Submodule.cardQuot_apply, hc]; exact hp.ne_zero)
  let : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  have hfull (J : Ideal (𝓞 L)) (hJ : J ∈ P.primesOver (𝓞 L)) :
      (P.primesOver (𝓞 L)).ncard = Nat.card Gal(L/K) ∧ Nat.card (𝓞 L ⧸ J) = ℓ := by
    have : J.IsPrime := hJ.1
    have : J.LiesOver P := hJ.2
    have : J.LiesOver (ratPrimeIdeal ℓ) := LiesOver.trans J P _
    let : J.IsMaximal := Ideal.IsPrime.isMaximal inferInstance (ne_bot_of_liesOver_of_ne_bot hP0 J)
    have ht' : t ^ r = (q : 𝓞 L) := by simpa using ht
    have hst := trivial_stabilizer (K := K) hp (hrN.trans hN)
      (Nat.not_dvd_of_pos_of_lt hq.pos (by omega)) (by omega) htest t ht' hgen J
    rw [card_stabilizer_eq_card_inertia_mul_finrank P J] at hst
    constructor
    · simpa only [mul_assoc, hst, mul_one] using
        ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(L/K)) P J
    · have hd : J.inertiaDeg (𝓞 K) = 1 := Nat.dvd_one.mp
        (hst ▸ dvd_mul_left (J.inertiaDeg (𝓞 K)) (Nat.card (J.inertia Gal(L/K))))
      have hquot := cardQuot_pow_inertiaDeg P J
      rw [hd, pow_one, Submodule.cardQuot_apply, Submodule.cardQuot_apply, hc] at hquot
      exact hquot.symm
  obtain ⟨J⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L)))
  have htwo : 1 < (P.primesOver (𝓞 L)).ncard := (hfull J.val J.property).1.symm ▸ hdeg
  obtain ⟨U, W, hU, hW, hne⟩ := (Set.one_lt_ncard_iff
    (Algebra.QuasiFinite.finite_primesOver P)).mp htwo
  exact hne (huniq U hU W hW (hfull U hU).2 (hfull W hW).2)

-- Modulo `ℓ`, `q` is not a `p`-th power, or not a fourth power when `p = 2`.
public theorem exists_auxiliary_prime (p s q : ℕ) (hp : p.Prime) (hs : 0 < s) (hq : q.Prime) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≡ 1 [MOD q * p ^ (s + if p = 2 then 1 else 0)] ∧
      (q : ZMod ℓ) ^ ((ℓ - 1) / p ^ (1 + if p = 2 then 1 else 0)) ≠ 1 := by
  have hpos : 0 < p := hp.pos
  have hqpos : 0 < q := hq.pos
  let : NeZero (q * p ^ (s + if p = 2 then 1 else 0)) := ⟨by positivity⟩
  refine exists_prime_nonpower _ _ q ?_ ?_ hq
  · by_cases h : p = 2
    · subst p; decide
    · simpa [h] using (show 2 < p by have := hp.two_le; omega)
  exact (Nat.pow_dvd_pow _ (Nat.add_le_add_right hs _)).trans (dvd_mul_left _ _)

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

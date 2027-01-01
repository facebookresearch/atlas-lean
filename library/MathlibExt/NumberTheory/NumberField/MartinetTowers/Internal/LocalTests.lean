/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Tactic.LinearCombination

public import MathlibExt.NumberTheory.NumberField.MartinetTowers.Internal.NormCriterion
public import MathlibExt.NumberTheory.NumberField.MartinetTowers.Internal.QuadraticLayer
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Data.ZMod.Basic

/-!
# Local tests for square classes

Internal module for `MathlibExt.NumberTheory.NumberField.MartinetTotallyRealTowers`. For a
Galois extension `L / K` of totally real number fields with `[K : ℚ] ≤ 8`, unramified at every
finite prime, `localTests` sorts finitely many Galois-stable square classes of `L`, multiplied by
square classes of `K`, into at most `2 ^ (n + 8)` boxes such that the ratio of two members of a
box satisfies `UnramifiedRadicand`.
-/

public section

namespace MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal

open NumberField IsDedekindDomain Finset
open scoped NumberField ComplexOrder Pointwise

noncomputable section

namespace Places

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

private theorem orbit [IsGalois K L] (f g : L →+* ℂ)
    (h : f.comp (algebraMap K L) = g.comp (algebraMap K L)) :
    ∃ a : L ≃ₐ[K] L, ∀ z, f (a z) = g z := by
  letI : Algebra L ℂ := f.toAlgebra
  letI : Algebra K ℂ := (f.comp (algebraMap K L)).toAlgebra
  letI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq' rfl
  let m : L →ₐ[K] ℂ := { g with commutes' := fun z => DFunLike.congr_fun h.symm z }
  obtain ⟨a, ha⟩ := (Normal.algHomEquivAut K ℂ L).symm.surjective m
  rw [Normal.algHomEquivAut_symm_apply] at ha
  exact ⟨a, fun z => DFunLike.congr_fun ha z⟩

open Classical in
private def signs (K : Type) [Field K] [Algebra K L] (x : L) (k : K →+* ℂ) :=
  decide (∃ f : L →+* ℂ, f.comp (algebraMap K L) = k ∧ 0 < f x)

private theorem sign_iff [IsGalois K L] [IsTotallyReal L] (x : L)
    (hx : ∀ a : L ≃ₐ[K] L, ∃ y, a x = x * y ^ 2) (f : L →+* ℂ) :
    signs K x (f.comp (algebraMap K L)) ↔ 0 < f x := by
  classical
  unfold signs
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨a, ha⟩ := orbit f g hg.symm
    obtain ⟨y, hy⟩ := hx a
    let e := IsTotallyReal.complexEmbedding_isReal f
    rw [← ha, hy, map_mul, map_pow, ← e.coe_embedding_apply x, ← e.coe_embedding_apply y] at h
    have hp : 0 < e.embedding x * (e.embedding y) ^ 2 := by exact_mod_cast h
    rw [← e.coe_embedding_apply]
    exact_mod_cast pos_of_mul_pos_left hp (sq_nonneg _)
  · exact fun h => ⟨f, rfl, h⟩

private theorem sign_test [IsGalois K L] [IsTotallyReal L] (x y : L)
    (hx : ∀ a : L ≃ₐ[K] L, ∃ z, a x = x * z ^ 2)
    (hy : ∀ a : L ≃ₐ[K] L, ∃ z, a y = y * z ^ 2)
    (h : signs K x = signs K y) (f : L →+* ℂ) : 0 ≤ f (x / y) := by
  have he := sign_iff x hx f
  rw [h, sign_iff y hy f] at he
  let e := IsTotallyReal.complexEmbedding_isReal f
  rw [← e.coe_embedding_apply y, ← e.coe_embedding_apply x] at he
  have hh : 0 < e.embedding y ↔ 0 < e.embedding x := by exact_mod_cast he
  rw [← e.coe_embedding_apply, map_div₀]
  suffices 0 ≤ e.embedding x / e.embedding y by exact_mod_cast this
  by_cases h' : 0 < e.embedding y
  · exact div_nonneg (hh.mp h').le h'.le
  · exact div_nonneg_of_nonpos (le_of_not_gt (mt hh.mpr h')) (le_of_not_gt h')

open Classical in
private theorem count [IsTotallyReal K] :
    Fintype.card ((K →+* ℂ) → Bool) = 2 ^ (Units.rank K + 1) := by
  rw [Fintype.card_fun, Fintype.card_bool, Embeddings.card, Units.rank,
    Nat.sub_add_cancel (Fintype.card_pos (α := InfinitePlace K)),
    IsTotallyReal.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]

private abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
private theorem bad (x : Kˣ) : {Q : Place K | Q.valuation K (x : K) ≠ 1}.Finite := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (𝓞 K) (x : K)
  have ha : a ≠ 0 := by intro e; rw [e, map_zero, zero_div] at h; exact x.ne_zero h.symm
  have ff (c : 𝓞 K) (hn : c ≠ 0) : {Q : Place K | c ∈ Q.asIdeal}.Finite := by
    simpa only [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] using
      Ideal.finite_factors (I := Ideal.span {c}) (by simpa using hn)
  refine ((ff a ha).union (ff b (nonZeroDivisors.ne_zero hb))).subset ?_
  intro P hp
  by_contra hn
  change ¬ (a ∈ P.asIdeal ∨ b ∈ P.asIdeal) at hn
  apply hp
  rw [← h, map_div₀, P.valuation_eq_one_iff_notMem.mpr (not_or.mp hn).1,
    P.valuation_eq_one_iff_notMem.mpr (not_or.mp hn).2, div_one]

private theorem support {I : Type} [Finite I] (x : I → Lˣ) :
    ∃ S : Finset (Place K), ∀ i, ∀ Q : Place L,
      Q.under (𝓞 K) ∉ S → Q.valuation L (x i : L) = 1 := by
  classical
  let T := ⋃ i, {Q : Place L | Q.valuation L (x i : L) ≠ 1}
  have ht : T.Finite := Set.finite_iUnion (fun i => bad (x i))
  refine ⟨(ht.image (HeightOneSpectrum.under (𝓞 K))).toFinset, ?_⟩
  intro i Q hn
  by_contra he
  exact hn (Set.Finite.mem_toFinset _ |>.mpr ⟨Q, Set.mem_iUnion.mpr ⟨i, he⟩, rfl⟩)

private theorem below (Q : Place L) (z : K) (h : (Q.under (𝓞 K)).valuation K z = 1) :
    Q.valuation L (algebraMap K L z) = 1 := by
  let P := Q.under (𝓞 K)
  obtain ⟨a, b, he⟩ := P.exists_primeCompl_mul_eq_of_integer z h.le
  have hb : b.val ∉ P.asIdeal := b.prop
  have ha : a ∉ P.asIdeal := by
    rw [← P.valuation_eq_one_iff_notMem (K := K), ← he, map_mul, h,
      P.valuation_eq_one_iff_notMem.mpr hb, one_mul]
  have e (a : 𝓞 K) (ha : a ∉ P.asIdeal) :
      Q.valuation L (algebraMap K L (algebraMap (𝓞 K) K a)) = 1 :=
    (Q.valuation_eq_one_iff_notMem (r := algebraMap (𝓞 K) (𝓞 L) a)).mpr ha
  have hh := e a ha
  rw [← he, map_mul, map_mul, e b.val hb, mul_one] at hh
  exact hh

private theorem odd_model (P : Place K) (h2 : (2 : 𝓞 K) ∉ P.asIdeal) (z : K)
    (h : ∃ u : K, P.valuation K (z * u ^ 2) = 1) :
    ∃ (b c : 𝓞 K) (u : K), (b ^ 2 + 4 * c) ∉ P.asIdeal ∧
      ((b ^ 2 + 4 * c : 𝓞 K) : K) = z * u ^ 2 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨a, d, hd⟩ := P.exists_primeCompl_mul_eq_of_integer (z * u ^ 2) hu.le
  have hd' : d.val ∉ P.asIdeal := d.prop
  have ha : a ∉ P.asIdeal := by
    rw [← P.valuation_eq_one_iff_notMem (K := K), ← hd, map_mul, hu,
      P.valuation_eq_one_iff_notMem.mpr hd', one_mul]
  refine ⟨0, a * d.val, 2 * u * (d.val : K), ?_, ?_⟩
  · have h4 := P.isPrime.mul_notMem h2 h2
    norm_num at h4
    simpa using P.isPrime.mul_notMem h4 (P.isPrime.mul_notMem ha hd')
  · change algebraMap (𝓞 K) K _ = _
    rw [zero_pow (by decide), zero_add, map_mul, map_ofNat, map_mul, ← hd]
    change (4 : K) * (z * u ^ 2 * (d.val : K) * (d.val : K)) = _
    ring

private theorem conjugate_unit [IsGalois K L] (P Q : Place L)
    (h : P.under (𝓞 K) = Q.under (𝓞 K)) :
    ∃ g : L ≃ₐ[K] L, ∀ z : L, P.valuation L z = 1 → Q.valuation L (g z) = 1 := by
  have _ : P.asIdeal.LiesOver (P.under (𝓞 K)).asIdeal := (Ideal.liesOver_iff _ _).mpr rfl
  have _ : Q.asIdeal.LiesOver (P.under (𝓞 K)).asIdeal := (Ideal.liesOver_iff _ _).mpr
    (congrArg HeightOneSpectrum.asIdeal h)
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (P.under (𝓞 K)).asIdeal
    P.asIdeal Q.asIdeal (L ≃ₐ[K] L)
  have e (a : 𝓞 L) (ha : a ∉ P.asIdeal) : Q.valuation L (g (algebraMap (𝓞 L) L a)) = 1 := by
    change Q.valuation L (algebraMap (𝓞 L) L (g • a)) = 1
    rw [Q.valuation_eq_one_iff_notMem, ← hg, Ideal.smul_mem_pointwise_smul_iff]
    exact ha
  refine ⟨g, ?_⟩
  intro z hz
  obtain ⟨a, d, hd⟩ := P.exists_primeCompl_mul_eq_of_integer z hz.le
  have hd' : d.val ∉ P.asIdeal := d.prop
  have ha : a ∉ P.asIdeal := by
    rw [← P.valuation_eq_one_iff_notMem (K := L), ← hd, map_mul, hz,
      P.valuation_eq_one_iff_notMem.mpr hd', one_mul]
  have hh := e _ ha
  rw [← hd, map_mul, map_mul, e _ hd', mul_one] at hh
  exact hh

private def parity (P : Place L) (x : Lˣ) : Fin 2 :=
  ⟨((P.valuationOfNeZero x).toAdd % 2).toNat, by omega⟩

private theorem unit_ratio (P : Place L) (x y : Lˣ) (h : parity P x = parity P y) :
    ∃ u : L, P.valuation L ((x : L) / y * u ^ 2) = 1 := by
  have hh := congrArg Fin.val h
  simp only [parity] at hh
  let a := (P.valuationOfNeZero x).toAdd
  let b := (P.valuationOfNeZero y).toAdd
  obtain ⟨u, hu⟩ := P.valuation_surjective L (WithZero.exp ((b - a) / 2))
  refine ⟨u, ?_⟩
  have h1 : P.valuation L (x : L) = WithZero.exp a := (P.valuationOfNeZero_eq x).symm
  have h2 : P.valuation L (y : L) = WithZero.exp b := (P.valuationOfNeZero_eq y).symm
  rw [map_mul, map_div₀, map_pow, hu, h1, h2, ← WithZero.exp_sub, sq,
    ← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_zero]
  congr 1
  unfold a b; omega

private def Invar (K : Type) [Field K] [Algebra K L] (x : Lˣ) :=
  ∀ g : L ≃ₐ[K] L, ∃ z : L, g (x : L) = (x : L) * z ^ 2

private def Support (S : Finset (Place K)) (x : Lˣ) :=
  ∀ Q : Place L, Q.under (𝓞 K) ∉ S → Q.valuation L (x : L) = 1

private def Normalized (x : L) := ∀ Q : Place L, ∃ u : L, Q.valuation L (x * u ^ 2) = 1

private theorem parities [IsGalois K L] {I : Type} (x : I → Lˣ) (S : Finset (Place K))
    (hx : ∀ i, Invar K (x i)) (hs : ∀ i, Support S (x i)) :
    ∃ f : I → (S → Fin 2), ∀ i j, f i = f j → Normalized ((x i : L) / x j) := by
  classical
  let test (i : I) (p : S) := if h : ∃ Q : Place L, Q.under (𝓞 K) = p.val then
    parity h.choose (x i) else 0
  refine ⟨test, ?_⟩
  intro i j he Q
  by_cases h : Q.under (𝓞 K) ∈ S
  · let p : S := ⟨Q.under (𝓞 K), h⟩
    have hp : ∃ R : Place L, R.under (𝓞 K) = p.val := ⟨Q, rfl⟩
    have hh := congrFun he p
    simp only [test, dite_eq_left hp] at hh
    obtain ⟨u, hu⟩ := unit_ratio _ _ _ hh
    obtain ⟨g, hg⟩ := conjugate_unit (K := K) hp.choose Q hp.choose_spec
    obtain ⟨a, ha⟩ := hx i g
    obtain ⟨b, hb⟩ := hx j g
    refine ⟨a / b * g u, ?_⟩
    have e := hg _ hu
    rw [map_mul, map_div₀, map_pow, ha, hb, mul_div_mul_comm, ← div_pow, mul_assoc, ← mul_pow] at e
    exact e
  · exact ⟨1, by rw [one_pow, mul_one, map_div₀, hs i Q h, hs j Q h, div_one]⟩

end Places

namespace Dyad

open NumberField IsDedekindDomain Finset
open scoped NumberField Pointwise
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
private abbrev V (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
private def UnitAtTwo (a : 𝓞 L) := ∀ Q : V L, 2 ∈ Q.asIdeal → a ∉ Q.asIdeal
private def EvenEverywhere (x : L) := ∀ Q : V L, ∃ u, Q.valuation L (x * u ^ 2) = 1

private theorem avoid (r : 𝓞 K →+* 𝓞 L) (p : V L → V K)
    (hr : ∀ Q : V L, ∀ c : 𝓞 K, r c ∈ Q.asIdeal ↔ c ∈ (p Q).asIdeal)
    (good : 𝓞 L → Prop) (hz : good 0)
    (ha : ∀ a b, good a → good b → ∀ c : 𝓞 K,
      ∃ u, good u ∧ ∀ Q : V L, 2 ∈ Q.asIdeal →
        (u ∈ Q.asIdeal ↔ a + r c ^ 2 * b ∈ Q.asIdeal))
    (ho : ∀ a, good a → ∀ Q R : V L, 2 ∈ Q.asIdeal → 2 ∈ R.asIdeal →
      p Q = p R → a ∈ Q.asIdeal → a ∈ R.asIdeal)
    (hex : ∀ Q : V L, 2 ∈ Q.asIdeal → ∃ a, good a ∧ a ∉ Q.asIdeal) :
    ∃ a, good a ∧ UnitAtTwo a := by
  classical
  have hf : {Q : V L | 2 ∈ Q.asIdeal}.Finite := by
    simpa only [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] using
      Ideal.finite_factors (I := Ideal.span {(2 : 𝓞 L)}) (by simp)
  suffices ∀ S : Finset (V L), (∀ Q ∈ S, 2 ∈ Q.asIdeal) →
      ∃ a, good a ∧ ∀ Q ∈ S, a ∉ Q.asIdeal by
    obtain ⟨a, h, h'⟩ := this hf.toFinset (fun Q hQ => hf.mem_toFinset.mp hQ)
    exact ⟨a, h, fun Q hQ => h' Q (hf.mem_toFinset.mpr hQ)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨0, hz, by simp⟩
  | @insert P S hn ih =>
    intro hs
    have hP := hs P (mem_insert_self _ _)
    have hs' (Q) (hQ : Q ∈ S) := hs Q (mem_insert_of_mem hQ)
    obtain ⟨a, ga, ua⟩ := ih hs'
    by_cases hp : a ∈ P.asIdeal
    · have ex (Q : V L) (hQ : Q ∈ S) : ∃ c : 𝓞 K, c ∈ (p Q).asIdeal ∧ c ∉ (p P).asIdeal := by
        by_contra! he
        have eq := (p Q).isMaximal.eq_of_le (p P).isPrime.ne_top (fun c hc => he c hc)
        exact ua Q hQ (ho a ga P Q hP (hs' Q hQ) (HeightOneSpectrum.ext eq.symm) hp)
      choose! f hfm hfn using ex
      let c := ∏ Q ∈ S, f Q
      have cp : r c ∉ P.asIdeal := by
        rw [hr, show c = _ from rfl, Ideal.IsPrime.prod_mem_iff]
        exact fun ⟨Q, hQ, he⟩ => hfn Q hQ he
      obtain ⟨b, gb, ub⟩ := hex P hP
      obtain ⟨u, gu, hu⟩ := ha a b ga gb c
      refine ⟨u, gu, fun Q hQ => ?_⟩
      rw [hu Q (hs Q hQ)]
      rcases mem_insert.mp hQ with rfl | hm
      · rw [Q.asIdeal.add_mem_iff_right hp, sq]
        exact Q.isPrime.mul_notMem (Q.isPrime.mul_notMem cp cp) ub
      · have cq : r c ∈ Q.asIdeal := (hr Q c).mpr (Ideal.IsPrime.prod_mem_iff.mpr ⟨Q, hm, hfm Q hm⟩)
        rw [Q.asIdeal.add_mem_iff_left (Q.asIdeal.mul_mem_right _ (Q.asIdeal.pow_mem_of_mem cq 2
            (by decide)))]
        exact ua Q hm
    · exact ⟨a, ga, by simpa [hp] using ua⟩

private theorem integral_sandwich (x t u : L) (a b : 𝓞 L) (ha : (a : L) = x * t ^ 2)
    (hb : (b : L) = x * u ^ 2) : ∃ d : 𝓞 L, (d : L) = x * t * u := by
  apply IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (n := 2) (by decide)
  rw [show (x * t * u) ^ 2 = (a : L) * b by rw [ha, hb]; ring]
  exact isIntegral_algebraMap (x := a * b)

private theorem normalize (x : L) (hx : EvenEverywhere x) :
    ∃ (a : 𝓞 L) (t : L), UnitAtTwo a ∧ (a : L) = x * t ^ 2 := by
  let good := fun a : 𝓞 L => ∃ t : L, (a : L) = x * t ^ 2
  suffices ∃ a, good a ∧ UnitAtTwo a by
    obtain ⟨a, ⟨t, ht⟩, h⟩ := this; exact ⟨a, t, h, ht⟩
  apply avoid (RingHom.id (𝓞 L)) id (fun _ _ => Iff.rfl) good ⟨0, by simp⟩
  · rintro a b ⟨t, ht⟩ ⟨u, hu⟩ c
    obtain ⟨d, hd⟩ := integral_sandwich x t u a b ht hu
    refine ⟨a + c ^ 2 * b + 2 * (c * d), ⟨t + c * u, ?_⟩, ?_⟩
    · change (a : L) + (c : L) ^ 2 * b + 2 * ((c : L) * d) = _
      rw [hd, ht, hu]; ring
    · intro Q hQ
      exact Q.asIdeal.add_mem_iff_left (Q.asIdeal.mul_mem_right _ hQ)
  · intro a _ Q R _ _ e h; exact (show Q = R from e) ▸ h
  · intro Q _
    obtain ⟨u, hu⟩ := hx Q
    obtain ⟨a, d, hd⟩ := Q.exists_primeCompl_mul_eq_of_integer (x * u ^ 2) hu.le
    have hd' : d.val ∉ Q.asIdeal := d.prop
    have ha : a ∉ Q.asIdeal := by
      rw [← Q.valuation_eq_one_iff_notMem (K := L), ← hd, map_mul, hu,
        Q.valuation_eq_one_iff_notMem.mpr hd', one_mul]
    refine ⟨a * d.val, ⟨u * (d.val : L), ?_⟩, Q.isPrime.mul_notMem ha hd'⟩
    change algebraMap (𝓞 L) L (a * d.val) = _
    rw [map_mul, ← hd]; change x * u ^ 2 * (d.val : L) * (d.val : L) = _; ring

private theorem indep [IsGalois K L] (P : V L) [Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal]
    (c : (L ≃ₐ[K] L) → 𝓞 L) (hc : c 1 ∉ P.asIdeal) :
    ∃ b : 𝓞 L, ∑ g, c g * (g • b) ∉ P.asIdeal := by
  classical
  let G := L ≃ₐ[K] L
  let p := P.under (𝓞 K)
  have _ : P.asIdeal.LiesOver p.asIdeal := (Ideal.liesOver_iff _ _).mpr rfl
  have hi : P.asIdeal.inertia G = ⊥ := by
    apply Subgroup.eq_bot_of_card_eq
    rw [Ideal.card_inertia_eq_ramificationIdxIn p.asIdeal P.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx _ P.asIdeal G, Ideal.ramificationIdx_eq_one]
  let q := Ideal.Quotient.mk P.asIdeal
  let r (g : G) := (q.comp (MulSemiringAction.toRingAut G (𝓞 L) g).toRingHom).toMonoidHom
  have inj : Function.Injective r := by
    intro g h he
    have hm : g * h⁻¹ ∈ P.asIdeal.inertia G := by
      apply Ideal.mem_inertia.mpr
      intro x
      rw [mul_smul]
      have e : q (g • h⁻¹ • x) = q (h • h⁻¹ • x) := DFunLike.congr_fun he (h⁻¹ • x)
      rw [smul_inv_smul] at e
      exact Ideal.Quotient.eq.mp e
    rwa [hi, Subgroup.mem_bot, mul_inv_eq_one] at hm
  have hli := LinearIndependent.comp (linearIndependent_monoidHom (𝓞 L) (𝓞 L ⧸ P.asIdeal)) r inj
  by_contra! h
  have hz : ∑ g : G, q (c g) • (r g : 𝓞 L → (𝓞 L ⧸ P.asIdeal)) = 0 := by
    ext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have e := Ideal.Quotient.eq_zero_iff_mem.mpr (h b)
    rw [map_sum] at e; simp_rw [map_mul] at e
    exact e
  exact hc (Ideal.Quotient.eq_zero_iff_mem.mp ((Fintype.linearIndependent_iff.mp hli _ hz) 1))

private def Valid (a : 𝓞 L) (x : L) := ∃ b : 𝓞 L, (b : L) = a * x ^ 2
private theorem cross {a : 𝓞 L} {x y : L} (hx : Valid a x) (hy : Valid a y) :
    ∃ b : 𝓞 L, (b : L) = a * x * y := by
  obtain ⟨b, hb⟩ := hx; obtain ⟨c, hc⟩ := hy
  exact integral_sandwich (a : L) x y b c hb hc
private theorem valid_sum {a : 𝓞 L} {I : Type} (S : Finset I) (f : I → L) (h : ∀ i, Valid a (f i)) :
    Valid a (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S hn ih =>
    obtain ⟨d, hd⟩ := cross (h i) ih
    obtain ⟨b, hb⟩ := h i
    obtain ⟨c, hc⟩ := ih
    refine ⟨b + c + 2 * d, ?_⟩
    rw [sum_insert hn]
    change (b : L) + c + 2 * (d : L) = _
    rw [hb, hc, hd]; ring

variable [IsGalois K L]
private def av (y : (L ≃ₐ[K] L) → L) (b : 𝓞 L) := ∑ g, y g * g (b : L)

private theorem vav {a : 𝓞 L} {y : (L ≃ₐ[K] L) → L}
    (hy : ∀ g : L ≃ₐ[K] L, g (a : L) = (a : L) * y g ^ 2) (b : 𝓞 L) : Valid a (av y b) := by
  apply valid_sum
  intro g
  refine ⟨g • (a * b ^ 2), ?_⟩
  change g ((a : L) * (b : L) ^ 2) = _
  rw [map_mul, map_pow, hy, mul_pow, mul_assoc]

private theorem congr_av {a : 𝓞 L} (h0 : (a : L) ≠ 0) {y : (L ≃ₐ[K] L) → L}
    (hy : ∀ g : L ≃ₐ[K] L, g (a : L) = (a : L) * y g ^ 2) (b w : 𝓞 L)
    (hw : (w : L) = (a : L) * av y b ^ 2) (g : L ≃ₐ[K] L) : (4 : 𝓞 L) ∣ g • w - w := by
  classical
  let z := fun k : L ≃ₐ[K] L => y (g * k) * (g * k) (b : L)
  let u := fun k : L ≃ₐ[K] L => y g * g (y k * k (b : L))
  have he (k) : u k = z k ∨ u k = - z k := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    apply mul_left_cancel₀ h0
    unfold u z
    rw [mul_pow, ← mul_assoc, ← hy g, ← map_pow, ← map_mul, mul_pow (y k),
      ← mul_assoc, ← hy k, map_mul, map_pow, mul_pow (y (g * k)), ← mul_assoc, ← hy (g * k)]
    rfl
  have hz (k) : Valid a (z k) := by
    refine ⟨(g * k) • (a * b ^ 2), ?_⟩
    change (g * k) ((a : L) * (b : L) ^ 2) = _
    unfold z; rw [map_mul, map_pow, hy, mul_pow, mul_assoc]
  let P := univ.filter fun k => u k = z k
  let N := univ.filter fun k => ¬u k = z k
  have hs : (∑ k ∈ P, z k) + ∑ k ∈ N, z k = av y b := by
    rw [show P = _ from rfl, show N = _ from rfl, sum_filter_add_sum_filter_not]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective g) _ _ (fun k => rfl)
  have ht : (∑ k ∈ P, z k) - ∑ k ∈ N, z k = y g * g (av y b) := by
    rw [av, map_sum, mul_sum, ← sum_filter_add_sum_filter_not univ (fun k => u k = z k) u]
    have h1 : ∑ k ∈ P, u k = ∑ k ∈ P, z k := sum_congr rfl fun k hk => (mem_filter.mp hk).2
    have h2 : ∑ k ∈ N, u k = -∑ k ∈ N, z k := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun k hk => (he k).resolve_left (mem_filter.mp hk).2
    rw [h1, h2, sub_eq_add_neg]
  obtain ⟨d, hd⟩ := cross (valid_sum P z hz) (valid_sum N z hz)
  refine ⟨-d, Subtype.ext ?_⟩
  change g (w : L) - w = 4 * -(d : L)
  rw [hw, map_mul, map_pow, hy g, mul_assoc, ← mul_pow, ← ht, ← hs, hd]; ring

private theorem avg_unit (hu : ∀ Q : V L, Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal)
    (a : 𝓞 L) (ha : UnitAtTwo a) (h0 : (a : L) ≠ 0) (y : (L ≃ₐ[K] L) → L)
    (hy : ∀ g : L ≃ₐ[K] L, g (a : L) = (a : L) * y g ^ 2) :
    ∃ w : 𝓞 L, UnitAtTwo w ∧ ∃ b : 𝓞 L, (w : L) = (a : L) * av y b ^ 2 := by
  let good := fun w : 𝓞 L => ∃ b : 𝓞 L, (w : L) = (a : L) * av y b ^ 2
  suffices ∃ w, good w ∧ UnitAtTwo w by
    obtain ⟨w, h, h'⟩ := this; exact ⟨w, h', h⟩
  let r := algebraMap (𝓞 K) (𝓞 L)
  apply avoid r (HeightOneSpectrum.under (𝓞 K)) (fun _ _ => Iff.rfl) good ⟨0, by simp [av]⟩
  · rintro w v ⟨b, hb⟩ ⟨c, hc⟩ d
    have hd (g : L ≃ₐ[K] L) : g (r d : L) = (r d : L) := g.commutes (d : K)
    have he : av y (b + r d * c) = av y b + (r d : L) * av y c := by
      unfold av
      change ∑ g, y g * g ((b : L) + (r d : L) * (c : L)) = _
      simp only [map_add, map_mul, hd, mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun g _ => by ring
    obtain ⟨t, ht⟩ := cross (vav hy b) (vav hy c)
    refine ⟨w + r d ^ 2 * v + 2 * (r d * t), ⟨b + r d * c, ?_⟩, ?_⟩
    · change (w : L) + (r d : L) ^ 2 * v + 2 * ((r d : L) * t) = _
      rw [hb, hc, ht, he]; ring
    · intro Q hQ; exact Q.asIdeal.add_mem_iff_left (Q.asIdeal.mul_mem_right _ hQ)
  · rintro w ⟨b, hb⟩ Q R hQ hR eq hw
    have _ : Q.asIdeal.LiesOver (Q.under (𝓞 K)).asIdeal := (Ideal.liesOver_iff _ _).mpr rfl
    have _ : R.asIdeal.LiesOver (Q.under (𝓞 K)).asIdeal := (Ideal.liesOver_iff _ _).mpr
      (congrArg HeightOneSpectrum.asIdeal eq)
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.under (𝓞 K)).asIdeal
      Q.asIdeal R.asIdeal (L ≃ₐ[K] L)
    have hm : g • w ∈ R.asIdeal := hg ▸ Ideal.smul_mem_pointwise_smul_iff.mpr hw
    have h4 : (4 : 𝓞 L) ∈ R.asIdeal := by convert R.asIdeal.mul_mem_left 2 hR using 1; norm_num
    exact (R.asIdeal.sub_mem_iff_right hm).mp (R.asIdeal.mem_of_dvd (congr_av h0 hy b w hb g) h4)
  · intro Q hQ
    have hx (g : L ≃ₐ[K] L) : Valid a (y g) := ⟨g • a, hy g⟩
    choose c hc using fun g => cross (show Valid a 1 from ⟨a, by simp⟩) (hx g)
    simp only [mul_one] at hc
    have h1 : c 1 ∉ Q.asIdeal := by
      have he : (c 1) ^ 2 = a ^ 2 := by
        apply Subtype.ext
        change (c 1 : L) ^ 2 = (a : L) ^ 2
        rw [hc, mul_pow,
            show y 1 ^ 2 = 1 from mul_left_cancel₀ h0 ((hy 1).symm.trans (mul_one _).symm), mul_one]
      exact fun h => ha Q hQ (Q.isPrime.mem_of_pow_mem 2 (he ▸ Q.asIdeal.pow_mem_of_mem h 2
          (by decide)))
    have _ := hu Q
    obtain ⟨b, hb⟩ := indep Q c h1
    obtain ⟨w, hw⟩ := vav hy b
    refine ⟨w, ⟨b, hw⟩, ?_⟩
    let t := ∑ g, c g * (g • b)
    have ht : (t : L) = a * av y b := by
      change algebraMap (𝓞 L) L (∑ g, c g * (g • b)) = _
      rw [map_sum, av, mul_sum]
      apply sum_congr rfl
      intro g _
      change (c g : L) * g (b : L) = _
      rw [hc, mul_assoc]
    have he : t ^ 2 = a * w := by
      apply Subtype.ext
      change (t : L) ^ 2 = (a : L) * w
      rw [ht, hw]; ring
    intro hm
    exact hb (Q.isPrime.mem_of_pow_mem 2 (by rw [he]; exact Q.asIdeal.mul_mem_left a hm))

private def trace (K : Type) [Field K] [NumberField K] [Algebra K L] (t : 𝓞 L) :=
  ∑ g : L ≃ₐ[K] L, g • t

private theorem down (t : 𝓞 L) : ∃ r : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) r = trace K t := by
  have e (g : L ≃ₐ[K] L) : g • trace K t = trace K t := by
    rw [trace, Finset.smul_sum]
    exact Fintype.sum_bijective (fun h => g * h) (Group.mulLeft_bijective g) _ _
      (fun h => (mul_smul g h t).symm)
  have ef (g : L ≃ₐ[K] L) : g (trace K t : L) = (trace K t : L) :=
    congrArg Subtype.val (e g)
  obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr ef
  have hi : IsIntegral ℤ r := by
    apply (isIntegral_algebraMap_iff (B := L)).mp
    rw [hr]; exact (trace K t).prop
  exact ⟨⟨r, hi⟩, Subtype.ext hr⟩

private theorem descent (hu : ∀ Q : V L, Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal)
    (x : L) (hx : x ≠ 0) (he : EvenEverywhere x)
    (hy : ∀ g : L ≃ₐ[K] L, ∃ y, g x = x * y ^ 2) :
    ∃ (r : 𝓞 K) (w : 𝓞 L) (s : L), UnitAtTwo w ∧ (w : L) = x * s ^ 2 ∧
      (4 : 𝓞 L) ∣ algebraMap (𝓞 K) (𝓞 L) r - w := by
  have ex : ∃ Q : V L, 2 ∈ Q.asIdeal := by
    have hn : Ideal.span {(2 : 𝓞 L)} ≠ ⊤ := by
      intro h
      have hh := Ideal.absNorm_span_natCast (S := 𝓞 L) 2
      rw [Nat.cast_ofNat, h, Ideal.absNorm_top, RingOfIntegers.rank] at hh
      exact (one_lt_pow₀ (by decide : 1 < 2) Module.finrank_pos.ne').ne hh
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hn
    exact ⟨⟨Q, hQ.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int Q⟩,
      (Ideal.span_singleton_le_iff_mem _).mp hle⟩
  obtain ⟨a, t, ha, ht⟩ := normalize x he
  have h0 : (a : L) ≠ 0 := by
    obtain ⟨Q, hQ⟩ := ex
    exact fun e => ha Q hQ ((show a = 0 from Subtype.ext e).symm ▸ Q.asIdeal.zero_mem)
  have ht0 : t ≠ 0 := fun h => h0 (by rw [ht, h]; simp)
  choose y hy using hy
  let u := fun g : L ≃ₐ[K] L => y g * g t / t
  have h' (g : L ≃ₐ[K] L) : g (a : L) = (a : L) * u g ^ 2 := by
    rw [ht, map_mul, hy, map_pow]; unfold u; field_simp
  obtain ⟨w, hw, b, hb⟩ := avg_unit hu a ha h0 u h'
  have hfix := congr_av h0 h' b w hb
  obtain ⟨v, hv, c, hc⟩ := avg_unit hu 1 (fun Q _ => Q.isPrime.one_notMem)
    (by simp) (fun _ => 1) (by simp)
  have hec : v = (trace K c) ^ 2 := by
    apply Subtype.ext
    change (v : L) = algebraMap (𝓞 L) L ((trace K c) ^ 2)
    rw [hc]
    change (1 : L) * av (fun _ : L ≃ₐ[K] L => 1) c ^ 2 = algebraMap (𝓞 L) L ((trace K c) ^ 2)
    simp only [one_mul, av, trace, map_pow, map_sum]; rfl
  let T := trace K c
  have ht' : UnitAtTwo T := by
    intro Q hQ h
    exact hv Q hQ (by rw [hec]; exact Q.asIdeal.pow_mem_of_mem h 2 (by decide))
  obtain ⟨r, hr⟩ := down (K := K) (c * w)
  obtain ⟨s, hs⟩ := down (K := K) c
  refine ⟨r * s, w * T ^ 2, t * av u b * (T : L), ?_, ?_, ?_⟩
  · intro Q hQ
    rw [sq]; exact Q.isPrime.mul_notMem (hw Q hQ) (Q.isPrime.mul_notMem (ht' Q hQ) (ht' Q hQ))
  · change (w : L) * (T : L) ^ 2 = _
    rw [hb, ht]; ring
  · have hd : (4 : 𝓞 L) ∣ trace K (c * w) - T * w := by
      unfold T trace
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro g _
      rw [smul_mul', ← mul_sub]
      exact dvd_mul_of_dvd_right (hfix g) _
    rw [map_mul, hr, hs, show trace K (c * w) * trace K c - w * T ^ 2 =
      (trace K (c * w) - T * w) * T by unfold T; ring]
    exact dvd_mul_of_dvd_left hd _

private abbrev Mod (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  (𝓞 K) ⧸ Ideal.span {(n : 𝓞 K)}
private abbrev red (K : Type) [Field K] [NumberField K] (n : ℕ) : 𝓞 K →+* Mod K n :=
  Ideal.Quotient.mk _
private theorem card_mod (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Nat.card (Mod K n) = n ^ Module.finrank ℚ K := by
  have e := Ideal.absNorm_span_natCast (S := 𝓞 K) n
  rw [Ideal.absNorm_apply, RingOfIntegers.rank] at e
  exact e
private theorem red_eq (n : ℕ) (x y : 𝓞 K) : red K n x = red K n y ↔ (n : 𝓞 K) ∣ x - y := by
  rw [red, Ideal.Quotient.eq, Ideal.mem_span_singleton]

private theorem red_unit (w : 𝓞 L) (hw : UnitAtTwo w) (r : 𝓞 K)
    (he : (4 : 𝓞 L) ∣ algebraMap (𝓞 K) (𝓞 L) r - w) : IsUnit (red K 4 r) := by
  have h : Ideal.span {r} ⊔ Ideal.span {(4 : 𝓞 K)} = ⊤ := by
    by_contra hn
    obtain ⟨P, hP, hb⟩ := Ideal.exists_le_maximal _ hn
    rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem] at hb
    obtain ⟨Q, hQ, hq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral P (S := 𝓞 L)
    rw [Ideal.liesOver_iff] at hq
    rw [hq] at hb
    have h1 : algebraMap (𝓞 K) (𝓞 L) r ∈ Q := hb.1
    have h4 : (4 : 𝓞 L) ∈ Q := by rw [← map_ofNat (algebraMap (𝓞 K) (𝓞 L)) 4]; exact hb.2
    have h2 : (2 : 𝓞 L) ∈ Q := hQ.isPrime.mem_of_pow_mem 2 (by norm_num; exact h4)
    exact hw ⟨Q, hQ.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int Q⟩ h2
      ((Q.sub_mem_iff_right h1).mp (Q.mem_of_dvd he h4))
  obtain ⟨u, hu, v, hv, he'⟩ := Submodule.mem_sup.mp (show (1 : 𝓞 K) ∈
    Ideal.span {r} ⊔ Ideal.span {(4 : 𝓞 K)} from h.symm ▸ Submodule.mem_top)
  obtain ⟨u', rfl⟩ := Ideal.mem_span_singleton.mp hu
  apply isUnit_iff_exists_inv.mpr
  refine ⟨red K 4 u', ?_⟩
  rw [← map_mul, ← map_one (red K 4), red_eq, ← he', sub_add_cancel_left]
  simpa using Ideal.mem_span_singleton.mp hv

private theorem ker_lift (z : (Mod K 4)ˣ) (hz : z ^ 2 = 1) :
    ∃ x : 𝓞 K, (z : Mod K 4) = red K 4 (1 + 2 * x) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z : Mod K 4)
  change red K 4 a = _ at ha
  have ht : red K 4 (a ^ 2) = red K 4 1 := by rw [map_pow, ha, ← Units.val_pow_eq_pow_val, hz, map_one]; rfl
  obtain ⟨c, hc⟩ := (red_eq 4 _ _).mp ht
  norm_num at hc
  let t := ((a : K) - 1) / 2
  have et : t ^ 2 + t = (c : K) := by
    have e := congrArg (algebraMap (𝓞 K) K) hc
    rw [map_sub, map_pow, map_one, map_mul, map_ofNat] at e
    change (a : K) ^ 2 - 1 = 4 * (c : K) at e
    unfold t; linear_combination e / 4
  have h : IsIntegral (𝓞 K) t := by
    open Polynomial in
      refine ⟨X ^ 2 - (C (-1) * X + C c), monic_X_pow_sub ?_, ?_⟩
    · open Polynomial in
        exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (by compute_degree!) (by compute_degree!))
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_neg, Polynomial.eval₂_one, map_neg, map_one]
      change t ^ 2 - (-1 * t + (c : K)) = 0
      linear_combination et
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  refine ⟨x, ?_⟩
  have ex : a = 1 + 2 * x := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_add, map_one, map_mul, map_ofNat, hx]
    change (a : K) = 1 + 2 * t
    unfold t; ring
  rw [← ex, ha]

private abbrev squ (K : Type) [Field K] [NumberField K] := (powMonoidHom 2 : (Mod K 4)ˣ →*
    (Mod K 4)ˣ)
private abbrev Class (K : Type) [Field K] [NumberField K] := (Mod K 4)ˣ ⧸ (squ K).range
private theorem fin (K : Type) [Field K] [NumberField K] (n : ℕ) (h : 0 < n) : Finite (Mod K n) :=
  (Nat.card_pos_iff.mp (show 0 < Nat.card (Mod K n) by rw [card_mod]; positivity)).2

private theorem size (K : Type) [Field K] [NumberField K] :
    Nat.card (Class K) ≤ 2 ^ Module.finrank ℚ K := by
  have _ := fin K 4 (by decide)
  have _ := fin K 2 (by decide)
  have hk : Nat.card (Class K) = Nat.card (squ K).ker := by
    have eq := (squ K).ker.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (squ K)).toEquiv, mul_comm] at eq
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos
      ((squ K).range.card_eq_card_quotient_mul_card_subgroup.symm.trans eq)
  rw [hk, ← card_mod K 2]
  choose x hx using fun z : (squ K).ker => ker_lift z.val z.prop
  apply Nat.card_le_card_of_injective (fun z => red K 2 (x z))
  intro i j he
  obtain ⟨y, hy⟩ := (red_eq 2 _ _).mp he
  apply Subtype.ext; apply Units.ext
  rw [hx i, hx j, red_eq]
  refine ⟨y, ?_⟩
  norm_num at hy ⊢
  linear_combination 2 * hy
private theorem prod_model (r s : 𝓞 K) (a b : 𝓞 L)
    (ha : (4 : 𝓞 L) ∣ algebraMap (𝓞 K) (𝓞 L) r - a)
    (hb : (4 : 𝓞 L) ∣ algebraMap (𝓞 K) (𝓞 L) s - b)
    (hr : IsUnit (red K 4 r)) (hs : IsUnit (red K 4 s))
    (h : (QuotientGroup.mk hr.unit : Class K) = QuotientGroup.mk hs.unit) :
    ∃ c d : 𝓞 L, c ^ 2 + 4 * d = a * b := by
  obtain ⟨z, hz⟩ := QuotientGroup.eq_iff_div_mem.mp h
  change z ^ 2 = hr.unit / hs.unit at hz
  have h1 := congrArg (fun y : (Mod K 4)ˣ => (y : Mod K 4)) (div_eq_iff_eq_mul.mp hz.symm)
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (z : Mod K 4)
  have h2 : red K 4 r = red K 4 (t ^ 2 * s) := by
    rw [map_mul, map_pow, show red K 4 t = (z : Mod K 4) from ht]
    simpa using h1
  obtain ⟨u, hu⟩ := (red_eq 4 _ _).mp h2
  let i := algebraMap (𝓞 K) (𝓞 L)
  have e := congrArg i hu
  rw [map_sub, map_mul, map_pow, map_mul, map_natCast, Nat.cast_ofNat] at e
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  change i r - a = _ at hx
  change i s - b = _ at hy
  refine ⟨i t * b, (i u - x + (i t) ^ 2 * y) * b, ?_⟩
  linear_combination -b * e + b * hx - b * (i t) ^ 2 * hy

private def Inv (K : Type) [Field K] [Algebra K L] (x : Lˣ) :=
  ∀ g : L ≃ₐ[K] L, ∃ z : L, g (x : L) = (x : L) * z ^ 2

private theorem normalized_tests (hu : ∀ Q : V L, Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal)
    {I : Type} (x : I → Lˣ) (hi : ∀ i, Inv K (x i)) (he : ∀ i, EvenEverywhere (x i : L)) :
    ∃ f : I → Class K, ∀ i j, f i = f j → ∀ Q : V L, (2 : 𝓞 L) ∈ Q.asIdeal →
      ∃ (b c : 𝓞 L) (u : L), (b ^ 2 + 4 * c) ∉ Q.asIdeal ∧
        ((b ^ 2 + 4 * c : 𝓞 L) : L) = (x i : L) / x j * u ^ 2 := by
  choose r w s hw hs hr using fun i => descent hu (x i : L) (x i).ne_zero (he i) (hi i)
  have uni (i) := red_unit _ (hw i) _ (hr i)
  refine ⟨fun i => QuotientGroup.mk (uni i).unit, ?_⟩
  intro i j hij Q hQ
  obtain ⟨b, c, h⟩ := prod_model _ _ _ _ (hr i) (hr j) (uni i) (uni j) hij
  refine ⟨b, c, s i * s j * (x j : L), ?_, ?_⟩
  · rw [h]; exact Q.isPrime.mul_notMem (hw i Q hQ) (hw j Q hQ)
  · rw [h]
    change (w i : L) * (w j : L) = _
    rw [hs, hs]
    field_simp

private theorem ev_mul {x y : L} (h : EvenEverywhere x) (h' : EvenEverywhere y) :
    EvenEverywhere (x * y) := by
  intro Q
  obtain ⟨a, ha⟩ := h Q
  obtain ⟨b, hb⟩ := h' Q
  exact ⟨a * b, by rw [mul_pow, mul_mul_mul_comm, map_mul, ha, hb, one_mul]⟩
private theorem ev_inv {x : L} (h : EvenEverywhere x) : EvenEverywhere x⁻¹ := by
  intro Q
  obtain ⟨a, ha⟩ := h Q
  exact ⟨a⁻¹, by rw [inv_pow, ← mul_inv, map_inv₀, ha, inv_one]⟩

private theorem tests (hu : ∀ Q : V L, Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal)
    (hk : Module.finrank ℚ K ≤ 8)
    {I : Type} (x : I → Lˣ) (hi : ∀ i, Inv K (x i)) :
    ∃ f : I → Fin 256, ∀ i j, f i = f j → EvenEverywhere ((x i : L) / x j) →
      ∀ Q : V L, (2 : 𝓞 L) ∈ Q.asIdeal → ∃ (b c : 𝓞 L) (u : L),
        (b ^ 2 + 4 * c) ∉ Q.asIdeal ∧ ((b ^ 2 + 4 * c : 𝓞 L) : L) = (x i : L) / x j * u ^ 2 := by
  classical
  have _ := fin K 4 (by decide)
  let _ := Fintype.ofFinite (Class K)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := Class K) (β := Fin 256)
    (by rw [← Nat.card_eq_fintype_card, Fintype.card_fin]; exact (size K).trans (Nat.pow_le_pow_right (by decide) hk))
  let A (i : I) : Set I := {k | EvenEverywhere ((x i : L) / x k)}
  have ha (i) : (A i).Nonempty := ⟨i, by
    change EvenEverywhere ((x i : L) / x i)
    rw [div_self (x i).ne_zero]; exact fun Q => ⟨1, by simp⟩⟩
  let rep (i) := (ha i).choose
  let y (i) := x i / x (rep i)
  have hy (i) : Inv K (y i) := by
    intro g
    obtain ⟨a, e⟩ := hi i g
    obtain ⟨b, d⟩ := hi (rep i) g
    refine ⟨a / b, ?_⟩
    unfold y
    rw [Units.val_div_eq_div_val, map_div₀, e, d, mul_div_mul_comm, div_pow]
  have he (i) : EvenEverywhere (y i : L) := by
    unfold y
    rw [Units.val_div_eq_div_val]; exact (ha i).choose_spec
  obtain ⟨f, hf⟩ := normalized_tests hu y hy he
  refine ⟨fun i => j (f i), ?_⟩
  intro i k h hik
  have eq : A i = A k := by
    ext l
    change EvenEverywhere ((x i : L) / x l) ↔ EvenEverywhere ((x k : L) / x l)
    constructor
    · intro h'
      have hh := ev_mul (ev_inv hik) h'
      rwa [inv_div, div_mul_div_cancel₀ (x i).ne_zero] at hh
    · intro h'
      have hh := ev_mul hik h'
      rwa [div_mul_div_cancel₀ (x k).ne_zero] at hh
  have hr : rep i = rep k := by
    let p (u : {s : Set I // s.Nonempty}) := u.prop.choose
    exact congrArg p (Subtype.ext eq : (⟨A i, ha i⟩ : {s : Set I // s.Nonempty}) = ⟨A k, ha k⟩)
  have hq := hf i k (j.injective h)
  simp only [y, hr, Units.val_div_eq_div_val, div_div_div_cancel_right₀ (x (rep k)).ne_zero] at hq
  exact hq

end Dyad

section Assembly

open Places

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

/-- Galois-stable square classes times `2 ^ n` square classes of `K` can be sorted into at most
`2 ^ (n + 8)` boxes, with unramified radicand ratios within each box. -/
theorem localTests [IsTotallyReal K] [IsTotallyReal L] [IsGalois K L]
    (hu : ∀ Q : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal)
    (hk : Module.finrank ℚ K ≤ 8) (I : Type) [Finite I] (x : I → Lˣ)
    (hx : ∀ i, ∀ g : L ≃ₐ[K] L, ∃ y : L, g (x i : L) = x i * y ^ 2) :
    ∃ (n : ℕ) (s : Fin (2 ^ n) → Kˣ), (∀ i j, ∀ z : K, (s i : K) = s j * z ^ 2 → i = j) ∧
      ∃ r : I × Fin (2 ^ n) → Fin (2 ^ (n + 8)), ∀ p q, r p = r q →
        UnramifiedRadicand
          ((x p.1 : L) * algebraMap K L (s p.2) / (x q.1 * algebraMap K L (s q.2))) := by
  classical
  obtain ⟨S, hS⟩ := Places.support (K := K) x
  obtain ⟨s, hsep, hv⟩ := SUnits.exists_sUnit_square_classes S
  let n := NumberField.Units.rank K + 1 + S.card
  let J := I × Fin (2 ^ n)
  let a (i : J) : Lˣ := x i.1 * Units.map (algebraMap K L).toMonoidHom (s i.2)
  have hval (i : J) : (a i : L) = (x i.1 : L) * algebraMap K L (s i.2) := rfl
  have ha (i : J) : Invar K (a i) := by
    intro g
    obtain ⟨y, hy⟩ := hx i.1 g
    refine ⟨y, ?_⟩
    rw [hval, map_mul, AlgEquiv.commutes, hy]
    ring
  have hs' (i : J) : Support S (a i) := by
    intro Q hQ
    have ev : (Q.under (𝓞 K)).valuation K (s i.2 : K) = 1 := hv i.2 _ hQ
    rw [hval, map_mul, hS i.1 Q hQ, below Q _ ev, one_mul]
  obtain ⟨v, hv'⟩ := parities a S ha hs'
  obtain ⟨d, hd⟩ := Dyad.tests (K := K) (L := L) hu hk a ha
  let U := ((K →+* ℂ) → Bool) × (S → Fin 2) × Fin 256
  have hU : Fintype.card U = 2 ^ (n + 8) := by
    rw [show Fintype.card U = _ from Fintype.card_prod _ _, Places.count,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
      show 256 = 2 ^ 8 by decide, ← pow_add, ← pow_add, ← add_assoc]
  let eq := Fintype.equivFinOfCardEq hU
  refine ⟨n, s, hsep, fun i => eq (signs K (a i : L), v i, d i), ?_⟩
  intro i j hij
  obtain ⟨ht, he⟩ := Prod.mk.inj (eq.injective hij)
  obtain ⟨hp, hh⟩ := Prod.mk.inj he
  have hm := hv' i j hp
  rw [← hval, ← hval]
  refine ⟨sign_test _ _ (ha i) (ha j) ht, ?_⟩
  intro P hP
  let Q : Places.Place L := ⟨P, hP.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  by_cases h2 : (2 : 𝓞 L) ∈ Q.asIdeal
  · exact hd i j hh hm Q h2
  · exact odd_model Q h2 _ (hm Q)

end Assembly

end

end MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal

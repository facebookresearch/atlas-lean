/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Multiplicity of F-pure local rings (AimPL, Test ideals and multiplier ideals, Problem 2.45)

AimPL, Test ideals and multiplier ideals, Problem 2.45 (K. Schwede): if `R` is a local,
equidimensional, `F`-pure ring of dimension `d` with embedding dimension `n`, is the multiplicity of
`R` at most `(n choose d)`?
-/

module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.KrullDimension.Basic
public import MathlibExt.RingTheory.HilbertSamuel.FunctionBridge
import MathlibExt.RingTheory.HilbertSamuel.Reduction
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.FPureMultiplicityBoundAIMAlgebraicGeometryProblem295Wanted

/-!
Source: AimPL: Test ideals and multiplier ideals, Problem 2.45 (K. Schwede),
http://aimpl.org/testandmultiplierideals/2/ (remark: answered positively by Huneke-Watanabe at the
AIM workshop). UnsolvedMath record UM-20000295 (`AIM-ALGEBRAIC_GEOMETRY-0295`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Rings are Noetherian local rings of prime characteristic `p`, the setting of `F`-purity. `F`-pure is
Huneke and Watanabe's definition (3): `M → M ⊗_R F_* R`, `m ↦ m ⊗ 1`, is injective for every
`R`-module `M`, where `F_* R` is `R` with `r • x = r ^ p * x`; modules range over the universe of
`R`. The embedding dimension `dim_k 𝔪 / 𝔪²` (the question's `n`) is written `v`, as by Huneke and
Watanabe. The multiplicity is `e(R) = lim_m d! ℓ(R / 𝔪ᵐ) / mᵈ`; the bound is stated on the limit
superior (for every `ε > 0`, eventually `d! ℓ(R / 𝔪ᵐ) ≤ ((v choose d) + ε) mᵈ`), which equals `e(R)`
because the limit exists (Hilbert-Samuel). The question's equidimensionality hypothesis is dropped:
Huneke and Watanabe's theorem does not assume it, so the statement is stronger than the question.

We prove the finite bound `ℓ(R / 𝔪ⁿ⁺¹) ≤ (n + d choose d) (v choose d)`. First we pass to
`R[X]` localized at the extension of `𝔪` to make the residue field infinite. This preserves
colengths and the contraction of ideals under Frobenius. The reduction argument then gives
`d` generators among `v` generating `𝔪` whose ideal `J` satisfies `𝔪ⁿ⁺ᶜ ≤ Jⁿ` for a fixed `c`.
Contracting a sufficiently high Frobenius power gives `𝔪ᵈ⁺¹ ≤ J`. The two binomial coefficients
come from bounding the colengths of `Jⁿ⁺¹` and of `J` using the two groups of generators.
-/

universe u

/-- The Frobenius pushforward `F_* R` (written `R^{1/p}` by Huneke and Watanabe): a copy of the
additive group of `R`, made an `R`-module below through `r • x = r ^ p * x`. -/
def FrobeniusPushforward (R : Type u) (_p : ℕ) : Type u := R

/-- `F_* R` has the additive group of `R`. -/
instance instAddCommGroupFrobeniusPushforwardOfCommRing (R : Type u) [CommRing R] (p : ℕ) :
    AddCommGroup (FrobeniusPushforward R p) :=
  inferInstanceAs (AddCommGroup R)

/-- `R` acts on `F_* R` through the Frobenius: `r • x = r ^ p * x`. -/
noncomputable instance instModuleFrobeniusPushforwardOfExpChar (R : Type u) [CommRing R]
    (p : ℕ) [ExpChar R p] : Module R (FrobeniusPushforward R p) :=
  Module.compHom R (frobenius R p)

/-- `R` is `F`-pure: for every `R`-module `M` the map `M → M ⊗_R F_* R`, `m ↦ m ⊗ 1`, is
injective (Huneke and Watanabe, definition (3)). -/
def IsFPure (R : Type u) [CommRing R] (p : ℕ) [ExpChar R p] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M],
    Function.Injective fun m : M => m ⊗ₜ[R] (show FrobeniusPushforward R p from (1 : R))

/-- The embedding dimension `dim_k 𝔪 / 𝔪²` of a local ring. -/
noncomputable def embeddingDimension (R : Type u) [CommRing R] [IsLocalRing R] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R)

/-- Schwede's question (AimPL, Test ideals and multiplier ideals, Problem 2.45): a Noetherian
`F`-pure local ring of prime characteristic, dimension `d` and embedding dimension `v` has
multiplicity `e(R) = lim d! ℓ(R / 𝔪ⁿ) / nᵈ` at most `(v choose d)`, stated as
`limsup d! ℓ(R / 𝔪ⁿ) / nᵈ ≤ (v choose d)`, with `ℓ(R / 𝔪ⁿ)` MathlibExt's
`Ideal.hilbertSamuelFunction` of `𝔪`, which is `(Module.length R (R ⧸ 𝔪 ^ n)).toNat`
(`Ideal.hilbertSamuelFunction_eq_length_quotient` in
`MathlibExt.RingTheory.HilbertSamuel.FunctionBridge`). -/
def fPureMultiplicityBound : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p], IsFPure R p → ∀ d : ℕ, ringKrullDim R = d → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop,
        (d.factorial : ℝ) * (IsLocalRing.maximalIdeal R).hilbertSamuelFunction R n ≤
          (((embeddingDimension R).choose d : ℕ) + ε) * (n : ℝ) ^ d

open IsLocalRing Polynomial TensorProduct

section Frobenius

variable {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

-- Keep just the terms indexed by multiples of p. After dividing their exponents by p,
-- the twisted action on the second tensor factor absorbs pth powers of coefficients.
private lemma polynomial_contraction (h : IsFPure R p) (I : Ideal R[X]) (x : R[X])
    (hx : x ^ p ∈ I.map (frobenius R[X] p)) : x ∈ I := by
  let π := Ideal.Quotient.mk I
  let j : R →+ FrobeniusPushforward R p := AddMonoidHom.id R
  have hj (a b : R) : j (a ^ p * b) = a • j b := rfl
  let T (i : ℕ) (a : R) := if p ∣ i then π (X ^ (i / p)) ⊗ₜ[R] j a else 0
  have hzero (i : ℕ) : T i 0 = 0 := by simp [T]
  let D : R[X] →+ (R[X] ⧸ I) ⊗[R] FrobeniusPushforward R p :=
    { toFun := fun f => f.sum T
      map_zero' := by simp
      map_add' := fun a b => sum_add_index a b T hzero fun i b c => by
        dsimp [T]
        split <;> simp [tmul_add] }
  have hmono (i : ℕ) (a : R) : D (monomial i a) = T i a := sum_monomial_index a T (hzero i)
  have hmul (g : R[X]) (n : ℕ) (b : R) : D (g ^ p * monomial n b) =
      if p ∣ n then π (g * X ^ (n / p)) ⊗ₜ[R] j b else 0 := by
    induction g using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [add_pow_char, add_mul, map_add, hf, hg, add_mul, map_add]
      split <;> simp [add_tmul]
    | monomial i a =>
      rw [monomial_pow, monomial_mul_monomial, hmono]
      dsimp only [T]
      simp only [Nat.dvd_add_right (dvd_mul_left p i)]
      rw [Nat.mul_comm i p, Nat.mul_add_div hp.out.pos]
      split
      · rw [hj, ← smul_tmul, ← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add,
          ← Polynomial.smul_eq_C_mul]
        rfl
      · rfl
  have hkill (g : R[X]) (hg : g ∈ I.map (frobenius R[X] p)) : ∀ f, D (g * f) = 0 := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨g, hg, rfl⟩ := hg
      intro f
      induction f using Polynomial.induction_on' with
      | add a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]
      | monomial n b =>
        rw [frobenius_def, hmul]
        have hπ : π g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
        simp [map_mul, hπ]
    | zero => simp
    | add _ _ _ _ ha hb => intro f; rw [add_mul, map_add, ha, hb, add_zero]
    | smul a _ _ hg => intro f; rw [smul_eq_mul, mul_comm a, mul_assoc, hg]
  have hh := hkill _ hx (monomial 0 1)
  rw [hmul, ite_eq_left (dvd_zero _), Nat.zero_div, pow_zero, mul_one] at hh
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply h (R[X] ⧸ I)
  exact hh.trans (zero_tmul (R := R) (R[X] ⧸ I) (j 1)).symm

private lemma localization_contraction (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] [CharP S p]
    (h : ∀ (I : Ideal R) (x : R), x ^ p ∈ I.map (frobenius R p) → x ∈ I)
    (I : Ideal S) (x : S) (hx : x ^ p ∈ I.map (frobenius S p)) : x ∈ I := by
  have hmap : I.map (frobenius S p) =
      ((I.under R).map (frobenius R p)).map (algebraMap R S) := by
    rw [Ideal.map_map, show (algebraMap R S).comp (frobenius R p) =
        (frobenius S p).comp (algebraMap R S) from RingHom.ext fun r =>
          (algebraMap R S).map_frobenius p r, ← Ideal.map_map, IsLocalization.map_under M]
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq M x
  rw [hmap, ← IsLocalization.mk'_pow, IsLocalization.mk'_mem_map_algebraMap_iff] at hx
  obtain ⟨s, hs, ha⟩ := hx
  have hm : s * a ∈ I.under R := by
    apply h
    have he : s ^ p = s ^ (p - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    rw [mul_pow, he, mul_assoc]
    exact Ideal.mul_mem_left _ _ ha
  rw [IsLocalization.mk'_mem_iff]
  apply (I.unit_mul_mem_iff_mem (IsLocalization.map_units S (⟨s, hs⟩ : M))).mp
  rw [← map_mul]
  exact hm

private lemma iterate_contraction
    (h : ∀ (I : Ideal R) (x : R), x ^ p ∈ I.map (frobenius R p) → x ∈ I)
    (I : Ideal R) (x : R) (e : ℕ) (hx : x ^ p ^ e ∈ I.map (iterateFrobenius R p e)) : x ∈ I := by
  induction e with
  | zero => simpa using hx
  | succ e ih =>
    rw [pow_succ p, pow_mul, add_comm e, iterateFrobenius_add, iterateFrobenius_one,
      ← Ideal.map_map] at hx
    exact ih (h _ _ hx)

private lemma pow_le_frobenius_power {d : ℕ} (y : Fin d → R) (e : ℕ) :
    Ideal.span (Set.range y) ^ (d * p ^ e + 1) ≤
      (Ideal.span (Set.range y)).map (iterateFrobenius R p e) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Fin.cons_self_tail y, Fin.range_cons, Ideal.span_insert, Ideal.map_sup,
      Nat.succ_mul, Nat.add_comm _ (p ^ e), add_assoc]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup ?_ (ih _))
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, iterateFrobenius_def]

-- Take q large enough to absorb the shift c. Every product of dq + 1 generators contains
-- a qth power, so contracting Frobenius takes the resulting inclusion back to the reduction.
private lemma pow_le_reduction
    (h : ∀ (I : Ideal R) (x : R), x ^ p ∈ I.map (frobenius R p) → x ∈ I)
    {d c : ℕ} (y : Fin d → R) (M : Ideal R)
    (hc : ∀ n : ℕ, M ^ (n + c) ≤ Ideal.span (Set.range y) ^ n) :
    M ^ (d + 1) ≤ Ideal.span (Set.range y) := by
  intro x hx
  apply iterate_contraction h _ x c
  apply pow_le_frobenius_power y c
  apply hc
  have hq : c < p ^ c := Nat.lt_pow_self hp.out.one_lt
  have hle : d * p ^ c + 1 + c ≤ (d + 1) * p ^ c := by rw [Nat.succ_mul]; omega
  apply Ideal.pow_le_pow_right hle
  rw [pow_mul]
  exact Ideal.pow_mem_pow hx _

end Frobenius

open Order

private lemma residue_length (R : Type*) [CommRing R] [IsLocalRing R] :
    Module.length R (R ⧸ maximalIdeal R) = 1 :=
  Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr
    (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R)))

private lemma coheight_bound {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [Infinite (ResidueField R)] {p : ℕ} [Fact p.Prime] [CharP R p]
    (h : ∀ (I : Ideal R) (x : R), x ^ p ∈ I.map (frobenius R p) → x ∈ I)
    {d v C : ℕ} (hdv : d ≤ v)
    (hg : ∀ n : ℕ, coheight (maximalIdeal R ^ (n + 1)) ≤ ↑((n + d) ^ d * C))
    (x : Fin v → R) (hx : Ideal.span (Set.range x) = maximalIdeal R) (n : ℕ) :
    coheight (maximalIdeal R ^ (n + 1)) ≤ ↑((n + d).choose d * v.choose d) := by
  obtain ⟨y, z, c, hyz, hc⟩ := Ideal.exists_reduction_of_coheight_le hdv hg x hx
  let J := Ideal.span (Set.range y)
  have hy : J ≤ maximalIdeal R := le_sup_left.trans hyz.le
  have hz : Ideal.span (Set.range z) ≤ maximalIdeal R := le_sup_right.trans hyz.le
  have hz' : Ideal.span (Set.range z) ^ (d + 1) ≤ J :=
    (pow_le_pow_left' hz _).trans (pow_le_reduction h y _ hc)
  have hJ := Ideal.coheight_sup_pow_le_choose z J d
  rw [sup_eq_left.mpr hz', hyz, Nat.add_sub_of_le hdv, Nat.choose_symm hdv,
    ← Module.length_quotient (N := maximalIdeal R), residue_length, mul_one] at hJ
  have hy' := Ideal.coheight_sup_pow_le_choose y ⊥ n
  rw [bot_sup_eq, bot_sup_eq] at hy'
  rw [Nat.cast_mul]
  exact (coheight_anti (pow_le_pow_left' hy _)).trans (hy'.trans (mul_le_mul' le_rfl hJ))

private lemma coheight_baseChange (R S : Type*) [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] [Algebra R S] [Module.Flat R S]
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) (n : ℕ) :
    coheight (maximalIdeal S ^ n) = coheight (maximalIdeal R ^ n) := by
  have : IsLocalHom (algebraMap R S) := ⟨fun a ha => notMem_maximalIdeal.mp fun h =>
    notMem_maximalIdeal.mpr ha (hm ▸ Ideal.mem_map_of_mem _ h)⟩
  rw [← hm, ← Ideal.map_pow, ← Module.length_quotient, ← Module.length_quotient,
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S
      (maximalIdeal R ^ n)).toLinearEquiv.length_eq,
    length_baseChange, hm, residue_length, mul_one]

-- The powers of X have pairwise distinct images modulo the extended maximal ideal.
private lemma infinite_residue (R S : Type*) [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] [Algebra R[X] S] [IsLocalization.AtPrime S ((maximalIdeal R).map C)] :
    Infinite (ResidueField S) := by
  apply Infinite.of_injective (fun n : ℕ => residue S (algebraMap R[X] S (X ^ n)))
  intro i j hij
  by_contra hne
  have h : (X ^ i - X ^ j : R[X]) ∈ (maximalIdeal S).under R[X] := by
    change algebraMap R[X] S _ ∈ maximalIdeal S
    rw [← residue_eq_zero_iff, map_sub, map_sub, sub_eq_zero]
    exact hij
  rw [IsLocalization.AtPrime.under_maximalIdeal S ((maximalIdeal R).map C)] at h
  have h' := Ideal.mem_map_C_iff.mp h i
  simp [coeff_X_pow, hne] at h'

private lemma hilbertSamuel_bound (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {p : ℕ} [hp : Fact p.Prime] [CharP R p] (h : IsFPure R p)
    {d : ℕ} (hd : ringKrullDim R = d) (n : ℕ) :
    (maximalIdeal R).hilbertSamuelFunction R (n + 1) ≤
      (n + d).choose d * (embeddingDimension R).choose d := by
  let P := (maximalIdeal R).map (C : R →+* R[X])
  let S := Localization.AtPrime P
  have hinf : Infinite (ResidueField S) := infinite_residue R S
  have hchar : CharP S p := by
    apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
    rw [← map_natCast (algebraMap R S), CharP.cast_eq_zero R p, map_zero]
  have hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := by
    rw [IsScalarTower.algebraMap_eq R R[X] S, ← Ideal.map_map]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal P S
  have hdv := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [hd] at hdv
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  let x : Fin s.card → R := fun i => s.equivFin.symm i
  have hx : Ideal.span (Set.range x) = maximalIdeal R := by
    rw [← hspan]
    change Ideal.span _ = Ideal.span _
    congr 1
    ext a
    exact ⟨by rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2,
      fun ha => ⟨s.equivFin ⟨a, ha⟩, by simp [x]⟩⟩
  have hxS : Ideal.span (Set.range (algebraMap R S ∘ x)) = maximalIdeal S := by
    rw [Set.range_comp, ← Ideal.map_span, hx, hm]
  obtain ⟨B, hg⟩ := Ideal.exists_coheight_pow_le hd
  have hgS (m : ℕ) : coheight (maximalIdeal S ^ (m + 1)) ≤ ↑((m + d) ^ d * B) := by
    rw [coheight_baseChange R S hm]
    exact hg m
  have hd' : d ≤ s.card := by rw [hs]; exact_mod_cast hdv
  have hb := coheight_bound
    (localization_contraction P.primeCompl S (polynomial_contraction h)) hd' hgS _ hxS n
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  rw [coheight_baseChange R S hm, hs, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at hb
  rw [Ideal.hilbertSamuelFunction_eq_length_quotient, Module.length_quotient]
  exact ENat.toNat_le_of_le_natCast hb

open Filter Topology

/--
Resolved true: Huneke and Watanabe proved that every Noetherian `F`-pure local ring of prime
characteristic with dimension `d` and embedding dimension `v` has multiplicity `e(R) ≤ (v choose
d)`, without the question's equidimensionality hypothesis; AimPL records the problem as answered
positively by Huneke and Watanabe. Source: AimPL: Test ideals and multiplier ideals, Problem 2.45
(K. Schwede), http://aimpl.org/testandmultiplierideals/2/ (remark: answered positively by
Huneke-Watanabe at the AIM workshop); resolution: C. Huneke and K.-i. Watanabe, Upper bound of
multiplicity of F-pure rings, Proc. Amer. Math. Soc. 143 (2015), 5021-5026, arXiv:1310.0584, Theorem
3.1(2): a Noetherian local ring (R, m) of dimension d and embedding dimension v that is F-pure has
e(R) ≤ (v choose d); AimPL records Problem 2.45 as answered positively by Huneke-Watanabe,
https://doi.org/10.1090/proc/12851.
-/
public theorem fPureMultiplicityBound_holds : fPureMultiplicityBound := by
  intro R _ _ _ p _ _ h d hd ε hε
  let B := (embeddingDimension R).choose d
  have hlim : Tendsto (fun n : ℕ => (1 + (d : ℝ) / n) ^ d * B) atTop (𝓝 (B : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ => (d : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((h0.const_add 1).pow d).mul_const (B : ℝ)
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right (B : ℝ) hε)),
    eventually_gt_atTop 0] with n hn hn0
  have hnat : d.factorial * (maximalIdeal R).hilbertSamuelFunction R n ≤ (n + d) ^ d * B := by
    have hm := (maximalIdeal R).hilbertSamuelFunction_monotone R (Nat.le_succ n)
    refine (Nat.mul_le_mul_left _ (hm.trans (hilbertSamuel_bound R h hd n))).trans ?_
    rw [← mul_assoc, ← Nat.ascFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_right _ (Nat.ascFactorial_le_pow_add n d)
  have hn' : (1 + (d : ℝ) / n) ^ d * B < B + ε := hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn0
  calc
    _ ≤ ((n : ℝ) + d) ^ d * B := by exact_mod_cast hnat
    _ = (1 + (d : ℝ) / n) ^ d * B * (n : ℝ) ^ d := by
      rw [mul_right_comm _ (B : ℝ), ← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hn'.le (pow_nonneg hpos.le _)

end MathlibExt.AlgebraicGeometry.FPureMultiplicityBoundAIMAlgebraicGeometryProblem295Wanted

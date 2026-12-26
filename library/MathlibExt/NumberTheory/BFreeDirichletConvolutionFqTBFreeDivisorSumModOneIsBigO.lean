/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
public import MathlibExt.NumberTheory.FunctionField.BFreeConvolution
public import MathlibExt.NumberTheory.FunctionField.KappaPowMoebius
public import MathlibExt.NumberTheory.FunctionField.MonicConvolution
public import MathlibExt.NumberTheory.FunctionField.MonicCount
public import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Counting B-free polynomials in an arithmetic progression

`MetaMathlibExt.bFreeDivisorSumMod_one_isBigO` gives the Euler-product main term and
the error bound for the count of monic B-free polynomials in a reduced class.
-/

open Polynomial UniqueFactorizationMonoid Filter Asymptotics

namespace MetaMathlibExt

@[expose] public section

/-- **B-free divisor sum in an arithmetic progression.** For a field $F$, a function
$\kappa : F[T] \to \mathbb{N}$, natural numbers $h$ and $N$, and $a, m \in F[T]$, the natural
number $\tilde D_{\kappa,h}(N, a, m)$ is the sum of $d_h(f)$ over the monic $B_\kappa$-free
$f \in F[T]$ of degree at most $N$ with $f \equiv a \pmod m$, that is, with $m$ dividing $f - a$.
Here $d_h(f)$ is the number of $h$-tuples of monic polynomials with product $f$, and $f$ is
$B_\kappa$-free when no $P^{\kappa(P)}$ with $P$ monic irreducible divides it. The sum is finite
when $F$ is finite; it is taken to be $0$ if infinitely many of its terms are nonzero.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Section 1, definition of
`D̃_{B_κ,h}(N, a, m)`. -/
public noncomputable def bFreeDivisorSumMod {F : Type*} [Field F] (κ : F[X] → ℕ) (h N : ℕ)
    (a m : F[X]) : ℕ :=
  ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f ∧ m ∣ f - a}, monicDivisorCount h f

section Helpers

private theorem monicDivisorCount_one_local {F : Type*} [Field F] {f : F[X]} (hf : f.Monic) :
    monicDivisorCount 1 f = 1 := by
  let e : {v : Fin 1 → F[X] // (∀ i, (v i).Monic) ∧ ∏ i, v i = f} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => f, fun _ => hf, by simp⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        have hv : v.val 0 = f := by simpa using v.property.2
        simpa [Fin.eq_zero i] using hv.symm
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by simp)

private theorem bFreeDivisorSumMod_eq_card {F : Type*} [Field F] [Finite F]
    (κ : F[X] → ℕ) (N : ℕ) (a m : F[X]) :
    bFreeDivisorSumMod κ 1 N a m =
      Nat.card {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f ∧ m ∣ f - a} := by
  classical
  have hS : {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f ∧ m ∣ f - a}.Finite :=
    (finite_monics N).subset fun _ hf => ⟨hf.1, hf.2.1⟩
  rw [bFreeDivisorSumMod, finsum_mem_eq_finite_toFinset_sum _ hS]
  change _ = Nat.card {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f ∧ m ∣ f - a}
  rw [Nat.card_eq_card_finite_toFinset hS]
  simpa using Finset.sum_congr rfl (fun f hf =>
    monicDivisorCount_one_local ((hS.mem_toFinset.mp hf).1))

private theorem monic_count_real {F : Type*} [Field F] [Fintype F] (N : ℕ) :
    (Nat.card {f : F[X] // f.Monic ∧ f.natDegree ≤ N} : ℝ) =
      ((Fintype.card F : ℝ) ^ (N + 1) - 1) / (Fintype.card F - 1) := by
  exact_mod_cast monic_count_natDegree_le (F := F) N

private abbrev SievePrime {F : Type*} [Field F] (m : F[X]) :=
  {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m}

private noncomputable def sievePrimeWeight {F : Type*} [Field F] [Fintype F] {m : F[X]}
    (κ : F[X] → ℕ) (s : ℝ) (P : SievePrime m) : ℝ :=
  (Fintype.card F : ℝ) ^ (-s * (κ P * P.val.natDegree : ℕ))

private theorem summable_sievePrimeWeight {F : Type*} [Field F] [Fintype F] {m : F[X]}
    (κ : F[X] → ℕ) {s : ℝ} (hs : 0 < s) (hsk : 1 < s * (kappaMin κ : ℝ)) :
    Summable (sievePrimeWeight (m := m) κ s) :=
  (summable_primeWeight κ hs hsk).comp_injective
    (i := fun P : SievePrime m =>
      (⟨P.val, P.property.1, P.property.2.1⟩ : {P : F[X] // P.Monic ∧ Irreducible P}))
    fun _ _ h => Subtype.ext (congrArg
      (Subtype.val : {P : F[X] // P.Monic ∧ Irreducible P} → F[X]) h)

private theorem summable_subsetWeight {F : Type*} [Field F] [Fintype F] {m : F[X]}
    (κ : F[X] → ℕ) {s : ℝ} (hs : 0 < s) (hsk : 1 < s * (kappaMin κ : ℝ)) :
    Summable fun t : Finset (SievePrime m) =>
      ∏ P ∈ t, sievePrimeWeight κ s P :=
  summable_finsetProd_of_summable_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
    (summable_sievePrimeWeight (m := m) κ hs hsk)

private theorem eulerProduct_eq_tsum {F : Type*} [Field F] [Fintype F] {m : F[X]}
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) :
    ∏' P : {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m},
        (1 - 1 / fqNorm (P : F[X]) ^ κ P) =
      ∑' t : Finset (SievePrime m),
        ∏ P ∈ t, -sievePrimeWeight κ 1 P := by
  have hk : 1 < (1 : ℝ) * (kappaMin κ : ℝ) := by
    have h := kappaMin_ge_two κ hκ
    exact_mod_cast (show 1 < 1 * kappaMin κ by omega)
  have hsum := summable_sievePrimeWeight (m := m) κ (s := 1) zero_lt_one hk
  have hnorm : Summable fun P : SievePrime m => ‖-sievePrimeWeight κ 1 P‖ := by
    convert hsum using 1
    funext P
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg]
    exact Real.rpow_nonneg (by positivity) _
  have heq (P : SievePrime m) :
      1 - 1 / fqNorm P.val ^ κ P = 1 + -sievePrimeWeight κ 1 P := by
    have hq : 0 < (Fintype.card F : ℝ) := by positivity
    simp only [fqNorm, ite_eq_right P.property.1.ne_zero, sievePrimeWeight, neg_mul, one_mul,
      Real.rpow_neg hq.le, Real.rpow_natCast, one_div, sub_eq_add_neg]
    rw [mul_comm (κ P) P.val.natDegree, pow_mul]
  simp_rw [heq]
  exact tprod_one_add (summable_finsetProd_of_summable_norm hnorm)

private noncomputable def subsetDegree {F : Type*} [Field F] {m : F[X]} (κ : F[X] → ℕ)
    (t : Finset (SievePrime m)) : ℕ :=
  ∑ P ∈ t, κ P * P.val.natDegree

private noncomputable def subsetProduct {F : Type*} [Field F] {m : F[X]} (κ : F[X] → ℕ)
    (t : Finset (SievePrime m)) : F[X] :=
  ∏ P ∈ t, P.val ^ κ P

private theorem subsetProduct_monic {F : Type*} [Field F] {m : F[X]} (κ : F[X] → ℕ)
    (t : Finset (SievePrime m)) :
    (subsetProduct κ t).Monic :=
  monic_prod_of_monic t _ fun P _ => P.property.1.pow _

private theorem subsetProduct_degree {F : Type*} [Field F] {m : F[X]} (κ : F[X] → ℕ)
    (t : Finset (SievePrime m)) :
    (subsetProduct κ t).natDegree = subsetDegree κ t := by
  rw [subsetProduct, natDegree_prod t _ (fun P _ => pow_ne_zero _ P.property.1.ne_zero)]
  simp only [subsetDegree, natDegree_pow]

private theorem subsetWeight_eq_rpow {F : Type*} [Field F] [Fintype F] {m : F[X]}
    (κ : F[X] → ℕ) (s : ℝ) (t : Finset (SievePrime m)) :
    ∏ P ∈ t, sievePrimeWeight κ s P =
      (Fintype.card F : ℝ) ^ (-s * (subsetDegree κ t : ℝ)) := by
  simp only [sievePrimeWeight, subsetDegree, Nat.cast_sum, Finset.mul_sum]
  rw [← Real.rpow_sum_of_pos (by positivity)]

private theorem subsetProduct_dvd_iff {F : Type*} [Field F] {m : F[X]} (κ : F[X] → ℕ)
    (t : Finset (SievePrime m)) (f : F[X]) :
    subsetProduct κ t ∣ f ↔ ∀ P ∈ t, P.val ^ κ P ∣ f := by
  constructor
  · intro h P hP
    have hp : P.val ^ κ P ∣ ∏ Q ∈ t, Q.val ^ κ Q := Finset.dvd_prod_of_mem _ hP
    exact hp.trans h
  · apply Finset.prod_dvd_of_isRelPrime
    intro P _ Q _ hPQ
    apply IsRelPrime.pow
    apply P.property.2.1.isRelPrime_iff_not_dvd.mpr
    intro hd
    exact hPQ (Subtype.ext (eq_of_monic_of_associated P.property.1 Q.property.1
      (P.property.2.1.associated_of_dvd Q.property.2.1 hd)))

private theorem subsetProduct_coprime {F : Type*} [Field F] {m : F[X]}
    (κ : F[X] → ℕ) (t : Finset (SievePrime m)) :
    IsCoprime (subsetProduct κ t) m := by
  apply IsCoprime.prod_left
  intro P _
  exact ((P.property.2.1.isCoprime_or_dvd m).resolve_right P.property.2.2).pow_left

/-- Two compatible divisibility conditions give one residue class modulo the product. -/
private theorem exists_progression_remainder {F : Type*} [Field F] {D M a : F[X]}
    (hD : D.Monic) (hM : M.Monic) (hDM : IsCoprime D M) :
    ∃ r : F[X], r.degree < (D * M).degree ∧
      ∀ f : F[X], (D ∣ f) ∧ (M ∣ f - a) ↔ D * M ∣ f - r := by
  obtain ⟨u, v, huv⟩ := hDM
  let b := a * u * D
  let r := b %ₘ (D * M)
  have hDb : D ∣ b := dvd_mul_left _ _
  have hMb : M ∣ b - a := by
    refine ⟨-a * v, ?_⟩
    calc
      b - a = a * (u * D + v * M) - a - a * (v * M) := by dsimp [b]; ring
      _ = M * (-a * v) := by rw [huv]; ring
  have hbr : D * M ∣ b - r := (dvd_sub_comm.mp (dvd_modByMonic_sub b (D * M)))
  refine ⟨r, degree_modByMonic_lt _ (hD.mul hM), fun f => ?_⟩
  have hshift : (D * M ∣ f - b) ↔ D * M ∣ f - r := by
    apply dvd_iff_dvd_of_dvd_sub
    rwa [show (f - b) - (f - r) = -(b - r) by ring, dvd_neg]
  rw [← hshift]
  have hleft : (D ∣ f) ↔ D ∣ f - b := by
    apply dvd_iff_dvd_of_dvd_sub
    rwa [show f - (f - b) = b by ring]
  have hright : (M ∣ f - a) ↔ M ∣ f - b := by
    apply dvd_iff_dvd_of_dvd_sub
    rwa [show (f - a) - (f - b) = b - a by ring]
  rw [hleft, hright]
  exact ⟨fun h => (show IsCoprime D M from ⟨u, v, huv⟩).mul_dvd h.1 h.2,
    fun h => ⟨(dvd_mul_right D M).trans h, (dvd_mul_left M D).trans h⟩⟩

private noncomputable def geometricCount (q : ℝ) (N d : ℕ) : ℝ :=
  if d ≤ N then (q ^ (N - d + 1) - 1) / (q - 1) else 0

/-- Above the modulus degree, division gives a monic quotient of the complementary degree.
Below it, at most the remainder itself can occur. -/
private theorem progression_count {F : Type*} [Field F] [Fintype F] {b r : F[X]}
    (hb : b.Monic) (hr : r.degree < b.degree) (N : ℕ) :
    ∃ c : ℕ, c ≤ 1 ∧
      (Nat.card {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ b ∣ f - r} : ℝ) =
        geometricCount (Fintype.card F) N b.natDegree + c := by
  classical
  let A := {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ b ∣ f - r}
  let : Finite A := (finite_monics (F := F) N).subset
    (t := {f | f.Monic ∧ f.natDegree ≤ N ∧ b ∣ f - r}) (fun _ hf => ⟨hf.1, hf.2.1⟩)
  let High := {f : A // b.natDegree ≤ f.val.natDegree}
  let Low := {f : A // ¬ b.natDegree ≤ f.val.natDegree}
  have hrem (f : A) : f.val %ₘ b = r :=
    (modByMonic_eq_of_dvd_sub hb f.property.2.2).trans ((modByMonic_eq_self_iff hb).mpr hr)
  have hlow : Nat.card Low ≤ 1 := by
    have heq (x : Low) : x.val.val = r :=
      ((modByMonic_eq_self_iff hb).mpr
        (degree_lt_degree (Nat.lt_of_not_ge x.property))).symm.trans (hrem x.val)
    have hi : Function.Injective (fun _ : Low => ()) :=
      fun f g _ => Subtype.ext (Subtype.ext ((heq f).trans (heq g).symm))
    simpa using Nat.card_le_card_of_injective _ hi
  refine ⟨Nat.card Low, hlow, ?_⟩
  change (Nat.card A : ℝ) = _
  rw [← Nat.card_congr (Equiv.sumCompl (fun f : A => b.natDegree ≤ f.val.natDegree)),
    Nat.card_sum, Nat.cast_add]
  congr 1
  change (Nat.card High : ℝ) = _
  unfold geometricCount
  by_cases hd : b.natDegree ≤ N
  · rw [ite_eq_left hd]
    let e : {g : F[X] // g.Monic ∧ g.natDegree ≤ N - b.natDegree} ≃ High :=
      { toFun := fun g => by
          have hmul := natDegree_mul hb.ne_zero g.property.1.ne_zero
          have hdeg : r.degree < (b * g.val).degree := hr.trans_le (by
            rw [degree_eq_natDegree hb.ne_zero,
              degree_eq_natDegree (mul_ne_zero hb.ne_zero g.property.1.ne_zero), hmul]
            exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
          have heq := natDegree_add_eq_left_of_degree_lt hdeg
          refine ⟨⟨b * g.val + r, (hb.mul g.property.1).add_of_left hdeg, ?_,
            by simpa only [add_sub_cancel_right] using dvd_mul_right b g.val⟩, ?_⟩
          · rw [heq, hmul]
            have := g.property.2
            omega
          · rw [heq, hmul]
            omega
        invFun := fun f => by
          have hdeg : b.degree ≤ f.val.val.degree := by
            rw [degree_eq_natDegree hb.ne_zero, degree_eq_natDegree f.val.property.1.ne_zero]
            exact WithBot.coe_le_coe.mpr f.property
          refine ⟨f.val.val /ₘ b, ?_, ?_⟩
          · rw [Monic, leadingCoeff_divByMonic_of_monic hb hdeg]
            exact f.val.property.1
          · rw [natDegree_divByMonic _ hb]
            exact Nat.sub_le_sub_right f.val.property.2.1 _
        left_inv := fun g => Subtype.ext
          (div_modByMonic_unique g.val r hb ⟨add_comm _ _, hr⟩).1
        right_inv := fun f => Subtype.ext (Subtype.ext (by
          dsimp
          calc
            b * (f.val.val /ₘ b) + r = f.val.val %ₘ b + b * (f.val.val /ₘ b) :=
              (add_comm _ _).trans (congrArg (· + b * (f.val.val /ₘ b)) (hrem f.val).symm)
            _ = f.val.val := modByMonic_add_div _ _)) }
    rw [← Nat.card_congr e]
    exact monic_count_real _
  · rw [ite_eq_right hd]
    have : IsEmpty High := ⟨fun f => hd (f.property.trans f.val.property.2.1)⟩
    simp

private noncomputable def multipleCount {F : Type*} [Field F] (D a m : F[X]) (N : ℕ) : ℕ :=
  Nat.card {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ m ∣ f - a ∧ D ∣ f}

private theorem multipleCount_eq_zero {F : Type*} [Field F] {D a m : F[X]} {N : ℕ}
    (hd : ¬ D.natDegree ≤ N) : multipleCount D a m N = 0 := by
  have : IsEmpty {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ m ∣ f - a ∧ D ∣ f} :=
    ⟨fun f => hd ((natDegree_le_of_dvd f.property.2.2.2 f.property.1.ne_zero).trans
      f.property.2.1)⟩
  simp [multipleCount]

private theorem multipleCount_decompose {F : Type*} [Field F] [Fintype F]
    {D a m : F[X]} (hD : D.Monic) (hm : m ≠ 0) (hc : IsCoprime D m) (N : ℕ) :
    ∃ c : ℕ, c ≤ 1 ∧
      (multipleCount D a m N : ℝ) =
        geometricCount (Fintype.card F) N (D.natDegree + m.natDegree) + c := by
  classical
  have hM := monic_normalize hm
  have hc' : IsCoprime D (normalize m) :=
    hc.of_isCoprime_of_dvd_right (normalize_dvd_iff.mpr dvd_rfl)
  obtain ⟨r, hr, hiff⟩ := exists_progression_remainder (a := a) hD hM hc'
  have hset : {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ m ∣ f - a ∧ D ∣ f} =
      {f : F[X] | f.Monic ∧ f.natDegree ≤ N ∧ D * normalize m ∣ f - r} := by
    ext f
    simp only [Set.mem_ofPred_eq, ← hiff f, normalize_dvd_iff, and_comm (a := D ∣ f)]
  unfold multipleCount
  change ∃ c : ℕ, c ≤ 1 ∧ (_ : ℝ) = _
  rw [show (Nat.card {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ m ∣ f - a ∧ D ∣ f}) =
    Nat.card {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ D * normalize m ∣ f - r} from
      congrArg (fun S : Set F[X] => Nat.card S) hset]
  simpa only [natDegree_mul hD.ne_zero hM.ne_zero, natDegree_normalize] using
    progression_count (hD.mul hM) hr N

private noncomputable def primesUpTo {F : Type*} [Field F] [Finite F] {m : F[X]} (N : ℕ) :
    Finset (SievePrime m) := by
  classical
  exact (finite_monics (F := F) N).toFinset.subtype (fun P => P.Monic ∧ Irreducible P ∧ ¬ P ∣ m)

private theorem mem_primesUpTo {F : Type*} [Field F] [Finite F] {m : F[X]} (N : ℕ)
    (P : SievePrime m) :
    P ∈ primesUpTo N ↔ P.val.natDegree ≤ N := by
  classical
  simp only [primesUpTo, Finset.mem_subtype, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, P.property.1, true_and]

private noncomputable def sieveSubsets {F : Type*} [Field F] [Finite F] {m : F[X]}
    (κ : F[X] → ℕ) (N : ℕ) : Finset (Finset (SievePrime m)) :=
  open scoped Classical in
  (primesUpTo (m := m) N).powerset.filter (fun t => subsetDegree κ t ≤ N)

private theorem mem_sieveSubsets {F : Type*} [Field F] [Finite F] {m : F[X]}
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) (N : ℕ)
    (t : Finset (SievePrime m)) :
    t ∈ sieveSubsets κ N ↔ subsetDegree κ t ≤ N := by
  classical
  simp only [sieveSubsets, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun hd => ⟨?_, hd⟩⟩
  intro P hP
  rw [mem_primesUpTo]
  have hmul : P.val.natDegree ≤ κ P * P.val.natDegree := by
    nlinarith [hκ P P.property.1 P.property.2.1]
  have hsum : κ P * P.val.natDegree ≤ subsetDegree κ t :=
    Finset.single_le_sum (f := fun Q : SievePrime m =>
      κ Q * Q.val.natDegree)
      (fun _ _ => Nat.zero_le _) hP
  exact (hmul.trans hsum).trans hd

private theorem bFree_iff_primesUpTo {F : Type*} [Field F] [Finite F] {m : F[X]}
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P)
    (N : ℕ) {a f : F[X]} (ham : IsCoprime a m) (hf : f.Monic) (hd : f.natDegree ≤ N)
    (hfa : m ∣ f - a) :
    IsBFree κ f ↔ ∀ P ∈ primesUpTo (m := m) N, ¬ P.val ^ κ P ∣ f := by
  constructor
  · exact fun h P _ => h P P.property.1 P.property.2.1
  · intro h P hm hp hpf
    have hPf : P ∣ f := (dvd_pow_self P (by
      have := hκ P hm hp
      omega)).trans hpf
    have hnot : ¬ P ∣ m := by
      intro hPm
      have hPa : P ∣ a := by
        simpa only [sub_sub_cancel] using dvd_sub hPf (hPm.trans hfa)
      exact hp.not_isUnit (ham.isUnit_of_dvd' hPa hPm)
    have hdeg := (natDegree_le_of_dvd hPf hf.ne_zero).trans hd
    exact h ⟨P, hm, hp, hnot⟩ ((mem_primesUpTo N _).mpr hdeg) hpf

private theorem bFreeDivisorSumMod_eq_sieve {F : Type*} [Field F] [Finite F] {m : F[X]}
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P)
    {a : F[X]} (ham : IsCoprime a m) (N : ℕ) :
    (bFreeDivisorSumMod κ 1 N a m : ℝ) =
      ∑ t ∈ sieveSubsets (m := m) κ N, (-1 : ℝ) ^ t.card *
        (multipleCount (subsetProduct κ t) a m N : ℝ) := by
  classical
  let M := {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ m ∣ f - a}
  let : Fintype M := ((finite_monics (F := F) N).subset
    (t := {f | f.Monic ∧ f.natDegree ≤ N ∧ m ∣ f - a}) (fun _ hf => ⟨hf.1, hf.2.1⟩)).fintype
  let S (P : SievePrime m) : Finset M :=
    Finset.univ.filter (fun f => P.val ^ κ P ∣ f.val)
  have hleft :
      (∑ f ∈ (primesUpTo (m := m) N).inf (fun P => (S P)ᶜ), (1 : ℝ)) =
        (bFreeDivisorSumMod κ 1 N a m : ℝ) := by
    rw [bFreeDivisorSumMod_eq_card]
    let e : {f : M // f ∈ (primesUpTo (m := m) N).inf (fun P => (S P)ᶜ)} ≃
        {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ IsBFree κ f ∧ m ∣ f - a} :=
      { toFun := fun f => ⟨f.val.val, f.val.property.1, f.val.property.2.1,
          (bFree_iff_primesUpTo κ hκ N ham f.val.property.1 f.val.property.2.1
            f.val.property.2.2).mpr (by
              simpa only [Finset.mem_inf, Finset.mem_compl, S, Finset.mem_filter,
                Finset.mem_univ, true_and] using f.property), f.val.property.2.2⟩
        invFun := fun f => ⟨⟨f.val, f.property.1, f.property.2.1, f.property.2.2.2⟩, by
          simpa only [Finset.mem_inf, Finset.mem_compl, S, Finset.mem_filter,
            Finset.mem_univ, true_and] using
            (bFree_iff_primesUpTo κ hκ N ham f.property.1 f.property.2.1
              f.property.2.2.2).mp f.property.2.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Nat.card_congr e]
    congr 1
    exact ((Nat.card_eq_fintype_card).trans
      (Fintype.card_coe ((primesUpTo (m := m) N).inf (fun P => (S P)ᶜ)))).symm
  have hright (t : Finset (SievePrime m)) :
      (∑ f ∈ t.inf S, (1 : ℝ)) =
        (multipleCount (subsetProduct κ t) a m N : ℝ) := by
    let e : {f : M // f ∈ t.inf S} ≃
        {f : F[X] // f.Monic ∧ f.natDegree ≤ N ∧ m ∣ f - a ∧ subsetProduct κ t ∣ f} :=
      { toFun := fun f => ⟨f.val.val, f.val.property.1, f.val.property.2.1, f.val.property.2.2,
          (subsetProduct_dvd_iff κ t f.val.val).mpr (by
            simpa only [Finset.mem_inf, S, Finset.mem_filter, Finset.mem_univ,
              true_and] using f.property)⟩
        invFun := fun f => ⟨⟨f.val, f.property.1, f.property.2.1, f.property.2.2.1⟩, by
          simpa only [Finset.mem_inf, S, Finset.mem_filter, Finset.mem_univ,
            true_and] using (subsetProduct_dvd_iff κ t f.val).mp f.property.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [multipleCount, ← Nat.card_congr e]
    congr 1
    exact ((Nat.card_eq_fintype_card).trans (Fintype.card_coe (t.inf S))).symm
  rw [← hleft, Finset.inclusion_exclusion_sum_inf_compl]
  simp_rw [hright]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [sieveSubsets, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : subsetDegree κ t ≤ N
  · simp [ht]
  · have hz : multipleCount (subsetProduct κ t) a m N = 0 :=
      multipleCount_eq_zero (by rwa [subsetProduct_degree])
    simp [ht, hz]

private theorem sieveTerm_error_le {q s : ℝ} (hq : 1 < q) (hs0 : 0 < s) (hs1 : s < 1)
    (N d : ℕ) :
    |(if d ≤ N then (q ^ (N - d + 1) - 1) / (q - 1) else 0) -
        q ^ N / (1 - 1 / q) * q ^ (-(d : ℝ))| ≤
      q / (q - 1) * q ^ (s * (N : ℝ)) * q ^ (-s * (d : ℝ)) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hden : 1 - 1 / q = (q - 1) / q := by field_simp
  have hmain : q ^ N / (1 - 1 / q) * q ^ (-(d : ℝ)) =
      q / (q - 1) * q ^ ((N : ℝ) - d) := by
    rw [hden, div_div_eq_mul_div, ← Real.rpow_natCast, Real.rpow_sub hq0,
      Real.rpow_neg hq0.le]
    ring
  have hweight : q ^ (s * (N : ℝ)) * q ^ (-s * (d : ℝ)) =
      q ^ (s * ((N : ℝ) - d)) := by
    rw [← Real.rpow_add hq0]
    congr 1
    ring
  rw [hmain, mul_assoc, hweight]
  by_cases hd : d ≤ N
  · rw [ite_eq_left hd]
    have hpow : q ^ (N - d + 1) = q * q ^ ((N : ℝ) - d) := by
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_sub hd,
        Real.rpow_add hq0, Real.rpow_one]
      ring
    rw [hpow]
    have hcancel : (q * q ^ ((N : ℝ) - d) - 1) / (q - 1) -
        q / (q - 1) * q ^ ((N : ℝ) - d) = -(1 / (q - 1)) := by ring
    rw [hcancel, abs_neg, abs_of_pos (one_div_pos.mpr hq1)]
    have hge : 1 ≤ q ^ (s * ((N : ℝ) - d)) := by
      apply Real.one_le_rpow hq.le
      have hd' : (d : ℝ) ≤ N := by exact_mod_cast hd
      exact mul_nonneg hs0.le (sub_nonneg.mpr hd')
    have hqdiv : 1 / (q - 1) ≤ q / (q - 1) :=
      div_le_div_of_nonneg_right hq.le hq1.le
    exact hqdiv.trans (le_mul_of_one_le_right (div_nonneg hq0.le hq1.le) hge)
  · rw [ite_eq_right hd, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (div_nonneg hq0.le hq1.le) (Real.rpow_nonneg hq0.le _))]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hq0.le hq1.le)
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have hd' : (N : ℝ) < d := by exact_mod_cast Nat.lt_of_not_ge hd
    nlinarith

private theorem multipleCount_error_le {F : Type*} [Field F] [Fintype F]
    {D a m : F[X]} (hD : D.Monic) (hm : m ≠ 0) (hc : IsCoprime D m)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (N : ℕ) :
    let q : ℝ := Fintype.card F
    |(multipleCount D a m N : ℝ) -
        q ^ N / ((1 - 1 / q) * fqNorm m) * q ^ (-(D.natDegree : ℝ))| ≤
      (1 + q / (q - 1)) * q ^ (s * (N : ℝ)) * q ^ (-s * (D.natDegree : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    change 1 < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := zero_lt_one.trans hq
  let d := D.natDegree
  let e := d + m.natDegree
  change |(multipleCount D a m N : ℝ) -
      q ^ N / ((1 - 1 / q) * fqNorm m) * q ^ (-(d : ℝ))| ≤ _
  have heq : q ^ N / ((1 - 1 / q) * fqNorm m) * q ^ (-(d : ℝ)) =
      q ^ N / (1 - 1 / q) * q ^ (-(e : ℝ)) := by
    rw [fqNorm, ite_eq_right hm]
    change q ^ N / ((1 - 1 / q) * q ^ m.natDegree) * q ^ (-(d : ℝ)) = _
    rw [show -(e : ℝ) = -(m.natDegree : ℝ) + -(d : ℝ) by simp [e],
      Real.rpow_add hq0, Real.rpow_neg hq0.le (m.natDegree : ℝ), Real.rpow_natCast,
      div_mul_eq_div_div, div_eq_mul_inv (q ^ N / (1 - 1 / q)), mul_assoc]
  rw [heq]
  let w := q ^ (s * (N : ℝ)) * q ^ (-s * (d : ℝ))
  have hw : 0 ≤ w := by positivity
  have hbound : |geometricCount q N e - q ^ N / (1 - 1 / q) * q ^ (-(e : ℝ))| ≤
      q / (q - 1) * w := by
    refine (sieveTerm_error_le hq hs0 hs1 N e).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hq0.le (sub_nonneg.mpr hq.le))
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hq0.le _)
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hs0.le)
    exact_mod_cast (Nat.le_add_right d m.natDegree)
  rw [mul_assoc]
  change _ ≤ (1 + q / (q - 1)) * w
  by_cases hd : d ≤ N
  · obtain ⟨c, hc₀, hcount⟩ := multipleCount_decompose (a := a) hD hm hc N
    have hw₁ : 1 ≤ w := by
      dsimp [w]
      rw [← Real.rpow_add hq0]
      apply Real.one_le_rpow hq.le
      have hd' : (d : ℝ) ≤ N := by exact_mod_cast hd
      nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hd')]
    have hc' : (c : ℝ) ≤ w := (by exact_mod_cast hc₀ : (c : ℝ) ≤ 1).trans hw₁
    rw [hcount, show geometricCount q N e + (c : ℝ) -
        q ^ N / (1 - 1 / q) * q ^ (-(e : ℝ)) =
        (geometricCount q N e - q ^ N / (1 - 1 / q) * q ^ (-(e : ℝ))) + c by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show (0 : ℝ) ≤ c by positivity)]
    linarith
  · have he : ¬ e ≤ N := fun h => hd ((Nat.le_add_right d _).trans h)
    rw [multipleCount_eq_zero hd, Nat.cast_zero]
    rw [geometricCount, ite_eq_right he] at hbound
    exact hbound.trans (by linarith)

private theorem bFreeDivisorSumMod_error_isBigO {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P)
    {a m : F[X]} (hm : m ≠ 0) (ham : IsCoprime a m)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hsk : 1 < s * (kappaMin κ : ℝ)) :
    (fun N : ℕ => (bFreeDivisorSumMod κ 1 N a m : ℝ) -
        (Fintype.card F : ℝ) ^ N / ((1 - 1 / (Fintype.card F : ℝ)) * fqNorm m) *
          ∏' P : {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m},
            (1 - 1 / fqNorm (P : F[X]) ^ κ P))
      =O[atTop] fun N : ℕ => (Fintype.card F : ℝ) ^ (s * N) := by
  classical
  let q : ℝ := Fintype.card F
  let w (t : Finset (SievePrime m)) :=
    ∏ P ∈ t, sievePrimeWeight κ s P
  have hw : Summable w := summable_subsetWeight κ hs0 hsk
  let v (t : Finset (SievePrime m)) :=
    ∏ P ∈ t, -sievePrimeWeight κ 1 P
  have hv : Summable v := by
    apply summable_finsetProd_of_summable_norm
    have hk : 1 < (1 : ℝ) * (kappaMin κ : ℝ) := by
      have h := kappaMin_ge_two κ hκ
      exact_mod_cast (show 1 < 1 * kappaMin κ by omega)
    convert summable_sievePrimeWeight (m := m) κ (s := 1) zero_lt_one hk using 1
    funext P
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg]
    exact Real.rpow_nonneg (by positivity) _
  apply IsBigO.of_bound ((1 + q / (q - 1)) * ∑' t, w t)
  filter_upwards [] with N
  let A (t : Finset (SievePrime m)) :=
    (-1 : ℝ) ^ t.card *
      (multipleCount (subsetProduct κ t) a m N : ℝ)
  have ha0 (t) (ht : t ∉ sieveSubsets (m := m) κ N) : A t = 0 := by
    have hd := (mem_sieveSubsets κ hκ N t).not.mp ht
    have hz : multipleCount (subsetProduct κ t) a m N = 0 :=
      multipleCount_eq_zero (by rwa [subsetProduct_degree])
    simp [A, hz]
  have ha : Summable A := summable_of_ne_finset_zero ha0
  have hasum : ∑' t, A t = (bFreeDivisorSumMod κ 1 N a m : ℝ) := by
    rw [tsum_eq_sum ha0, bFreeDivisorSumMod_eq_sieve κ hκ ham N]
  let c := q ^ N / ((1 - 1 / q) * fqNorm m)
  have hbound (t) : ‖A t - c * v t‖ ≤
      ((1 + q / (q - 1)) * q ^ (s * (N : ℝ))) * w t := by
    change |A t - c * v t| ≤ _
    dsimp [A, v, c]
    rw [Finset.prod_neg, subsetWeight_eq_rpow κ 1 t]
    simp only [neg_mul, one_mul]
    rw [show q ^ N / ((1 - 1 / q) * fqNorm m) *
        ((-1 : ℝ) ^ t.card * q ^ (-(subsetDegree κ t : ℝ))) =
        (-1 : ℝ) ^ t.card * (q ^ N / ((1 - 1 / q) * fqNorm m) *
          q ^ (-(subsetDegree κ t : ℝ))) by ring,
      ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    dsimp only [w]
    rw [subsetWeight_eq_rpow]
    simpa only [subsetProduct_degree] using
      multipleCount_error_le (a := a) (subsetProduct_monic κ t) hm
        (subsetProduct_coprime κ t) hs0 hs1 N
  have hdom : Summable fun t => ((1 + q / (q - 1)) * q ^ (s * (N : ℝ))) * w t :=
    hw.mul_left _
  have hnorm : Summable fun t => ‖A t - c * v t‖ :=
    hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  rw [eulerProduct_eq_tsum (m := m) κ hκ]
  change ‖(bFreeDivisorSumMod κ 1 N a m : ℝ) - c * ∑' t, v t‖ ≤ _
  rw [← hasum, ← hv.tsum_mul_left c, ← ha.tsum_sub (hv.mul_left c)]
  calc
    _ ≤ ∑' t, ‖A t - c * v t‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' t, ((1 + q / (q - 1)) * q ^ (s * (N : ℝ))) * w t :=
      hnorm.tsum_le_tsum hbound hdom
    _ = ((1 + q / (q - 1)) * ∑' t, w t) * ‖q ^ (s * (N : ℝ))‖ := by
      rw [hw.tsum_mul_left, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      ring

end Helpers

/-- **Asymptotic count of B-free polynomials in an arithmetic progression.** Let $F$ be a finite
field with $q$ elements, write $|f| = q^{\deg f}$ for nonzero $f \in F[T]$, and let $\kappa$
assign a natural number to each polynomial in $F[T]$, with $\kappa(P) \ge 2$ for every monic
irreducible $P$; let $\kappa_{\min}$ be the minimum of $\kappa(P)$ over the monic irreducible $P$.
Let $m \ne 0$ and $a$ be polynomials in $F[T]$ with $a$ coprime to $m$, and let
$\tilde D_{\kappa,1}(N, a, m)$ be the sum of $d_1(f)$ (which is $1$ for monic $f$) over the monic
$B_\kappa$-free $f$ of degree at most $N$ with $f \equiv a \pmod m$, where $f$ is $B_\kappa$-free
when no $P^{\kappa(P)}$ with $P$ monic irreducible divides it. Then for every $\varepsilon > 0$,
$$
\tilde D_{\kappa,1}(N, a, m) -
\frac{q^N}{(1 - 1/q) \, |m|} \prod_{P \nmid m} \bigl(1 - |P|^{-\kappa(P)}\bigr) =
O\bigl(q^{(1/\kappa_{\min} + \varepsilon) N}\bigr)
$$
as $N \to \infty$, the product running over the monic irreducible $P$ not dividing $m$.

The paper's statement does not list the hypothesis $m \ne 0$; it is implicit, since $m$ is the
modulus of a progression.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Theorem 3, first formula
(`integers-2026-A80-thm-3`). -/
public theorem bFreeDivisorSumMod_one_isBigO {F : Type*} [Field F] [Fintype F]
    (κ : F[X] → ℕ) (hκ : ∀ P : F[X], P.Monic → Irreducible P → 2 ≤ κ P) {a m : F[X]}
    (hm : m ≠ 0) (ham : IsCoprime a m) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (bFreeDivisorSumMod κ 1 N a m : ℝ) -
        (Fintype.card F : ℝ) ^ N / ((1 - 1 / (Fintype.card F : ℝ)) * fqNorm m) *
          ∏' P : {P : F[X] // P.Monic ∧ Irreducible P ∧ ¬ P ∣ m},
            (1 - 1 / fqNorm (P : F[X]) ^ κ P))
      =O[atTop] fun N : ℕ => (Fintype.card F : ℝ) ^ ((1 / (kappaMin κ : ℝ) + ε) * N)
    := by
  have hk : (2 : ℝ) ≤ kappaMin κ := by exact_mod_cast kappaMin_ge_two κ hκ
  have hk0 : (0 : ℝ) < kappaMin κ := by linarith
  have hrec_le : 1 / (kappaMin κ : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hk0).mpr
    linarith
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  let s := 1 / (kappaMin κ : ℝ) + δ / 2
  have hs0 : 0 < s := add_pos (div_pos zero_lt_one hk0) (by positivity)
  have hs1 : s < 1 := by
    have hδle : δ ≤ 1 / 2 := min_le_right _ _
    dsimp [s]
    linarith
  have hsk : 1 < s * (kappaMin κ : ℝ) := by
    have hrec := one_div_mul_cancel hk0.ne'
    dsimp [s]
    nlinarith [mul_pos hδ hk0]
  refine (bFreeDivisorSumMod_error_isBigO κ hκ hm ham hs0 hs1 hsk).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [] with N
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  apply Real.rpow_le_rpow_of_exponent_le (by
    exact_mod_cast (Fintype.one_lt_card (α := F)).le)
  have hsle : s ≤ 1 / (kappaMin κ : ℝ) + ε := by
    have hδle : δ ≤ ε := min_le_left _ _
    dsimp [s]
    linarith
  exact mul_le_mul_of_nonneg_right hsle (Nat.cast_nonneg N)


end

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.PrimeCounting.ResidueClass
import Mathlib.Data.Int.CardIntervalMod
import MathlibExt.NumberTheory.PrimeCounting.SquarefreeTotient
import MathlibExt.NumberTheory.SelbergSieve

/-!
# The pointwise short-interval Brun–Titchmarsh inequality

J. H. van Lint and H.-E. Richert, *On primes in arithmetic progressions*,
Acta Arithmetica **11** (1965), 209–216, doi:10.4064/aa-11-2-209-216, §4.
The proof is adapted from an earlier formalization of the paper.
-/

namespace BrunTitchmarshShortInterval

noncomputable section

private theorem primeCountingMod_eq_card_filter (X q a : ℕ) :
    Nat.primeCountingMod X q a
      = ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % q = a % q)).card := by
  rw [Nat.primeCountingMod_eq_card_filter_range]
  apply congrArg Finset.card
  apply Finset.ext
  intro p
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hle, hpr, hmod⟩
    exact ⟨⟨hpr.one_le, hle⟩, hpr, hmod⟩
  · rintro ⟨⟨_, hle⟩, hpr, hmod⟩
    exact ⟨hle, hpr, hmod⟩

private def deltaPrimeCount (X Y k l : ℕ) : ℕ :=
  Nat.primeCountingMod X k l - Nat.primeCountingMod (X - Y) k l

/-! ## The sieve denominator -/

private def muSq (n : ℕ) : ℝ := if Squarefree n then 1 else 0

private def S (K X : ℕ) : ℝ :=
  ∑ n ∈ Finset.filter (fun n => Nat.Coprime n K) (Finset.Icc 1 X),
    muSq n / (Nat.totient n : ℝ)

private theorem muSq_eq_moebius_sq (n : ℕ) :
    muSq n = ((((ArithmeticFunction.moebius n : ℤ) ^ 2 : ℤ)) : ℝ) := by
  unfold muSq
  conv_rhs => rw [ArithmeticFunction.moebius_sq]
  split_ifs with h <;> simp

private theorem muSq_nonneg (n : ℕ) : 0 ≤ muSq n := by
  rw [muSq_eq_moebius_sq, Int.cast_pow]
  exact sq_nonneg _

private theorem sSummand_nonneg (n : ℕ) : 0 ≤ muSq n / (n.totient : ℝ) :=
  div_nonneg (muSq_nonneg n) (Nat.cast_nonneg _)

private theorem S_mono (K : ℕ) {X Y : ℕ} (h : X ≤ Y) : S K X ≤ S K Y := by
  unfold S
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h)
  · exact fun n _ _ => sSummand_nonneg n

private theorem S_ge_one (K X : ℕ) (hX : 1 ≤ X) : 1 ≤ S K X := by
  have h1 : (1 : ℕ) ∈ Finset.filter (fun n => Nat.Coprime n K) (Finset.Icc 1 X) := by
    simp [Finset.mem_filter, Finset.mem_Icc, hX]
  have hterm : (1 : ℝ) = muSq 1 / (Nat.totient 1 : ℝ) := by
    simp [muSq, Nat.totient_one]
  rw [hterm]
  unfold S
  apply Finset.single_le_sum (f := fun n => muSq n / (Nat.totient n : ℝ)) _ h1
  exact fun n _ => sSummand_nonneg n

private def totientReal : ArithmeticFunction ℝ :=
  ⟨fun n => n.totient, by simp⟩

private theorem totientReal_mul : totientReal.IsMultiplicative :=
  ⟨by simp [totientReal], fun h => by simp [totientReal, Nat.totient_mul h, Nat.cast_mul]⟩

private def divisorSummand : ArithmeticFunction ℝ :=
  (((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ).ppow 2).pdiv
    totientReal

private theorem divisorSummand_apply (n : ℕ) :
    divisorSummand n = muSq n / (n.totient : ℝ) := by
  change (ArithmeticFunction.moebius : ArithmeticFunction ℝ).ppow 2 n / (n.totient : ℝ)
    = muSq n / (n.totient : ℝ)
  rw [ArithmeticFunction.ppow_apply (by decide : 0 < 2),
    ArithmeticFunction.intCoe_apply, muSq_eq_moebius_sq, Int.cast_pow]

private theorem divisorSummand_mul : divisorSummand.IsMultiplicative :=
  (ArithmeticFunction.isMultiplicative_moebius.intCast.ppow (k := 2)).pdiv totientReal_mul

private theorem fiber_sum (K k X d : ℕ) (hK : K ≠ 0) (hKk : Nat.Coprime K k)
    (hdK : d ∣ K) :
    ∑ n ∈ (Finset.filter (fun n => Nat.Coprime n k) (Finset.Icc 1 X)).filter
        (fun n => Nat.gcd n K = d),
      muSq n / (Nat.totient n : ℝ)
    = muSq d / (Nat.totient d : ℝ) * S (K * k) (X / d) := by
  have hd0 := ne_zero_of_dvd_ne_zero hK hdK
  by_cases hsqfd : Squarefree d
  · -- Squarefree `d`: bijection `n ↔ m = n/d`.
    have hA0 : ∀ (A : Finset ℕ),
        ∑ n ∈ A.filter Squarefree, muSq n / (Nat.totient n : ℝ)
          = ∑ n ∈ A, muSq n / (Nat.totient n : ℝ) := by
      intro A
      apply Finset.sum_filter_of_ne
      intro n _ hn
      by_contra hnsq
      exact hn (by simp [muSq, hnsq])
    rw [← hA0, show S (K * k) (X / d)
      = ∑ m ∈ (Finset.filter (fun m => Nat.Coprime m (K * k))
          (Finset.Icc 1 (X / d))).filter Squarefree,
        muSq m / (Nat.totient m : ℝ) from (hA0 _).symm]
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun n _ => n / d)
    · -- Forward map lands in the target.
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      obtain ⟨⟨⟨hnIcc, hncop⟩, hngcd⟩, hnsqf⟩ := hn
      have hdn : d ∣ n := by rw [← hngcd]; exact Nat.gcd_dvd_left n K
      have hnm : n = d * (n / d) := by
        rw [mul_comm]; exact (Nat.div_mul_cancel hdn).symm
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
      have hnX : n ≤ X := (Finset.mem_Icc.mp hnIcc).2
      have hle : n / d ≤ X / d := Nat.div_le_div_right hnX
      have hcopd : Nat.Coprime d (n / d) := by
        have hsq : Squarefree (d * (n / d)) := by rw [← hnm]; exact hnsqf
        exact Nat.coprime_of_squarefree_mul hsq
      have hcopKd : Nat.Coprime (n / d) (K / d) := by
        have h := Nat.coprime_div_gcd_div_gcd (m := n) (n := K)
          (by rw [hngcd]; omega : 0 < Nat.gcd n K)
        rwa [hngcd] at h
      have hcopK : Nat.Coprime (n / d) K := by
        have h3 := hcopd.symm.mul_right hcopKd
        have hKeq : d * (K / d) = K := by
          rw [mul_comm]; exact Nat.div_mul_cancel hdK
        rwa [hKeq] at h3
      have hdivdvd : n / d ∣ n := ⟨d, (Nat.div_mul_cancel hdn).symm⟩
      have hcopk : Nat.Coprime (n / d) k :=
        Nat.Coprime.coprime_dvd_left hdivdvd hncop
      have hcopKk : Nat.Coprime (n / d) (K * k) := hcopK.mul_right hcopk
      have hsqfm : Squarefree (n / d) :=
        Squarefree.squarefree_of_dvd hdivdvd hnsqf
      have hpos : 1 ≤ n / d :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega)
      exact ⟨⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hcopKk⟩, hsqfm⟩
    · -- Injectivity on multiples of `d`.
      intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter] at ha₁ ha₂
      have h1 : d ∣ a₁ := by
        rw [← ha₁.1.2]; exact Nat.gcd_dvd_left a₁ K
      have h2 : d ∣ a₂ := by
        rw [← ha₂.1.2]; exact Nat.gcd_dvd_left a₂ K
      exact (Nat.div_left_inj h1 h2).mp heq
    · -- Surjectivity via `n = d * m`.
      intro m hm
      simp only [Finset.mem_filter] at hm
      obtain ⟨⟨hmIcc, hmcop⟩, hmsqf⟩ := hm
      refine ⟨d * m, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
        have hmX : m ≤ X / d := (Finset.mem_Icc.mp hmIcc).2
        have hdmX : d * m ≤ X := by
          have h := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hmX
          rwa [mul_comm] at h
        have hdm1 : 1 ≤ d * m := by
          have : 0 < d * m := Nat.mul_pos (by omega) (by omega)
          omega
        have hcopK : Nat.Coprime m K :=
          Nat.Coprime.coprime_dvd_right (dvd_mul_right K k) hmcop
        have hcopk : Nat.Coprime m k :=
          Nat.Coprime.coprime_dvd_right (dvd_mul_left k K) hmcop
        have hcopd : Nat.Coprime m d :=
          Nat.Coprime.coprime_dvd_right hdK hcopK
        have hgcd : Nat.gcd (d * m) K = d := by
          have hKeq : K = d * (K / d) := by
            rw [mul_comm]; exact (Nat.div_mul_cancel hdK).symm
          rw [hKeq, Nat.gcd_mul_left]
          have hKdvd : K / d ∣ K := ⟨d, (Nat.div_mul_cancel hdK).symm⟩
          have h1 : Nat.gcd m (K / d) = 1 :=
            Nat.Coprime.coprime_dvd_right hKdvd hcopK
          rw [h1, mul_one]
        have hcopdk : Nat.Coprime d k := Nat.Coprime.coprime_dvd_left hdK hKk
        have hcopn : Nat.Coprime (d * m) k :=
          (hcopdk.symm.mul_right hcopk.symm).symm
        have hsqfn : Squarefree (d * m) :=
          (Nat.squarefree_mul hcopd.symm).mpr ⟨hsqfd, hmsqf⟩
        exact ⟨⟨⟨Finset.mem_Icc.mpr ⟨hdm1, hdmX⟩, hcopn⟩, hgcd⟩, hsqfn⟩
      · show d * m / d = m
        rw [mul_comm d m]
        exact Nat.mul_div_cancel m (by omega : 0 < d)
    · -- Values agree by multiplicativity.
      intro n hn
      simp only [Finset.mem_filter] at hn
      obtain ⟨⟨_, hngcd⟩, hnsqf⟩ := hn
      have hdn : d ∣ n := by rw [← hngcd]; exact Nat.gcd_dvd_left n K
      have hnm : n = d * (n / d) := by
        rw [mul_comm]; exact (Nat.div_mul_cancel hdn).symm
      have hcop : Nat.Coprime d (n / d) := by
        have hsq : Squarefree (d * (n / d)) := by rw [← hnm]; exact hnsqf
        exact Nat.coprime_of_squarefree_mul hsq
      conv_lhs => rw [hnm]
      simpa only [divisorSummand_apply] using divisorSummand_mul.map_mul_of_coprime hcop
  · -- Non-squarefree `d`: both sides vanish.
    have hmu : muSq d = 0 := by simp [muSq, hsqfd]
    rw [hmu]
    simp only [zero_div, zero_mul]
    apply Finset.sum_eq_zero
    intro n hn
    have hdn : d ∣ n := by
      have hg := (Finset.mem_filter.mp hn).2
      rw [← hg]
      exact Nat.gcd_dvd_left n K
    have hnsq : ¬ Squarefree n :=
      fun hsq => hsqfd (Squarefree.squarefree_of_dvd hdn hsq)
    simp [muSq, hnsq]

private def divisorSumF : ArithmeticFunction ℝ :=
  ⟨fun n => ∑ d ∈ Nat.divisors n, muSq d / (Nat.totient d : ℝ), by simp [Nat.divisors_zero]⟩

private def idDivTotient : ArithmeticFunction ℝ :=
  (ArithmeticFunction.id : ArithmeticFunction ℝ).pdiv totientReal

private theorem divisorSumF_mul : divisorSumF.IsMultiplicative := by
  have h : divisorSumF = divisorSummand * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    ext n
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    simp only [divisorSumF, ArithmeticFunction.coe_mk, divisorSummand_apply]
  rw [h]
  exact divisorSummand_mul.mul ArithmeticFunction.isMultiplicative_zeta.natCast

private theorem idDivTotient_mul : idDivTotient.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_id.natCast.pdiv totientReal_mul

private theorem arithfn_prime_pow_eq {p e : ℕ} (hp : Nat.Prime p) :
    divisorSumF (p ^ e) = idDivTotient (p ^ e) := by
  cases e with
  | zero => rw [pow_zero, divisorSumF_mul.map_one, idDivTotient_mul.map_one]
  | succ e =>
    have hp2 : 2 ≤ p := hp.two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      exact ne_of_gt hpos
    have hp1' : 1 ≤ p := by omega
    have hD : divisorSumF (p ^ (e + 1)) = (p : ℝ) / ((p : ℝ) - 1) := by
      change (∑ d ∈ Nat.divisors (p ^ (e + 1)), muSq d / (Nat.totient d : ℝ)) = _
      rw [Nat.sum_divisors_prime_pow hp]
      have hvan : ∀ i ∈ Finset.range (e + 1 + 1), i ∉ Finset.range 2 →
          muSq (p ^ i) / ((p ^ i).totient : ℝ) = 0 := by
        intro i hi hni
        simp only [Finset.mem_range] at hi hni
        have h2 : 2 ≤ i := by omega
        have hnsq : ¬ Squarefree (p ^ i) := by
          intro hsq
          have hi1 := ((Nat.squarefree_pow_iff hp.ne_one (by omega)).mp hsq).2
          omega
        simp [muSq, hnsq]
      have hsub : Finset.range 2 ⊆ Finset.range (e + 1 + 1) := by
        intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega
      have hsplit : (∑ i ∈ Finset.range (e + 1 + 1), muSq (p ^ i) / ((p ^ i).totient : ℝ))
          = ∑ i ∈ Finset.range 2, muSq (p ^ i) / ((p ^ i).totient : ℝ) :=
        (Finset.sum_subset hsub hvan).symm
      rw [hsplit]
      rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Finset.sum_range_zero, zero_add]
      have hf0 : muSq (p ^ 0) / (((p ^ 0).totient) : ℝ) = 1 := by
        simp [pow_zero, muSq, Nat.totient_one]
      have hf1 : muSq (p ^ 1) / (((p ^ 1).totient) : ℝ) = 1 / ((p : ℝ) - 1) := by
        rw [pow_one, Nat.totient_prime hp, Nat.cast_sub hp1', Nat.cast_one]
        simp [muSq, hp.prime.squarefree]
      rw [hf0, hf1]
      field_simp
      ring
    have hG : idDivTotient (p ^ (e + 1)) = (p : ℝ) / ((p : ℝ) - 1) := by
      change ((p ^ (e + 1) : ℕ) : ℝ) / (((p ^ (e + 1)).totient) : ℝ) = _
      rw [Nat.totient_prime_pow_succ hp]
      push_cast
      rw [Nat.cast_sub hp1', Nat.cast_one, pow_succ]
      have hp0 : (p : ℝ) ≠ 0 := by
        have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
        exact ne_of_gt hpos
      have hpe : (p : ℝ) ^ e ≠ 0 := pow_ne_zero _ hp0
      field_simp
    rw [hD, hG]

private theorem divisorSumF_eq_idDivTotient : divisorSumF = idDivTotient :=
  (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers divisorSumF divisorSumF_mul
    idDivTotient idDivTotient_mul).mpr fun _ _ hp => arithfn_prime_pow_eq hp

private theorem S_regroup (K k X : ℕ) (hK : K ≠ 0) (hKk : Nat.Coprime K k) :
    S k X = ∑ d ∈ Nat.divisors K, muSq d / (Nat.totient d : ℝ) * S (K * k) (X / d) := by
  unfold S
  rw [← Finset.sum_fiberwise_of_maps_to (t := Nat.divisors K)
    (g := fun n => Nat.gcd n K) ?_ (fun n => muSq n / (Nat.totient n : ℝ))]
  · apply Finset.sum_congr rfl
    intro d hd
    exact fiber_sum K k X d hK hKk (Nat.mem_divisors.mp hd).1
  · intro n hn
    rw [Nat.mem_divisors]
    exact ⟨Nat.gcd_dvd_right n K, hK⟩

private theorem S_upper_13 (K X : ℕ) (hK : K ≠ 0) :
    S 1 X ≤ idDivTotient K * S K X := by
  have hcop : Nat.Coprime K 1 := Nat.coprime_one_right K
  rw [S_regroup K 1 X hK hcop, mul_one]
  have hsum : (∑ d ∈ Nat.divisors K, muSq d / (Nat.totient d : ℝ) * S K (X / d))
      ≤ (∑ d ∈ Nat.divisors K, muSq d / (Nat.totient d : ℝ)) * S K X := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d hd
    have hle : X / d ≤ X := by apply Nat.div_le_self
    exact mul_le_mul_of_nonneg_left (S_mono K hle) (sSummand_nonneg d)
  have hfold : (∑ d ∈ Nat.divisors K, muSq d / (Nat.totient d : ℝ)) = divisorSumF K := rfl
  rw [hfold, divisorSumF_eq_idDivTotient] at hsum
  exact hsum

private theorem s1_ge_log {z : ℕ} (hz : 10 ≤ z) : Real.log z ≤ S 1 z := by
  have h := MathlibExt.NumberTheory.PrimeCounting.moebiusSq_div_totient_sum_gt_log
    z (by omega)
  have hlog : Real.log (z : ℝ) ≤ Real.log ((z : ℝ) + 1) := by
    exact Real.log_le_log (by positivity) (by linarith)
  have hfilter : (Finset.Icc 1 z).filter (fun n => n.Coprime 1) = Finset.Icc 1 z :=
    Finset.filter_true_of_mem fun n _ => Nat.coprime_one_right n
  rw [S, hfilter]
  simp_rw [muSq_eq_moebius_sq, Int.cast_pow]
  linarith

/-! ## Sieving primes and the prime-counting detector -/

private def PK (K z : ℕ) : ℕ :=
  ∏ p ∈ (Nat.primesBelow (z + 1)).filter (fun p => ¬ p ∣ K), p

private theorem prime_dvd_PK {K z q : ℕ} (hq : q.Prime) (hdvd : q ∣ PK K z) :
    q ≤ z ∧ ¬ q ∣ K := by
  unfold PK at hdvd
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd
  obtain ⟨hp', hndiv⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlt, hprime⟩ := Nat.mem_primesBelow.mp hp'
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hqp
  exact ⟨by omega, hndiv⟩

private theorem coprime_of_dvd_PK {d K z : ℕ} (hd : d ∣ PK K z) :
    Nat.Coprime d K := by
  refine (Nat.coprime_prod_left_iff.mpr ?_).coprime_dvd_left hd
  intro p hp
  obtain ⟨hp', hndiv⟩ := Finset.mem_filter.mp hp
  exact (Nat.prime_of_mem_primesBelow hp').coprime_iff_not_dvd.mpr hndiv

private def Acount (k l x y z K : ℕ) : ℕ :=
  (Finset.filter (fun n => n % k = l % k ∧ Nat.Coprime n (PK K z))
    (Finset.Ioc (x - y) x)).card

private theorem PK_squarefree (K z : ℕ) : Squarefree (PK K z) := by
  unfold PK
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)
      (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hq).1)).mpr hpq)
  · intro p hp
    exact (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1).prime.squarefree

/-- **Prime count in a residue class on an interval.** The change in the count for the class of
`a` modulo `q` from `X - Y` to `X` counts exactly its primes in `(X - Y, X]`. -/
public theorem _root_.Nat.primeCountingMod_diff (X Y q a : ℕ) :
    Nat.primeCountingMod X q a - Nat.primeCountingMod (X - Y) q a =
      ((Finset.Ioc (X - Y) X).filter fun p => p.Prime ∧ p % q = a % q).card := by
  have hbase (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n :=
    Finset.Icc_succ_left_eq_Ioc 0 n
  simp only [primeCountingMod_eq_card_filter, hbase]
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le (X - Y)) (Nat.sub_le X Y), Finset.filter_union]
  rw [Finset.card_union_of_disjoint ((Finset.Ioc_disjoint_Ioc_of_le le_rfl).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)), Nat.add_sub_cancel_left]

private theorem l1_mod (l k : ℕ) :
    (if Odd l then l else l + k) % k = l % k := by
  split_ifs
  · rfl
  · exact Nat.add_mod_right l k

private theorem l1_odd {k l : ℕ} (hkl : Nat.Coprime k l) :
    Odd (if Odd l then l else l + k) := by
  by_cases hl : Odd l
  · rw [ite_eq_left hl]
    exact hl
  · rw [ite_eq_right hl]
    have hl_even : Even l := Nat.not_odd_iff_even.mp hl
    exact hl_even.add_odd (hkl.of_dvd_right hl_even.two_dvd).odd_of_right

private theorem class_lift {p k l : ℕ} (hkl : Nat.Coprime k l)
    (hp_odd : Odd p) (hmod : p % k = l % k) :
    p % (2 * k / Nat.gcd 2 k)
      = (if Odd l then l else l + k) % (2 * k / Nat.gcd 2 k) := by
  have h2 : p ≡ (if Odd l then l else l + k) [MOD 2] :=
    (Nat.odd_iff.mp hp_odd).trans (Nat.odd_iff.mp (l1_odd hkl)).symm
  have hk : p ≡ (if Odd l then l else l + k) [MOD k] := hmod.trans (l1_mod l k).symm
  exact Nat.mod_lcm h2 hk

private theorem delta_parity_le {X Y k l : ℕ} (hkl : Nat.Coprime k l) :
    deltaPrimeCount X Y k l
      ≤ deltaPrimeCount X Y (2 * k / Nat.gcd 2 k)
        (if Odd l then l else l + k) + 1 := by
  simp only [deltaPrimeCount, Nat.primeCountingMod_diff]
  set S := Finset.filter (fun p => p.Prime ∧ p % k = l % k)
    (Finset.Ioc (X - Y) X) with hS
  set T := Finset.filter
    (fun p => p.Prime ∧ p % (2 * k / Nat.gcd 2 k)
      = (if Odd l then l else l + k) % (2 * k / Nat.gcd 2 k))
    (Finset.Ioc (X - Y) X) with hT
  have hsub : S ⊆ T ∪ {2} := by
    intro p hp
    rw [hS, Finset.mem_filter] at hp
    obtain ⟨hpmem, hpr, hmod⟩ := hp
    rcases hpr.eq_two_or_odd with rfl | hodd2
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self 2)
    · have hp_odd : Odd p := Nat.odd_iff.mpr hodd2
      have hlift : p % (2 * k / Nat.gcd 2 k)
          = (if Odd l then l else l + k) % (2 * k / Nat.gcd 2 k) :=
        class_lift hkl hp_odd hmod
      rw [hT]
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hpmem, hpr, hlift⟩)
  refine le_trans (Finset.card_le_card hsub) ?_
  have hunion := Finset.card_union_le T ({2} : Finset ℕ)
  rw [Finset.card_singleton] at hunion
  exact hunion

private theorem delta_le_A_add_pi (X Y h l_1 z : ℕ) :
    deltaPrimeCount X Y h l_1
      ≤ Acount h l_1 X Y z h + Nat.primeCountingMod z h l_1 := by
  simp only [deltaPrimeCount, Nat.primeCountingMod_diff]
  set S := Finset.filter (fun p => p.Prime ∧ p % h = l_1 % h)
    (Finset.Ioc (X - Y) X) with hS
  have hcard : S.card = (Finset.filter (fun p => z < p) S).card
      + (Finset.filter (fun p => p ≤ z) S).card := by
    simpa only [not_lt] using
      (Finset.card_filter_add_card_filter_not (s := S) (fun p => z < p)).symm
  have hA : Finset.filter (fun p => z < p) S
      ⊆ Finset.filter (fun n => n % h = l_1 % h ∧ Nat.Coprime n (PK h z))
        (Finset.Ioc (X - Y) X) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpS, hzp⟩ := hp
    rw [hS, Finset.mem_filter] at hpS
    obtain ⟨hpmem, hpr, hmod⟩ := hpS
    have hcop : Nat.Coprime p (PK h z) := by
      rw [hpr.coprime_iff_not_dvd]
      intro hdvd
      have hle := (prime_dvd_PK hpr hdvd).1
      omega
    rw [Finset.mem_filter]
    exact ⟨hpmem, hmod, hcop⟩
  have hpi : Finset.filter (fun p => p ≤ z) S
      ⊆ Finset.filter (fun p => p.Prime ∧ p % h = l_1 % h)
        (Finset.Icc 1 z) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpS, hle⟩ := hp
    rw [hS, Finset.mem_filter] at hpS
    obtain ⟨hpmem, hpr, hmod⟩ := hpS
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hle⟩, hpr, hmod⟩
  rw [hcard]
  refine Nat.add_le_add ?_ ?_
  · calc (Finset.filter (fun p => z < p) S).card
        ≤ (Finset.filter
          (fun n => n % h = l_1 % h ∧ Nat.Coprime n (PK h z))
          (Finset.Ioc (X - Y) X)).card := Finset.card_le_card hA
      _ = Acount h l_1 X Y z h := rfl
  · calc (Finset.filter (fun p => p ≤ z) S).card
        ≤ (Finset.filter (fun p => p.Prime ∧ p % h = l_1 % h)
          (Finset.Icc 1 z)).card := Finset.card_le_card hpi
      _ = Nat.primeCountingMod z h l_1 := (primeCountingMod_eq_card_filter z h l_1).symm

private theorem ap_detector {X Y k l z : ℕ} (hkl : Nat.Coprime k l) :
    deltaPrimeCount X Y k l
      ≤ Acount (2 * k / Nat.gcd 2 k) (if Odd l then l else l + k) X Y z
        (2 * k / Nat.gcd 2 k)
        + Nat.primeCountingMod z (2 * k / Nat.gcd 2 k)
          (if Odd l then l else l + k) + 1 := by
  have h1 := delta_parity_le (X := X) (Y := Y) hkl
  have h2 := delta_le_A_add_pi X Y (2 * k / Nat.gcd 2 k) (if Odd l then l else l + k) z
  omega

private theorem card_filter_odd_Icc (z : ℕ) :
    (Finset.filter (fun p => p % 2 = 1) (Finset.Icc 1 z)).card
      = (z + 1) / 2 := by
  have hfilter : (Finset.Icc 1 z).filter (fun p => p % 2 = 1) =
      (Finset.range (z + 1)).filter (fun p => p ≡ 1 [MOD 2]) := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    change (1 ≤ p ∧ p ≤ z) ∧ p % 2 = 1 ↔ p < z + 1 ∧ p % 2 = 1
    omega
  rw [hfilter, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (by decide : 0 < 2) 1]
  simp [show ¬ (1 : ℕ) % 2 < (z + 1) % 2 by omega]

private theorem primeCountingMod_tail {z h l_1 : ℕ} (hz : 10 ≤ z) (hh : Even h)
    (hl : Odd l_1) :
    Nat.primeCountingMod z h l_1 + 1 ≤ (z - 1) / 2 := by
  set P := Finset.filter (fun p => p.Prime ∧ p % h = l_1 % h)
    (Finset.Icc 1 z) with hP
  have h1mem : 1 ∈ Finset.filter (fun p => p % 2 = 1)
      (Finset.Icc 1 z) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by norm_num⟩
  have hPsub : P ⊆ Finset.filter (fun p => p % 2 = 1)
      (Finset.Icc 1 z) := by
    intro p hp
    rw [hP, Finset.mem_filter] at hp
    obtain ⟨hpmem, hpr, hmod⟩ := hp
    rw [Finset.mem_filter]
    have hpar : p % 2 = l_1 % 2 := Nat.ModEq.of_dvd hh.two_dvd hmod
    exact ⟨hpmem, hpar.trans (Nat.odd_iff.mp hl)⟩
  have h1notin : 1 ∉ P := by
    rw [hP, Finset.mem_filter]
    intro hcon
    exact Nat.not_prime_one hcon.2.1
  have h9mem : 9 ∈ Finset.filter (fun p => p % 2 = 1)
      (Finset.Icc 1 z) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩, by norm_num⟩
  have h9notin : 9 ∉ insert (1 : ℕ) P := by
    rw [Finset.mem_insert]
    intro hcon
    rcases hcon with hcon | hcon
    · norm_num at hcon
    · rw [hP, Finset.mem_filter] at hcon
      exact (by decide : ¬ Nat.Prime 9) hcon.2.1
  have hsub9 : insert (1 : ℕ) P ∪ {9}
      ⊆ Finset.filter (fun p => p % 2 = 1) (Finset.Icc 1 z) := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hp
    rcases hp with (rfl | hmem) | rfl
    · exact h1mem
    · exact hPsub hmem
    · exact h9mem
  have hcard9 : (insert (1 : ℕ) P ∪ {9}).card = P.card + 2 := by
    have hdisj : Disjoint (insert (1 : ℕ) P) ({9} : Finset ℕ) := by
      rw [Finset.disjoint_singleton_right]
      exact h9notin
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
      Finset.card_insert_of_notMem h1notin]
  have hle := Finset.card_le_card hsub9
  rw [hcard9, card_filter_odd_Icc] at hle
  rw [primeCountingMod_eq_card_filter]
  rw [← hP]
  omega

private theorem totient_h_eq {k : ℕ} : Nat.totient (2 * k / Nat.gcd 2 k)
    = Nat.totient k := by
  rcases Nat.even_or_odd k with hke | hko
  · rw [Nat.gcd_eq_left (even_iff_two_dvd.mp hke), show 2 * k / 2 = k by omega]
  · rw [hko.coprime_two_left.gcd_eq_one, Nat.div_one]
    exact Nat.totient_two_mul_of_odd hko

/-! ## The short-interval Selberg sieve -/

open MathlibExt.SelbergSieve

private def sievePrimeDensity : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)⁻¹, by simp⟩

private theorem sievePrimeDensity_apply (n : ℕ) :
    sievePrimeDensity n = (n : ℝ)⁻¹ := rfl

private noncomputable def intervalSieve (x y k l z : ℕ) : BoundingSieve where
  support := (Finset.Ioc (x - y) x).filter fun n => n ≡ l [MOD k]
  prodPrimes := PK k z
  prodPrimes_squarefree := PK_squarefree k z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (y : ℝ) / k
  nu := sievePrimeDensity
  nu_mult := by
    constructor
    · simp [sievePrimeDensity_apply]
    · intro m n _
      simp only [sievePrimeDensity_apply, Nat.cast_mul, mul_inv]
  nu_pos_of_prime := by
    intro p hp _
    rw [sievePrimeDensity_apply, inv_pos]
    exact_mod_cast hp.pos
  nu_lt_one_of_prime := by
    intro p hp _
    rw [sievePrimeDensity_apply]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

private theorem intervalSieve_levelSet (x y k l z : ℕ) :
    levelSet (intervalSieve x y k l z) z =
      ((Finset.Icc 1 z).filter fun d => d.Coprime k).filter Squarefree := by
  ext d
  simp only [levelSet, intervalSieve, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd, _⟩, hdz⟩
    have hsq := (PK_squarefree k z).squarefree_of_dvd hd
    exact ⟨⟨⟨Nat.pos_of_ne_zero hsq.ne_zero, hdz⟩, coprime_of_dvd_PK hd⟩, hsq⟩
  · rintro ⟨⟨⟨_, hdz⟩, hcop⟩, hsq⟩
    refine ⟨⟨?_, (PK_squarefree k z).ne_zero⟩, hdz⟩
    rw [← (Nat.prod_primeFactors_of_squarefree hsq)]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hp'.2.1).trans hdz), hp'.1⟩, ?_⟩
    exact fun hpk => hp'.1.not_dvd_one (hcop ▸ Nat.dvd_gcd hp'.2.1 hpk)

private theorem intervalSieve_selbergTerms (x y k l z d : ℕ) :
    (intervalSieve x y k l z).selbergTerms d = (d.totient : ℝ)⁻¹ := by
  rw [BoundingSieve.selbergTerms_apply]
  change (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ = _
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at h
  rw [h, mul_inv, Finset.prod_inv_distrib]

private theorem intervalSieve_levelSum (x y k l z : ℕ) :
    levelSum (intervalSieve x y k l z) z = S k z := by
  unfold levelSum S
  rw [intervalSieve_levelSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  rw [intervalSieve_selbergTerms]
  by_cases h : Squarefree d <;> simp [h, muSq, one_div]

private theorem card_interval_mod_error {a b q c : ℕ} (hab : a ≤ b) (hq : 0 < q) :
    |(((Finset.Ioc a b).filter fun n => n ≡ c [MOD q]).card : ℝ) -
      ((b : ℝ) - a) / q| ≤ 1 := by
  let v : ℚ := ((b : ℚ) - c) / q
  let u : ℚ := ((a : ℚ) - c) / q
  have huv : u ≤ v := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_sub_right (by exact_mod_cast hab) _
  have hf : ⌊u⌋ ≤ ⌊v⌋ := Int.floor_mono huv
  have hb := Int.floor_le v
  have hb' := Int.lt_floor_add_one v
  have ha := Int.floor_le u
  have ha' := Int.lt_floor_add_one u
  have hcard := Nat.Ioc_filter_modEq_card a b hq c
  change (((Finset.Ioc a b).filter fun n => n ≡ c [MOD q]).card : ℤ) =
    max (⌊v⌋ - ⌊u⌋) 0 at hcard
  rw [max_eq_left (sub_nonneg.mpr hf)] at hcard
  have hbound : |((((Finset.Ioc a b).filter fun n => n ≡ c [MOD q]).card : ℕ) : ℚ) -
      ((b : ℚ) - a) / q| ≤ 1 := by
    have hc := congrArg (fun n : ℤ => (n : ℚ)) hcard
    push_cast at hc
    rw [hc, ← show v - u = ((b : ℚ) - a) / q by
      dsimp [v, u]
      rw [← sub_div]
      congr 1
      ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
    (Rat.cast_le (K := ℝ)).2 hbound

private theorem intervalSieve_rem {x y k l z d : ℕ} (hyx : y ≤ x) (hk : 0 < k)
    (hd : d ∣ PK k z) : |(intervalSieve x y k l z).rem d| ≤ 1 := by
  have hcop := coprime_of_dvd_PK hd
  have hdpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero ((PK_squarefree k z).ne_zero) hd)
  let c := Nat.chineseRemainder hcop 0 l
  have hfilter : ((intervalSieve x y k l z).support.filter fun n => d ∣ n) =
      (Finset.Ioc (x - y) x).filter (fun n => n ≡ (c : ℕ) [MOD d * k]) := by
    ext n
    simp only [intervalSieve, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, hnk⟩, hnd⟩
      exact ⟨hn, Nat.chineseRemainder_modEq_unique hcop
        (Nat.modEq_zero_iff_dvd.mpr hnd) hnk⟩
    · rintro ⟨hn, hnc⟩
      exact ⟨⟨hn, (hnc.of_dvd (dvd_mul_left k d)).trans c.prop.2⟩,
        Nat.modEq_zero_iff_dvd.mp ((hnc.of_dvd (dvd_mul_right d k)).trans c.prop.1)⟩
  have hcount := card_interval_mod_error (a := x - y) (b := x) (c := c)
    (Nat.sub_le _ _) (Nat.mul_pos hdpos hk)
  unfold BoundingSieve.rem BoundingSieve.multSum
  change |(∑ n ∈ (intervalSieve x y k l z).support, if d ∣ n then (1 : ℝ) else 0) -
    (d : ℝ)⁻¹ * ((y : ℝ) / k)| ≤ 1
  rw [Finset.sum_boole, hfilter]
  rw [Nat.cast_sub hyx, sub_sub_cancel, Nat.cast_mul] at hcount
  simpa only [div_eq_mul_inv, mul_inv, mul_left_comm, mul_comm, mul_assoc] using hcount

private theorem levelWeights_err_le_card_sq (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ 1) :
    s.errSum (BoundingSieve.lambdaSquared (levelWeights s z)) ≤
      ((levelSet s z).card : ℝ) ^ 2 := by
  let D := s.prodPrimes.divisors
  let w := levelWeights s z
  let F := fun d a b => if d = a.lcm b then |w a * w b| else (0 : ℝ)
  calc
    s.errSum (BoundingSieve.lambdaSquared w) ≤ ∑ d ∈ D, ∑ a ∈ D, ∑ b ∈ D, F d a b := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := Nat.dvd_of_mem_divisors hd
      calc
        |BoundingSieve.lambdaSquared w d| * |s.rem d|
            ≤ |BoundingSieve.lambdaSquared w d| :=
          mul_le_of_le_one_right (abs_nonneg _) (hrem d hd')
        _ ≤ ∑ a ∈ d.divisors, ∑ b ∈ d.divisors, F d a b := by
          unfold BoundingSieve.lambdaSquared
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          by_cases h : d = a.lcm b <;> simp [F, h]
        _ ≤ ∑ a ∈ D, ∑ b ∈ D, F d a b := by
          have hsub : d.divisors ⊆ D := fun a ha =>
            Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors ha).trans hd',
              BoundingSieve.prodPrimes_ne_zero⟩
          refine (Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => ?_)).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => ?_))
          · dsimp [F]
            split <;> positivity
          · apply Finset.sum_nonneg
            intro b _
            dsimp [F]
            split <;> positivity
    _ = (∑ a ∈ D, |w a|) ^ 2 := by
      rw [Finset.sum_comm, pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have hmem : a.lcm b ∈ D := Nat.mem_divisors.mpr
        ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb),
          BoundingSieve.prodPrimes_ne_zero⟩
      simp [F, Finset.sum_ite_eq', hmem, abs_mul]
    _ ≤ ((levelSet s z).card : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      calc
        (∑ a ∈ D, |w a|) ≤ ∑ a ∈ D, if a ≤ z then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro a ha
          by_cases haz : a ≤ z
          · simpa only [ite_eq_left haz] using levelWeights_abs_le s z a hz
              (Nat.dvd_of_mem_divisors ha)
          · have hw : w a = 0 := by
              by_contra h
              exact haz (levelWeights_support s z a h)
            simp [haz, hw]
        _ = (levelSet s z).card := by rw [Finset.sum_boole, levelSet]

private theorem intervalSieve_levelSet_card {x y k l z : ℕ} (hk : Even k) (hz : 10 ≤ z) :
    (levelSet (intervalSieve x y k l z) z).card ≤ (z - 1) / 2 := by
  rw [intervalSieve_levelSet]
  have h9 : 9 ∈ (Finset.Icc 1 z).filter (fun n : ℕ => n % 2 = 1) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by decide, by omega⟩, by decide⟩
  have hsub : ((Finset.Icc 1 z).filter fun d => d.Coprime k).filter Squarefree ⊆
      ((Finset.Icc 1 z).filter (fun n : ℕ => n % 2 = 1)).erase 9 := by
    intro d hd
    obtain ⟨⟨hdI, hdk⟩, hsq⟩ := Finset.mem_filter.mp hd |>.imp_left Finset.mem_filter.mp
    have hodd : Odd d := Nat.not_even_iff_odd.mp fun hdEven =>
      Nat.prime_two.not_dvd_one (hdk ▸
        Nat.dvd_gcd (even_iff_two_dvd.mp hdEven) (even_iff_two_dvd.mp hk))
    apply Finset.mem_erase.mpr
    exact ⟨fun heq =>
      (Nat.squarefree_iff_prime_squarefree.mp (heq ▸ hsq)) 3 Nat.prime_three (by decide),
      Finset.mem_filter.mpr ⟨hdI, Nat.odd_iff.mp hodd⟩⟩
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Finset.card_erase_of_mem h9, card_filter_odd_Icc]
  omega

/-- The short-interval specialization of the Selberg sieve with a unit remainder per modulus. -/
private theorem sifted_count_le {x y k l z : ℕ} (hyx : y ≤ x) (hk : 0 < k)
    (hke : Even k) (hz : 10 ≤ z) :
    (Acount k l x y z k : ℝ) ≤ (y : ℝ) / ((k : ℝ) * S k z) +
      (((z - 1) / 2 : ℕ) : ℝ) ^ 2 := by
  let s := intervalSieve x y k l z
  have hz' : 1 ≤ z := by omega
  have hsift : s.siftedSum = (Acount k l x y z k : ℝ) := by
    simp only [BoundingSieve.siftedSum, s, intervalSieve, Finset.sum_boole, Acount,
      Nat.ModEq]
    congr 2
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hc⟩
      obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hn
      exact ⟨hi, hm, hc.symm⟩
    · rintro ⟨hi, hm, hc⟩
      exact ⟨Finset.mem_filter.mpr ⟨hi, hm⟩, hc.symm⟩
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (BoundingSieve.upperMoebius_lambdaSquared (levelWeights s z) (levelWeights_one s z hz'))
  rw [hsift, levelWeights_mainSum s z hz'] at h
  have herr := levelWeights_err_le_card_sq s hz' (fun d hd => intervalSieve_rem hyx hk hd)
  have hcard : ((levelSet s z).card : ℝ) ≤ (((z - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast intervalSieve_levelSet_card (x := x) (y := y) (l := l) hke hz
  have hmass : s.totalMass * (1 / levelSum s z) = (y : ℝ) / ((k : ℝ) * S k z) := by
    change ((y : ℝ) / k) * (1 / levelSum s z) = _
    rw [intervalSieve_levelSum, div_mul_div_comm, mul_one]
  rw [hmass] at h
  exact h.trans (add_le_add_right
    (herr.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2)) _)

private theorem key_inequality {X Y k l z : ℕ} (hYX : Y ≤ X)
    (hkl : Nat.Coprime k l) (hk : 1 ≤ k) (hz : 10 ≤ z) :
    (deltaPrimeCount X Y k l : ℝ)
      ≤ (Y : ℝ) / ((k.totient : ℝ) * S 1 z)
        + (((z - 1) / 2 : ℕ) : ℝ) ^ 2
        + (Nat.primeCountingMod z (2 * k / Nat.gcd 2 k)
          (if Odd l then l else l + k) : ℝ) + 1 := by
  have hh1 : 1 ≤ 2 * k / Nat.gcd 2 k := Nat.lcm_pos (m := 2) (n := k) (by decide) hk
  have hh0 : 2 * k / Nat.gcd 2 k ≠ 0 := by omega
  have hap := ap_detector (X := X) (Y := Y) (z := z) hkl
  have hapR : (deltaPrimeCount X Y k l : ℝ)
      ≤ (Acount (2 * k / Nat.gcd 2 k) (if Odd l then l else l + k)
          X Y z (2 * k / Nat.gcd 2 k) : ℝ)
        + (Nat.primeCountingMod z (2 * k / Nat.gcd 2 k)
          (if Odd l then l else l + k) : ℝ) + 1 := by
    exact_mod_cast hap
  have hA := sifted_count_le (x := X) (y := Y)
    (k := 2 * k / Nat.gcd 2 k) (l := if Odd l then l else l + k)
    hYX hh1 (even_iff_two_dvd.mpr (Nat.dvd_lcm_left 2 k)) hz
  have h13 := S_upper_13 (2 * k / Nat.gcd 2 k) z hh0
  have hI : idDivTotient (2 * k / Nat.gcd 2 k)
      = ((2 * k / Nat.gcd 2 k : ℕ) : ℝ)
        / ((2 * k / Nat.gcd 2 k).totient : ℝ) := rfl
  rw [hI] at h13
  have hφ : (k.totient : ℝ) = ((2 * k / Nat.gcd 2 k).totient : ℝ) := by
    rw [totient_h_eq]
  have hφpos : (0 : ℝ) < ((2 * k / Nat.gcd 2 k).totient : ℝ) := by
    have h : 0 < (2 * k / Nat.gcd 2 k).totient :=
      Nat.totient_pos.mpr (Nat.pos_of_ne_zero hh0)
    exact_mod_cast h
  have hle : (k.totient : ℝ) * S 1 z
      ≤ ((2 * k / Nat.gcd 2 k : ℕ) : ℝ) * S (2 * k / Nat.gcd 2 k) z := by
    rw [hφ]
    have h2 := mul_le_mul_of_nonneg_left h13 hφpos.le
    have heq : ((2 * k / Nat.gcd 2 k).totient : ℝ)
          * ((((2 * k / Nat.gcd 2 k : ℕ) : ℝ)
            / ((2 * k / Nat.gcd 2 k).totient : ℝ))
          * S (2 * k / Nat.gcd 2 k) z)
        = ((2 * k / Nat.gcd 2 k : ℕ) : ℝ)
          * S (2 * k / Nat.gcd 2 k) z := by
      have hφne : (((2 * k / Nat.gcd 2 k).totient : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt hφpos
      field_simp
    rwa [heq] at h2
  have hDpos : (0 : ℝ) < (k.totient : ℝ) * S 1 z := by
    have hkφ : (0 : ℝ) < k.totient := by
      have h : 0 < k.totient :=
        Nat.totient_pos.mpr (Nat.pos_of_ne_zero (by omega : k ≠ 0))
      exact_mod_cast h
    have hS1 : (0 : ℝ) < S 1 z := zero_lt_one.trans_le (S_ge_one 1 z (by omega))
    exact mul_pos hkφ hS1
  have hconv : (Y : ℝ) / (((2 * k / Nat.gcd 2 k : ℕ) : ℝ)
        * S (2 * k / Nat.gcd 2 k) z)
      ≤ (Y : ℝ) / ((k.totient : ℝ) * S 1 z) := by
    have h1div : 1 / (((2 * k / Nat.gcd 2 k : ℕ) : ℝ)
          * S (2 * k / Nat.gcd 2 k) z)
        ≤ 1 / ((k.totient : ℝ) * S 1 z) :=
      one_div_le_one_div_of_le hDpos hle
    have h2 := mul_le_mul_of_nonneg_left h1div (Nat.cast_nonneg Y)
    rw [div_eq_mul_one_div (Y : ℝ) _, div_eq_mul_one_div (Y : ℝ) _]
    exact h2
  have hfin : (Acount (2 * k / Nat.gcd 2 k)
        (if Odd l then l else l + k) X Y z (2 * k / Nat.gcd 2 k) : ℝ)
      ≤ (Y : ℝ) / ((k.totient : ℝ) * S 1 z)
        + (((z - 1) / 2 : ℕ) : ℝ) ^ 2 :=
    le_trans hA (add_le_add_left hconv _)
  linarith [hapR, hfin]

/-! ## The pointwise inequality -/

/-- The explicit pointwise Brun–Titchmarsh bound for primes in `(X - Y, X]`
in the reduced residue class `l` modulo `k`: for `Y ≤ X`, `k` coprime to `l`, `1 ≤ k`,
`10 ≤ z`, and `u = √(Y/k) > 1`,
`(k.totient * log u / Y) * (primeCountingMod X k l - primeCountingMod (X - Y) k l)
≤ log u * (1 / log z + z ^ 2 / (4 * u ^ 2))`.
The sieve level `z ≥ 10` is free, and `u = √(Y/k) > 1`. This is the bound before
the final optimization in the paper. -/
public theorem _root_.Nat.brun_titchmarsh_short_interval {X Y k l z : ℕ} {u : ℝ} (hYX : Y ≤ X)
    (hkl : Nat.Coprime k l) (hk : 1 ≤ k) (hz : 10 ≤ z)
    (hu : u = Real.sqrt ((Y : ℝ) / (k : ℝ))) (hu1 : 1 < u) :
    ((k.totient : ℝ) * Real.log u / Y) *
      ((Nat.primeCountingMod X k l - Nat.primeCountingMod (X - Y) k l : ℕ) : ℝ)
      ≤ Real.log u * (1 / Real.log z + (z : ℝ) ^ 2 / (4 * u ^ 2)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have hu_sq : u ^ 2 = (Y : ℝ) / (k : ℝ) := by
    rw [hu, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hkR.le)]
  have hY : (Y : ℝ) = u ^ 2 * k := by
    rw [hu_sq]
    field_simp
  have hu_pos : (0 : ℝ) < u := by linarith
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hYR : (0 : ℝ) < Y := by
    rw [hY]
    positivity
  have hYne : (Y : ℝ) ≠ 0 := ne_of_gt hYR
  have hlogu : (0 : ℝ) < Real.log u := Real.log_pos hu1
  have hh1 : 1 ≤ 2 * k / Nat.gcd 2 k := Nat.lcm_pos (m := 2) (n := k) (by decide) hk
  have hh0 : 2 * k / Nat.gcd 2 k ≠ 0 := by omega
  have hφpos : (0 : ℝ) < k.totient := by
    have h : 0 < k.totient :=
      Nat.totient_pos.mpr (Nat.pos_of_ne_zero (by omega : k ≠ 0))
    exact_mod_cast h
  have hφne : (k.totient : ℝ) ≠ 0 := ne_of_gt hφpos
  have hφk : (k.totient : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.totient_le k
  have hl1 : Odd (if Odd l then l else l + k) := l1_odd hkl
  have hkey := key_inequality (X := X) (Y := Y) (k := k) (l := l) (z := z)
    hYX hkl hk hz
  have hS1pos : (0 : ℝ) < S 1 z := zero_lt_one.trans_le (S_ge_one 1 z (by omega))
  have hS1ne : S 1 z ≠ 0 := ne_of_gt hS1pos
  have hlogz : (0 : ℝ) < Real.log z :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hmain : Real.log u / S 1 z ≤ Real.log u / Real.log z := by
    rw [div_le_iff₀ hS1pos, div_mul_eq_mul_div, le_div_iff₀ hlogz]
    exact mul_le_mul_of_nonneg_left (s1_ge_log hz) hlogu.le
  have hfac : (0 : ℝ) ≤ (k.totient : ℝ) * Real.log u / Y :=
    div_nonneg (mul_nonneg hφpos.le hlogu.le) hYR.le
  have hQ := mul_le_mul_of_nonneg_left hkey hfac
  have hQ2 : ((k.totient : ℝ) * Real.log u / Y)
        * (deltaPrimeCount X Y k l : ℝ)
      ≤ ((k.totient : ℝ) * Real.log u / Y)
          * ((Y : ℝ) / ((k.totient : ℝ) * S 1 z))
        + ((k.totient : ℝ) * Real.log u / Y)
          * ((((z - 1) / 2 : ℕ) : ℝ) ^ 2)
        + ((k.totient : ℝ) * Real.log u / Y)
          * (Nat.primeCountingMod z (2 * k / Nat.gcd 2 k)
            (if Odd l then l else l + k) : ℝ)
        + ((k.totient : ℝ) * Real.log u / Y) * 1 := by
    have h := hQ
    rwa [mul_add, mul_add, mul_add] at h
  have hT1 : ((k.totient : ℝ) * Real.log u / Y)
        * ((Y : ℝ) / ((k.totient : ℝ) * S 1 z))
      = Real.log u / S 1 z := by
    field_simp
  have htail : (Nat.primeCountingMod z (2 * k / Nat.gcd 2 k)
        (if Odd l then l else l + k) : ℝ) + 1
      ≤ ((((z - 1) / 2 : ℕ)) : ℝ) := by
    have h := primeCountingMod_tail hz (even_iff_two_dvd.mpr (Nat.dvd_lcm_left 2 k)) hl1
    exact_mod_cast h
  have hMnn : (0 : ℝ) ≤ ((((z - 1) / 2 : ℕ)) : ℝ) := Nat.cast_nonneg _
  have hMr : ((((z - 1) / 2 : ℕ)) : ℝ) ≤ ((z : ℝ) - 1) / 2 := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_one, Nat.cast_ofNat] using
      (Nat.cast_div_le (α := ℝ) (m := z - 1) (n := 2))
  have hM2 : ((((z - 1) / 2 : ℕ)) : ℝ) ^ 2 + ((((z - 1) / 2 : ℕ)) : ℝ)
      ≤ (z : ℝ) ^ 2 / 4 := by
    have h1 : ((((z - 1) / 2 : ℕ)) : ℝ) ^ 2
        ≤ (((z : ℝ) - 1) / 2) ^ 2 :=
      pow_le_pow_left₀ hMnn hMr 2
    have hexp : (((z : ℝ) - 1) / 2) ^ 2
        = (z : ℝ) ^ 2 / 4 - z / 2 + 1 / 4 := by
      ring
    rw [hexp] at h1
    linarith [h1, hMr]
  have hT23 : ((k.totient : ℝ) * Real.log u / Y)
          * ((((z - 1) / 2 : ℕ) : ℝ) ^ 2)
        + ((k.totient : ℝ) * Real.log u / Y)
          * (Nat.primeCountingMod z (2 * k / Nat.gcd 2 k)
            (if Odd l then l else l + k) : ℝ)
        + ((k.totient : ℝ) * Real.log u / Y) * 1
      ≤ ((k.totient : ℝ) * Real.log u / Y)
        * ((((((z - 1) / 2 : ℕ)) : ℝ) ^ 2
          + ((((z - 1) / 2 : ℕ)) : ℝ))) := by
    have hle : (((z - 1) / 2 : ℕ) : ℝ) ^ 2
        + ((Nat.primeCountingMod z (2 * k / Nat.gcd 2 k)
          (if Odd l then l else l + k) : ℝ) + 1)
        ≤ ((((z - 1) / 2 : ℕ)) : ℝ) ^ 2
          + ((((z - 1) / 2 : ℕ)) : ℝ) := by
      linarith [htail]
    calc ((k.totient : ℝ) * Real.log u / Y)
          * ((((z - 1) / 2 : ℕ) : ℝ) ^ 2)
        + ((k.totient : ℝ) * Real.log u / Y)
          * (Nat.primeCountingMod z (2 * k / Nat.gcd 2 k)
            (if Odd l then l else l + k) : ℝ)
        + ((k.totient : ℝ) * Real.log u / Y) * 1
        = ((k.totient : ℝ) * Real.log u / Y)
          * ((((z - 1) / 2 : ℕ) : ℝ) ^ 2
            + ((Nat.primeCountingMod z (2 * k / Nat.gcd 2 k)
              (if Odd l then l else l + k) : ℝ) + 1)) := by ring
      _ ≤ ((k.totient : ℝ) * Real.log u / Y)
          * ((((((z - 1) / 2 : ℕ)) : ℝ) ^ 2
            + ((((z - 1) / 2 : ℕ)) : ℝ))) :=
          mul_le_mul_of_nonneg_left hle hfac
  have hfacM : ((k.totient : ℝ) * Real.log u / Y)
        * ((((((z - 1) / 2 : ℕ)) : ℝ) ^ 2
          + ((((z - 1) / 2 : ℕ)) : ℝ)))
      ≤ Real.log u * ((z : ℝ) ^ 2 / (4 * u ^ 2)) := by
    have h1 : ((k.totient : ℝ) * Real.log u / Y)
          * ((((((z - 1) / 2 : ℕ)) : ℝ) ^ 2
            + ((((z - 1) / 2 : ℕ)) : ℝ)))
        ≤ ((k.totient : ℝ) * Real.log u / Y) * ((z : ℝ) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hM2 hfac
    have h2 : ((k.totient : ℝ) * Real.log u / Y) * ((z : ℝ) ^ 2 / 4)
        ≤ ((k : ℝ) * Real.log u / Y) * ((z : ℝ) ^ 2 / 4) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hφlog : (k.totient : ℝ) * Real.log u ≤ (k : ℝ) * Real.log u :=
        mul_le_mul_of_nonneg_right hφk hlogu.le
      rw [div_eq_mul_one_div ((k.totient : ℝ) * Real.log u) (Y : ℝ),
        div_eq_mul_one_div ((k : ℝ) * Real.log u) (Y : ℝ)]
      exact mul_le_mul_of_nonneg_right hφlog (one_div_pos.mpr hYR).le
    have h3 : ((k : ℝ) * Real.log u / Y) * ((z : ℝ) ^ 2 / 4)
        = Real.log u * ((z : ℝ) ^ 2 / (4 * u ^ 2)) := by
      rw [hY]
      field_simp
    exact h1.trans (h2.trans_eq h3)
  have hmatch : Real.log u / Real.log z
        + Real.log u * ((z : ℝ) ^ 2 / (4 * u ^ 2))
      = Real.log u * (1 / Real.log z + (z : ℝ) ^ 2 / (4 * u ^ 2)) := by
    ring
  change ((k.totient : ℝ) * Real.log u / Y) * (deltaPrimeCount X Y k l : ℝ) ≤ _
  linarith [hQ2, hT1, hmain, hT23, hfacM, hmatch]

end

end BrunTitchmarshShortInterval

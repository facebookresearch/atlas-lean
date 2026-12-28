/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs
public import MathlibExt.NumberTheory.MaynardSieve.SecondMainTerm
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.MaynardSieve.TotientSums
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.CardIntervalMod

/-!
# Prime-weighted sums of Maynard's sieve weights: main term and discrepancies

For a coordinate `m`, this module expands `∑_{N ≤ n < 2N} Λ(n + h_m) w_n`, with `w_n` Maynard's
sieve weights and `Λ` the von Mangoldt function, into its main term, a multiple of `mainTermTwo`,
and the discrepancies of `Λ` in the residue classes of the sieve, and bounds these under the dyadic
Elliott–Halberstam estimate `ElliottHalberstamAt`.

## Main results

* `eventually_abs_sum_vonMangoldt_mul_sieveWeight_sub_le`: under the Elliott–Halberstam estimate at
  level `θ`, for `R = N^e` with `e < θ/2`, the sum is eventually within `ε N` of its main term.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology
open WantedExt.NumberTheory.Polymath8b

/-- The von Mangoldt function restricted to `[a, b)`, as a finitely supported sequence. -/
private noncomputable def vonMangoldtIco (a b : ℕ) : ℕ →₀ ℝ :=
  Finsupp.onFinset (Finset.Ico a b)
    (fun n => if n ∈ Finset.Ico a b then ArithmeticFunction.vonMangoldt n else 0)
    (fun n hn => by
      by_contra h
      exact hn (by simp [h]))

/-- The primitive discrepancy of `Λ` on `[N + h_m, 2N + h_m)` at the modulus `W ∏ [dᵢ, eᵢ]` when
`d_m = e_m = 1` and this modulus is positive, and `0` otherwise. -/
private noncomputable def discrepancyTerm (W : ℕ) {k : ℕ} (h : Fin k → ℕ) (N : ℕ) (m : Fin k)
    (d e : Fin k → ℕ) : ℝ :=
  if d m = 1 ∧ e m = 1 then
    if hq : 0 < W * ∏ i, Nat.lcm (d i) (e i) then
      PrimeDistribution.primitiveDiscrepancy (vonMangoldtIco (N + h m) (2 * N + h m)) ⟨_, hq⟩
    else 0
  else 0

private theorem primitiveDiscrepancy_nonneg (α : ℕ →₀ ℝ) (q : ℕ+) :
    0 ≤ PrimeDistribution.primitiveDiscrepancy α q := by
  obtain ⟨a, ha⟩ := PrimeDistribution.primitiveDiscrepancy_attained α q
  rw [ha]
  exact abs_nonneg _

private theorem discrepancyTerm_nonneg (W : ℕ) {k : ℕ} (h : Fin k → ℕ) (N : ℕ) (m : Fin k)
    (d e : Fin k → ℕ) : 0 ≤ discrepancyTerm W h N m d e := by
  unfold discrepancyTerm
  split_ifs <;> first | exact primitiveDiscrepancy_nonneg _ _ | exact le_rfl

/-- **One power of a prime in a short interval.** For `N ≤ N'`, the sum of `Λ` over the multiples of
a prime `p` in `[N', N' + N)` is at most `log p`. -/
private theorem sum_vonMangoldt_dvd_prime_le {N N' : ℕ} (hN : N ≤ N') {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ (Finset.Ico N' (N' + N)).filter (fun n => p ∣ n),
      (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log p := by
  classical
  have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  set S := ((Finset.Ico N' (N' + N)).filter (fun n => p ∣ n)).filter
    (fun n => (ArithmeticFunction.vonMangoldt n : ℝ) ≠ 0) with hS
  have hrep : ∀ n ∈ S, ∃ j, n = p ^ j ∧ (ArithmeticFunction.vonMangoldt n : ℝ) = Real.log p := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_filter] at hn
    obtain ⟨⟨-, hpn⟩, hne⟩ := hn
    have hpp := (ArithmeticFunction.vonMangoldt_ne_zero_iff).mp hne
    obtain ⟨q, j, hq, hj, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpn)
    subst hqp
    exact ⟨j, rfl, by
      rw [ArithmeticFunction.vonMangoldt_apply_pow hj.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hp]⟩
  have hcard : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨i, hi, -⟩ := hrep a ha
    obtain ⟨j, hj, -⟩ := hrep b hb
    rw [hS, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at ha hb
    have key : ∀ {i j : ℕ}, N' ≤ p ^ i → p ^ j < N' + N → j ≤ i := by
      intro i j h1 h2
      by_contra hij
      push Not at hij
      have h3 : p ^ (i + 1) ≤ p ^ j := Nat.pow_le_pow_right hp.pos hij
      have h4 : 2 * p ^ i ≤ p ^ (i + 1) := by
        rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hp.two_le
      omega
    subst hi hj
    have h1 := key ha.1.1.1 hb.1.1.2
    have h2 := key hb.1.1.1 ha.1.1.2
    rw [le_antisymm h1 h2]
  calc ∑ n ∈ (Finset.Ico N' (N' + N)).filter (fun n => p ∣ n),
        (ArithmeticFunction.vonMangoldt n : ℝ)
      = ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ) := (Finset.sum_filter_ne_zero _).symm
    _ = ∑ _n ∈ S, Real.log p := Finset.sum_congr rfl fun n hn => by
        obtain ⟨j, -, h⟩ := hrep n hn; exact h
    _ = S.card * Real.log p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * Real.log p := by
        refine mul_le_mul_of_nonneg_right ?_ hlogp
        exact_mod_cast hcard
    _ = Real.log p := one_mul _

/-- **Prime powers sharing a factor with `q`.** For `N ≤ N'` and `q ≥ 1`, the sum of `Λ` over the
`n ∈ [N', N' + N)` not coprime to `q` is at most `log q`. -/
private theorem sum_vonMangoldt_not_coprime_le {N N' : ℕ} (hN : N ≤ N') {q : ℕ} (hq : 0 < q) :
    ∑ n ∈ (Finset.Ico N' (N' + N)).filter (fun n => ¬ Nat.Coprime n q),
      (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log q := by
  classical
  have h1 : ∑ n ∈ (Finset.Ico N' (N' + N)).filter (fun n => ¬ Nat.Coprime n q),
      (ArithmeticFunction.vonMangoldt n : ℝ) ≤
      ∑ n ∈ Finset.Ico N' (N' + N), ∑ p ∈ q.primeFactors,
        if p ∣ n then (ArithmeticFunction.vonMangoldt n : ℝ) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n _ => ?_
    have hnn : ∀ p, 0 ≤ if p ∣ n then (ArithmeticFunction.vonMangoldt n : ℝ) else 0 := fun p => by
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    by_cases h : Nat.Coprime n q
    · rw [ite_eq_right (not_not.mpr h)]
      exact Finset.sum_nonneg fun p _ => hnn p
    · rw [ite_eq_left h]
      obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have := Finset.single_le_sum (f := fun p => if p ∣ n then
        (ArithmeticFunction.vonMangoldt n : ℝ) else 0) (fun p _ => hnn p)
        (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩)
      rwa [ite_eq_left hpn] at this
  refine h1.trans ?_
  rw [Finset.sum_comm]
  calc ∑ p ∈ q.primeFactors, ∑ n ∈ Finset.Ico N' (N' + N),
        (if p ∣ n then (ArithmeticFunction.vonMangoldt n : ℝ) else 0)
      ≤ ∑ p ∈ q.primeFactors, Real.log p := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [← Finset.sum_filter]
        exact sum_vonMangoldt_dvd_prime_le hN (Nat.prime_of_mem_primeFactors hp)
    _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
        rw [Real.log_prod fun p hp => by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
    _ ≤ Real.log q := by
        refine Real.log_le_log (Finset.prod_pos fun p hp => by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) ?_
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)

/-- **The discrepancy of `Λ` on `[N', N' + N)`.** -/
private theorem discrepancy_vonMangoldtIco {N N' : ℕ} (hN' : 0 < N') (q : ℕ+) (a : ℕ) :
    PrimeDistribution.discrepancy (vonMangoldtIco N' (N' + N)) q a =
      ∑ n ∈ (Finset.Ico N' (N' + N)).filter (fun n => n ≡ a [MOD q]),
        (ArithmeticFunction.vonMangoldt n : ℝ) -
      (∑ n ∈ (Finset.Ico N' (N' + N)).filter (fun n => Nat.Coprime n q),
        (ArithmeticFunction.vonMangoldt n : ℝ)) / Nat.totient q := by
  classical
  have hsupp : ∀ g : ℕ → Prop, [DecidablePred g] →
      (vonMangoldtIco N' (N' + N)).sum (fun n v => if 0 < n ∧ g n then v else 0) =
        ∑ n ∈ (Finset.Ico N' (N' + N)).filter g, (ArithmeticFunction.vonMangoldt n : ℝ) := by
    intro g _
    unfold vonMangoldtIco
    rw [Finsupp.onFinset_sum _ (fun n => by simp), Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : 0 < n := lt_of_lt_of_le hN' (Finset.mem_Ico.mp hn).1
    simp only [hn, hn0, ite_true, true_and]
  unfold PrimeDistribution.discrepancy
  rw [hsupp (fun n => n % q = a % q), hsupp (fun n => Nat.Coprime n q)]
  rfl

/-- **Primes in a residue class and the discrepancy.** For `(a, q) = 1` and `N ≤ N'`, the sum of
`Λ` over the `n ∈ [N', N' + N)` with `n ≡ a (mod q)` differs from `(1/φ(q)) ∑ Λ` over the whole
interval by at most the primitive discrepancy plus `log q`. -/
private theorem abs_sum_vonMangoldt_modEq_sub_le {N N' : ℕ} (hN' : 0 < N') (hN : N ≤ N') (q : ℕ+)
    {a : ℕ} (ha : Nat.Coprime a q) :
    |∑ n ∈ (Finset.Ico N' (N' + N)).filter (fun n => n ≡ a [MOD q]),
        (ArithmeticFunction.vonMangoldt n : ℝ) -
      (∑ n ∈ Finset.Ico N' (N' + N), (ArithmeticFunction.vonMangoldt n : ℝ)) / Nat.totient q| ≤
      PrimeDistribution.primitiveDiscrepancy (vonMangoldtIco N' (N' + N)) q +
        Real.log (q : ℕ) := by
  classical
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr q.pos
  have hφ1 : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr q.pos
  have h1 := PrimeDistribution.abs_discrepancy_le_primitiveDiscrepancy
    (vonMangoldtIco N' (N' + N)) q (ZMod.unitOfCoprime a ha)
  rw [discrepancy_vonMangoldtIco hN'] at h1
  have hval : ∀ n : ℕ, n ≡ (ZMod.unitOfCoprime a ha).val.val [MOD q] ↔ n ≡ a [MOD q] := by
    intro n
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.ModEq, Nat.ModEq, Nat.mod_mod]
  simp only [hval] at h1
  have h2 := sum_vonMangoldt_not_coprime_le hN q.pos
  have h3 := Finset.sum_filter_add_sum_filter_not (Finset.Ico N' (N' + N))
    (fun n => Nat.Coprime n q) (fun n => (ArithmeticFunction.vonMangoldt n : ℝ))
  set S₁ := ∑ n ∈ (Finset.Ico N' (N' + N)).filter (fun n => n ≡ a [MOD q]),
        (ArithmeticFunction.vonMangoldt n : ℝ) with hS₁
  set S₂ := ∑ n ∈ (Finset.Ico N' (N' + N)).filter (fun n => Nat.Coprime n q),
        (ArithmeticFunction.vonMangoldt n : ℝ) with hS₂
  set S₃ := ∑ n ∈ (Finset.Ico N' (N' + N)).filter (fun n => ¬ Nat.Coprime n q),
        (ArithmeticFunction.vonMangoldt n : ℝ) with hS₃
  have hS₃0 : 0 ≤ S₃ := Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [← h3, add_div]
  have h4 : S₃ / Nat.totient q ≤ Real.log (q : ℕ) := (div_le_self hS₃0 hφ1).trans h2
  have h5 : 0 ≤ S₃ / Nat.totient q := div_nonneg hS₃0 hφ.le
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- **One pair `(d, e)` of the expansion.** The sum of `Λ(n + h_m)` over the `n ∈ [N, 2N)` with
`n ≡ v₀ (mod W)` and `[dᵢ, eᵢ] ∣ n + hᵢ` for all `i` differs, by at most the discrepancy of the pair
plus `log (W ∏ [dᵢ, eᵢ])`, from `(∑ Λ(n + h_m)) / (φ(W) ∏ φ([dᵢ, eᵢ]))` if `d_m = e_m = 1` and `dᵢ`,
`eⱼ` are coprime for `i ≠ j`, and from `0` otherwise. -/
private theorem abs_sum_vonMangoldt_filter_sub_le {k : ℕ} (h : Fin k → ℕ) {W v₀ : ℕ}
    (hW : 0 < W) (hv₀ : ∀ i, Nat.Coprime (v₀ + h i) W)
    (hdiff : ∀ i j, i ≠ j → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h i : ℤ) - h j) → p ∣ W)
    (m : Fin k) {N : ℕ} (hN : 1 ≤ N) {d e : Fin k → ℕ} (hd : IsSieveTuple W d)
    (he : IsSieveTuple W e) :
    |∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n =>
          n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i),
        (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) -
      (if d m = 1 ∧ e m = 1 ∧ CrossCoprime d e then
        (∑ n ∈ Finset.Ico N (2 * N), (ArithmeticFunction.vonMangoldt (n + h m) : ℝ)) /
          (Nat.totient W : ℝ) / ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ) else 0)| ≤
      discrepancyTerm W h N m d e + Real.log ((W * ∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) := by
  classical
  have hL0 : ∀ i, 0 < Nat.lcm (d i) (e i) := fun i =>
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd.ne_zero i) (he.ne_zero i))
  have hq : 0 < W * ∏ i, Nat.lcm (d i) (e i) :=
    Nat.mul_pos hW (Finset.prod_pos fun i _ => hL0 i)
  have hlogq : 0 ≤ Real.log ((W * ∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) :=
    Real.log_natCast_nonneg _
  have hdt0 : 0 ≤ discrepancyTerm W h N m d e := discrepancyTerm_nonneg W h N m d e
  have hshift : ∀ g : ℕ → ℝ, ∑ n ∈ Finset.Ico N (2 * N), g (n + h m) =
      ∑ n ∈ Finset.Ico (N + h m) (N + h m + N), g n := by
    intro g
    rw [Finset.sum_Ico_add' g N (2 * N) (h m)]
    congr 2
    omega
  by_cases hm1 : d m = 1 ∧ e m = 1
  · by_cases hC : CrossCoprime d e
    · rw [ite_eq_left ⟨hm1.1, hm1.2, hC⟩]
      obtain ⟨c, hc⟩ := exists_modEq_iff_of_crossCoprime h v₀ hW hd he hC
      obtain ⟨-, hLW, hLL⟩ := lcm_coprime_of_crossCoprime hd he hC
      set q := W * ∏ i, Nat.lcm (d i) (e i) with hqdef
      have hcc := (hc c).mpr (Nat.ModEq.refl c)
      have hcop : Nat.Coprime (c + h m) q := by
        rw [hqdef]
        refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun i _ => ?_)
        · have h1 : c + h m ≡ v₀ + h m [MOD W] := Nat.ModEq.add_right _ hcc.1
          rw [Nat.Coprime, h1.gcd_eq]
          exact hv₀ m
        · by_cases him : i = m
          · subst him
            rw [hm1.1, hm1.2]
            simp
          · refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpL hpc => ?_)
            have h2 : p ∣ c + h i := hpL.trans (hcc.2 i)
            have hpdiff : p ∣ Int.natAbs ((h i : ℤ) - h m) := by
              rw [← Int.natCast_dvd]
              have : ((h i : ℤ) - h m) = ((c + h i : ℕ) : ℤ) - ((c + h m : ℕ) : ℤ) := by
                push_cast; ring
              rw [this]
              exact dvd_sub (Int.natCast_dvd_natCast.mpr h2) (Int.natCast_dvd_natCast.mpr hpc)
            have hpW := hdiff i m him p hp hpdiff
            exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (hLW i) hpL hpW)
      have h1 := abs_sum_vonMangoldt_modEq_sub_le (N := N) (N' := N + h m) (by omega) (by omega)
        ⟨q, hq⟩ hcop
      have hφ : (Nat.totient q : ℝ) =
          Nat.totient W * ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ) := by
        rw [hqdef, Nat.totient_mul (Nat.Coprime.prod_right fun i _ => (hLW i).symm)]
        push_cast
        congr 1
        rw [← Nat.cast_prod]
        congr 1
        have : ∀ s : Finset (Fin k), Nat.totient (∏ i ∈ s, Nat.lcm (d i) (e i)) =
            ∏ i ∈ s, Nat.totient (Nat.lcm (d i) (e i)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.prod_insert hj, Nat.totient_mul, ih]
            exact Nat.Coprime.prod_right fun i hi => hLL j i fun h' => hj (h' ▸ hi)
        exact this Finset.univ
      have e1 : ∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n =>
            n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i),
          (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) =
          ∑ n ∈ (Finset.Ico (N + h m) (N + h m + N)).filter (fun n => n ≡ c + h m [MOD q]),
            (ArithmeticFunction.vonMangoldt n : ℝ) := by
        rw [Finset.sum_filter, Finset.sum_filter,
          ← hshift (fun n => if n ≡ c + h m [MOD q] then (ArithmeticFunction.vonMangoldt n : ℝ)
            else 0)]
        refine Finset.sum_congr rfl fun n _ => ?_
        have : (n + h m ≡ c + h m [MOD q]) ↔ n ≡ c [MOD q] :=
          ⟨fun h' => Nat.ModEq.add_right_cancel' (h m) h', fun h' => Nat.ModEq.add_right _ h'⟩
        simp only [this, hc n]
      have e2 : discrepancyTerm W h N m d e = PrimeDistribution.primitiveDiscrepancy
          (vonMangoldtIco (N + h m) (N + h m + N)) ⟨q, hq⟩ := by
        unfold discrepancyTerm
        rw [ite_eq_left hm1, dite_eq_left hq]
        have : 2 * N + h m = N + h m + N := by ring
        rw [this]
      rw [e1, e2, hshift fun n => (ArithmeticFunction.vonMangoldt n : ℝ), div_div, ← hφ]
      exact h1
    · rw [ite_eq_right (fun h' => hC h'.2.2), sub_zero]
      have hempty : (Finset.Ico N (2 * N)).filter (fun n =>
          n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun n _ =>
          not_sieve_conditions_of_not_crossCoprime h hdiff hd hC n
      rw [hempty, Finset.sum_empty, abs_zero]
      positivity
  · rw [ite_eq_right (fun h' => hm1 ⟨h'.1, h'.2.1⟩), sub_zero]
    have hLm : Nat.lcm (d m) (e m) ≠ 1 := by
      intro h1
      apply hm1
      exact ⟨Nat.dvd_one.mp (h1 ▸ Nat.dvd_lcm_left _ _),
        Nat.dvd_one.mp (h1 ▸ Nat.dvd_lcm_right _ _)⟩
    obtain ⟨p, hp, hpL⟩ := Nat.exists_prime_and_dvd hLm
    have hnn : 0 ≤ ∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n =>
          n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i),
        (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) :=
      Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
    rw [abs_of_nonneg hnn]
    have h1 : ∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n =>
          n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i),
        (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) ≤ Real.log p := by
      refine le_trans ?_ (sum_vonMangoldt_dvd_prime_le (N := N) (N' := N + h m) (by omega) hp)
      rw [Finset.sum_filter, Finset.sum_filter,
        ← hshift (fun n => if p ∣ n then (ArithmeticFunction.vonMangoldt n : ℝ) else 0)]
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases h2 : n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i
      · rw [ite_eq_left h2, ite_eq_left (hpL.trans (h2.2 m))]
      · rw [ite_eq_right h2]
        split_ifs
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact le_rfl
    have h2 : Real.log p ≤ Real.log ((W * ∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) := by
      refine Real.log_le_log (by exact_mod_cast hp.pos) ?_
      have h3 : p ∣ W * ∏ i, Nat.lcm (d i) (e i) :=
        (hpL.trans (Finset.dvd_prod_of_mem (fun i => Nat.lcm (d i) (e i))
          (Finset.mem_univ m))).trans (dvd_mul_left _ _)
      exact_mod_cast Nat.le_of_dvd hq h3
    linarith

/-- **Expansion of the prime-weighted sum of the sieve weights.** Let `W ≥ 1` be coprime to every
`v₀ + hᵢ` and divisible by every prime dividing a difference `hᵢ - hⱼ` (`i ≠ j`), and let `R ≥ 1`
and `N ≥ 1`. The sum `∑_{N ≤ n < 2N} Λ(n + h_m) w_n`, with `w_n = sieveWeight W v₀ h F R n`, differs
from `(∑_{N ≤ n < 2N} Λ(n + h_m)) / φ(W)` times `mainTermTwo W F R m` by at most
`(∑_d |λ_d|)² log(W R^{2k}) + ∑_{d, e} |λ_d λ_e| discrepancyTerm W h N m d e`, where
`λ_d = lamCoeff W F R d` and the entries of `d` and `e` run over `[1, R]`. -/
private theorem abs_sum_vonMangoldt_mul_sieveWeight_sub_le {k : ℕ} (h : Fin k → ℕ) {W v₀ : ℕ}
    (hW : 0 < W) (hv₀ : ∀ i, Nat.Coprime (v₀ + h i) W)
    (hdiff : ∀ i j, i ≠ j → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h i : ℤ) - h j) → p ∣ W)
    (F : (Fin k → ℝ) → ℝ) {R : ℝ} (hR : 1 ≤ R) (m : Fin k) {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Finset.Ico N (2 * N),
          (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) * sieveWeight W v₀ h F R n -
        (∑ n ∈ Finset.Ico N (2 * N), (ArithmeticFunction.vonMangoldt (n + h m) : ℝ)) /
          (Nat.totient W : ℝ) * mainTermTwo W F R m| ≤
      (∑ d ∈ tupleBox k ⌊R⌋₊, |lamCoeff W F R d|) ^ 2 * Real.log (W * R ^ (2 * k)) +
        ∑ d ∈ tupleBox k ⌊R⌋₊, ∑ e ∈ tupleBox k ⌊R⌋₊,
          |lamCoeff W F R d * lamCoeff W F R e| * discrepancyTerm W h N m d e := by
  classical
  set B := tupleBox k ⌊R⌋₊ with hB
  set lam := lamCoeff W F R with hlam
  set X := ∑ n ∈ Finset.Ico N (2 * N), (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) with hX
  set cnt : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun d e =>
    ∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n =>
      n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i),
        (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) with hcnt
  set ex : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun d e =>
    if d m = 1 ∧ e m = 1 ∧ CrossCoprime d e then
      X / (Nat.totient W : ℝ) / ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ) else 0 with hex
  have hS : ∑ n ∈ Finset.Ico N (2 * N),
      (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) * sieveWeight W v₀ h F R n =
      ∑ d ∈ B, ∑ e ∈ B, lam d * lam e * cnt d e := by
    have h1 : ∀ n, (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) * sieveWeight W v₀ h F R n =
        ∑ d ∈ B, ∑ e ∈ B, if n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i then
          lam d * lam e * (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) else 0 := by
      intro n
      unfold sieveWeight
      split_ifs with hn
      · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Nat.lcm_dvd_iff, forall_and, hn, true_and]
        split_ifs <;> simp_all [mul_comm]
      · simp [hn]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hM : X / (Nat.totient W : ℝ) * mainTermTwo W F R m =
      ∑ d ∈ B, ∑ e ∈ B, lam d * lam e * ex d e := by
    unfold mainTermTwo
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hex]
    split_ifs
    · ring
    · simp
  rw [hS, hM, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  set E := Real.log (W * R ^ (2 * k)) with hE
  have hpt : ∀ d ∈ B, ∀ e ∈ B, |lam d * lam e * (cnt d e - ex d e)| ≤
      |lam d| * |lam e| * E + |lam d * lam e| * discrepancyTerm W h N m d e := by
    intro d hd e he
    rw [abs_mul, ← abs_mul (lam d), ← mul_add]
    by_cases hz : lam d * lam e = 0
    · rw [hz]; simp
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hds := isSieveTuple_of_lamCoeff_ne_zero (left_ne_zero_of_mul hz)
    have hes := isSieveTuple_of_lamCoeff_ne_zero (right_ne_zero_of_mul hz)
    have h1 := abs_sum_vonMangoldt_filter_sub_le h hW hv₀ hdiff m hN hds hes
    refine h1.trans ?_
    rw [add_comm]
    refine add_le_add_left ?_ _
    refine Real.log_le_log ?_ ?_
    · have : 0 < W * ∏ i, Nat.lcm (d i) (e i) := Nat.mul_pos hW (Finset.prod_pos fun i _ =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hds.ne_zero i) (hes.ne_zero i)))
      exact_mod_cast this
    · push_cast
      refine mul_le_mul_of_nonneg_left ?_ hWpos.le
      calc ∏ i, (Nat.lcm (d i) (e i) : ℝ) ≤ ∏ _i : Fin k, R ^ 2 := by
            refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
            have hdi := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hd) i))
            have hei := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp he) i))
            have hfl : ((⌊R⌋₊ : ℕ) : ℝ) ≤ R := Nat.floor_le (by linarith)
            have h2 : (d i : ℝ) ≤ R := le_trans (by exact_mod_cast hdi.2) hfl
            have h3 : (e i : ℝ) ≤ R := le_trans (by exact_mod_cast hei.2) hfl
            have h4 : Nat.lcm (d i) (e i) ≤ d i * e i :=
              Nat.le_of_dvd (Nat.mul_pos hdi.1 hei.1) (Nat.lcm_dvd_mul _ _)
            calc (Nat.lcm (d i) (e i) : ℝ) ≤ (d i : ℝ) * e i := by exact_mod_cast h4
              _ ≤ R * R := mul_le_mul h2 h3 (by positivity) (by linarith)
              _ = R ^ 2 := (sq R).symm
        _ = R ^ (2 * k) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  calc |∑ d ∈ B, ∑ e ∈ B, lam d * lam e * (cnt d e - ex d e)|
      ≤ ∑ d ∈ B, ∑ e ∈ B, |lam d * lam e * (cnt d e - ex d e)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun d _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d ∈ B, ∑ e ∈ B, (|lam d| * |lam e| * E +
          |lam d * lam e| * discrepancyTerm W h N m d e) :=
        Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hpt d hd e he
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]

/-- **`n/φ(n) ≤ τ(n)`.** -/
private theorem self_div_totient_le_card_divisors {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / Nat.totient n ≤ n.divisors.card := by
  rw [self_div_totient_eq_prod hn, Nat.card_divisors hn]
  push_cast
  refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
  · have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    linarith
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have h1 : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
    have h3 : (1 : ℝ) ≤ n.factorization p := by exact_mod_cast h1
    have h4 : 1 / ((p : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith

/-- **Pairs with a given product of least common multiples.** For `n ≥ 1`, at most `τ(n)^{2k}`
pairs `(d, e)` have `∏ [dᵢ, eᵢ] = n`. -/
private theorem card_filter_prod_lcm_eq_le {k M n : ℕ} (hn : n ≠ 0) :
    ((tupleBox k M ×ˢ tupleBox k M).filter
      (fun x => ∏ i, Nat.lcm (x.1 i) (x.2 i) = n)).card ≤ n.divisors.card ^ (2 * k) := by
  classical
  have hsub : (tupleBox k M ×ˢ tupleBox k M).filter
      (fun x => ∏ i, Nat.lcm (x.1 i) (x.2 i) = n) ⊆
      (Fintype.piFinset fun _ : Fin k => n.divisors) ×ˢ
        (Fintype.piFinset fun _ : Fin k => n.divisors) := by
    rintro ⟨d, e⟩ hx
    rw [Finset.mem_filter] at hx
    have h1 : ∀ i, Nat.lcm (d i) (e i) ∣ n := fun i => by
      rw [← hx.2]
      exact Finset.dvd_prod_of_mem (fun i => Nat.lcm (d i) (e i)) (Finset.mem_univ i)
    exact Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i =>
        Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_left _ _).trans (h1 i), hn⟩,
       Fintype.mem_piFinset.mpr fun i =>
        Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_right _ _).trans (h1 i), hn⟩⟩
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, two_mul, pow_add]

/-- **Trivial bound for the discrepancy of `Λ`.** For `q ≤ N` and `N' ≥ 1`, the primitive
discrepancy of `Λ` on `[N', N' + N)` modulo `q` is at most `2 N log(N' + N) / φ(q)`. -/
private theorem primitiveDiscrepancy_vonMangoldtIco_le {N N' : ℕ} (hN' : 0 < N') (q : ℕ+)
    (hqN : (q : ℕ) ≤ N) :
    PrimeDistribution.primitiveDiscrepancy (vonMangoldtIco N' (N' + N)) q ≤
      2 * N * Real.log (N' + N) / Nat.totient q := by
  classical
  obtain ⟨a, ha⟩ := PrimeDistribution.primitiveDiscrepancy_attained
    (vonMangoldtIco N' (N' + N)) q
  rw [ha, discrepancy_vonMangoldtIco hN']
  have hq0 : 0 < (q : ℕ) := q.pos
  have hqr : (0 : ℝ) < (q : ℕ) := by exact_mod_cast hq0
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hφq : (Nat.totient q : ℝ) ≤ (q : ℕ) := by exact_mod_cast Nat.totient_le _
  have hlog0 : 0 ≤ Real.log (N' + N) := by
    have := Real.log_natCast_nonneg (N' + N)
    push_cast at this
    exact this
  have hterm : ∀ n ∈ Finset.Ico N' (N' + N), (ArithmeticFunction.vonMangoldt n : ℝ) ≤
      Real.log (N' + N) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
    · exact_mod_cast lt_of_lt_of_le hN' hn.1
    · exact_mod_cast hn.2.le
  have hbound : ∀ g : ℕ → Prop, [DecidablePred g] →
      ∑ n ∈ (Finset.Ico N' (N' + N)).filter g, (ArithmeticFunction.vonMangoldt n : ℝ) ≤
        ((Finset.Ico N' (N' + N)).filter g).card * Real.log (N' + N) := by
    intro g _
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun n hn => hterm n (Finset.mem_filter.mp hn).1
  have hnn : ∀ g : ℕ → Prop, [DecidablePred g] →
      0 ≤ ∑ n ∈ (Finset.Ico N' (N' + N)).filter g, (ArithmeticFunction.vonMangoldt n : ℝ) :=
    fun g _ => Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
  have hS₁ : ∑ n ∈ (Finset.Ico N' (N' + N)).filter (fun n => n ≡ a.val.val [MOD q]),
      (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 2 * N * Real.log (N' + N) / Nat.totient q := by
    refine (hbound _).trans ?_
    have hcard : (((Finset.Ico N' (N' + N)).filter
        (fun n => n ≡ a.val.val [MOD q])).card : ℝ) ≤ N / (q : ℕ) + 1 := by
      have h1 := Nat.Ico_filter_modEq_card (a := N') (b := N' + N) hq0 a.val.val
      have h2 : (((Finset.Ico N' (N' + N)).filter
        (fun n => n ≡ a.val.val [MOD q])).card : ℤ) ≤
          ⌈(((N' + N : ℕ) : ℚ) - (a.val.val : ℕ)) / ((q : ℕ) : ℚ)⌉ -
            ⌈((N' : ℚ) - (a.val.val : ℕ)) / ((q : ℕ) : ℚ)⌉ := by
        rw [h1]
        refine max_le le_rfl (sub_nonneg.mpr (Int.ceil_mono ?_))
        have : (0 : ℚ) < ((q : ℕ) : ℚ) := by exact_mod_cast hq0
        refine div_le_div_of_nonneg_right ?_ this.le
        push_cast
        have : (0 : ℚ) ≤ N := by positivity
        linarith
      have h3 : ((((Finset.Ico N' (N' + N)).filter
        (fun n => n ≡ a.val.val [MOD q])).card : ℤ) : ℚ) ≤ (N : ℚ) / ((q : ℕ) : ℚ) + 1 := by
        have h4 := Int.ceil_lt_add_one ((((N' + N : ℕ) : ℚ) - (a.val.val : ℕ)) / ((q : ℕ) : ℚ))
        have h5 := Int.le_ceil (((N' : ℚ) - (a.val.val : ℕ)) / ((q : ℕ) : ℚ))
        have h6 : (((N' + N : ℕ) : ℚ) - (a.val.val : ℕ)) / ((q : ℕ) : ℚ) =
            ((N' : ℚ) - (a.val.val : ℕ)) / ((q : ℕ) : ℚ) + (N : ℚ) / ((q : ℕ) : ℚ) := by
          push_cast; ring
        rw [h6] at h2 h4
        have h7 : ((((Finset.Ico N' (N' + N)).filter
          (fun n => n ≡ a.val.val [MOD q])).card : ℤ) : ℚ) ≤
          ((⌈((N' : ℚ) - (a.val.val : ℕ)) / ((q : ℕ) : ℚ) + (N : ℚ) / ((q : ℕ) : ℚ)⌉ -
            ⌈((N' : ℚ) - (a.val.val : ℕ)) / ((q : ℕ) : ℚ)⌉ : ℤ) : ℚ) := by exact_mod_cast h2
        rw [Int.cast_sub] at h7
        linarith
      have h8 := (Rat.cast_le (K := ℝ)).mpr h3
      push_cast at h8
      exact h8
    have hNq : (1 : ℝ) ≤ N / (q : ℕ) := by
      rw [le_div_iff₀ hqr, one_mul]
      exact_mod_cast hqN
    calc _ ≤ (N / (q : ℕ) + 1) * Real.log (N' + N) := mul_le_mul_of_nonneg_right hcard hlog0
      _ ≤ (2 * (N / (q : ℕ))) * Real.log (N' + N) := by
          refine mul_le_mul_of_nonneg_right ?_ hlog0; linarith
      _ ≤ (2 * (N / Nat.totient q)) * Real.log (N' + N) := by gcongr
      _ = 2 * N * Real.log (N' + N) / Nat.totient q := by ring
  have hS₂ : (∑ n ∈ (Finset.Ico N' (N' + N)).filter (fun n => Nat.Coprime n q),
      (ArithmeticFunction.vonMangoldt n : ℝ)) / Nat.totient q ≤
      2 * N * Real.log (N' + N) / Nat.totient q := by
    refine div_le_div_of_nonneg_right ((hbound _).trans ?_) hφ.le
    refine mul_le_mul_of_nonneg_right ?_ hlog0
    have h1 : (((Finset.Ico N' (N' + N)).filter (fun n => Nat.Coprime n q)).card : ℝ) ≤ N := by
      have := Finset.card_filter_le (Finset.Ico N' (N' + N)) (fun n => Nat.Coprime n q)
      rw [Nat.card_Ico, Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    have : (0 : ℝ) ≤ N := by positivity
    linarith
  have h1 := hnn (fun n => n ≡ a.val.val [MOD q])
  have h2 := div_nonneg (hnn (fun n => Nat.Coprime n q)) hφ.le
  rw [abs_le]
  constructor <;> linarith

private theorem vonMangoldtIco_apply (a b n : ℕ) :
    vonMangoldtIco a b n =
      if n ∈ Finset.Ico a b then (ArithmeticFunction.vonMangoldt n : ℝ) else 0 := rfl

/-- **The dyadic von Mangoldt sequence at an integer scale.** -/
private theorem dyadicVonMangoldt_natCast {N' : ℕ} (hN' : 0 < N') :
    PrimeDistribution.dyadicVonMangoldt (N' : ℝ) = vonMangoldtIco N' (N' + (N' + 1)) := by
  ext n
  rw [PrimeDistribution.dyadicVonMangoldt_apply _ (by exact_mod_cast hN'), vonMangoldtIco_apply]
  have hiff : ((N' : ℝ) ≤ n ∧ (n : ℝ) ≤ 2 * N') ↔ n ∈ Finset.Ico N' (N' + (N' + 1)) := by
    rw [Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : N' ≤ n := by exact_mod_cast h1
      have h2' : n ≤ 2 * N' := by exact_mod_cast h2
      omega
    · rintro ⟨h1, h2⟩
      have h2' : n ≤ 2 * N' := by omega
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2'⟩
  simp only [hiff]

/-- **Shortening the interval changes the discrepancy little.** For `K ≤ K'`, the primitive
discrepancy of `Λ` on `[N', N' + K)` exceeds that on `[N', N' + K')` by at most
`2 (K' - K) log(N' + K')`. -/
private theorem primitiveDiscrepancy_vonMangoldtIco_le_add {N' K K' : ℕ} (hN' : 0 < N')
    (hK : K ≤ K') (q : ℕ+) :
    PrimeDistribution.primitiveDiscrepancy (vonMangoldtIco N' (N' + K)) q ≤
      PrimeDistribution.primitiveDiscrepancy (vonMangoldtIco N' (N' + K')) q +
        2 * ((K' : ℝ) - K) * Real.log (N' + K') := by
  classical
  obtain ⟨a, ha⟩ := PrimeDistribution.primitiveDiscrepancy_attained
    (vonMangoldtIco N' (N' + K)) q
  have h1 := PrimeDistribution.abs_discrepancy_le_primitiveDiscrepancy
    (vonMangoldtIco N' (N' + K')) q a
  rw [ha]
  rw [discrepancy_vonMangoldtIco hN'] at h1 ⊢
  have hφ1 : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr q.pos
  have hlog0 : 0 ≤ Real.log (N' + K') := by
    have := Real.log_natCast_nonneg (N' + K')
    push_cast at this
    exact this
  have hsplit : ∀ g : ℕ → Prop, [DecidablePred g] →
      ∑ n ∈ (Finset.Ico N' (N' + K')).filter g, (ArithmeticFunction.vonMangoldt n : ℝ) =
        ∑ n ∈ (Finset.Ico N' (N' + K)).filter g, (ArithmeticFunction.vonMangoldt n : ℝ) +
          ∑ n ∈ (Finset.Ico (N' + K) (N' + K')).filter g,
            (ArithmeticFunction.vonMangoldt n : ℝ) := by
    intro g _
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  have hsmall : ∀ g : ℕ → Prop, [DecidablePred g] →
      ∑ n ∈ (Finset.Ico (N' + K) (N' + K')).filter g, (ArithmeticFunction.vonMangoldt n : ℝ) ≤
        ((K' : ℝ) - K) * Real.log (N' + K') := by
    intro g _
    calc ∑ n ∈ (Finset.Ico (N' + K) (N' + K')).filter g, (ArithmeticFunction.vonMangoldt n : ℝ)
        ≤ ∑ _n ∈ (Finset.Ico (N' + K) (N' + K')).filter g, Real.log (N' + K') := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn' := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
          refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
          · exact_mod_cast (by omega : 0 < n)
          · exact_mod_cast hn'.2.le
      _ = ((Finset.Ico (N' + K) (N' + K')).filter g).card * Real.log (N' + K') := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K' : ℝ) - K) * Real.log (N' + K') := by
          refine mul_le_mul_of_nonneg_right ?_ hlog0
          have h2 := Finset.card_filter_le (Finset.Ico (N' + K) (N' + K')) g
          rw [Nat.card_Ico] at h2
          have h3 : ((Finset.Ico (N' + K) (N' + K')).filter g).card ≤ K' - K := by omega
          rw [← Nat.cast_sub hK]
          exact_mod_cast h3
  have hnn : ∀ g : ℕ → Prop, [DecidablePred g] →
      0 ≤ ∑ n ∈ (Finset.Ico (N' + K) (N' + K')).filter g,
        (ArithmeticFunction.vonMangoldt n : ℝ) :=
    fun g _ => Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
  have e1 := hsplit (fun n => n ≡ a.val.val [MOD q])
  have e2 := hsplit (fun n => Nat.Coprime n q)
  have s1 := hsmall (fun n => n ≡ a.val.val [MOD q])
  have s2 := (div_le_self (hnn (fun n => Nat.Coprime n q)) hφ1).trans
    (hsmall (fun n => Nat.Coprime n q))
  have p1 := hnn (fun n => n ≡ a.val.val [MOD q])
  have p2 := div_nonneg (hnn (fun n => Nat.Coprime n q)) (zero_le_one.trans hφ1)
  rw [e1, e2, add_div] at h1
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- **The Elliott–Halberstam estimate on `[N + h₀, 2N + h₀)`.** Under the estimate at level `θ`,
the primitive discrepancies of `Λ` on `[N + h₀, 2N + h₀)` summed over the moduli
`q ≤ W N^{θ - 2δ}` are `O(N / (log N)^A)`. -/
private theorem exists_eventually_sum_primitiveDiscrepancy_le {θ δ : ℝ}
    (hEH : ElliottHalberstamAt θ) (hδ : 0 < δ) (hδθ : δ < θ / 2) (hθ1 : θ ≤ 1) (W h₀ : ℕ)
    {A : ℕ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∑ q ∈ Finset.Icc 1 ⌊(W : ℝ) * (N : ℝ) ^ (θ - 2 * δ)⌋₊, (if hq : 0 < q then
        PrimeDistribution.primitiveDiscrepancy
          (vonMangoldtIco (N + h₀) (N + h₀ + N)) ⟨q, hq⟩ else 0) ≤ C * N / Real.log N ^ A := by
  set Q : ℝ → ℕ := fun x => ⌊(W : ℝ) * x ^ (θ - 2 * δ)⌋₊ with hQ
  have hQsub : SubpowerBound (fun x => (Q x : ℝ)) (fun x => x ^ θ) := by
    intro δ' hδ'
    refine Asymptotics.IsBigO.of_bound W ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : (0 : ℝ) < x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast, abs_of_pos (by positivity),
      ← Real.rpow_add hx0]
    refine (Nat.floor_le (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  obtain ⟨C, hC0, hC⟩ := hEH Q hQsub A (by exact_mod_cast hA)
  refine ⟨2 * C + 1, by linarith, ?_⟩
  have hxN : Tendsto (fun N : ℕ => ((N + h₀ : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat h₀)
  set K : ℝ := 6 * W * (h₀ + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hlo := isLittleO_log_rpow_rpow_atTop ((A + 1 : ℕ) : ℝ) (s := 2 * δ) (by linarith)
  have hb := tendsto_natCast_atTop_atTop.eventually
    (hlo.bound (show (0 : ℝ) < 1 / (K + 1) by positivity))
  filter_upwards [hxN.eventually hC, hb, eventually_ge_atTop (max 4 h₀)] with N hN hbN hN4
  have hN4' : 4 ≤ N := le_trans (le_max_left _ _) hN4
  have hNh : h₀ ≤ N := le_trans (le_max_right _ _) hN4
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4'
  have hNpos : (0 : ℝ) < N := by linarith
  have hhr : (h₀ : ℝ) ≤ N := by exact_mod_cast hNh
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_three
    linarith
  have hL0 : 0 < L := by linarith
  have hx0 : (0 : ℝ) < ((N + h₀ : ℕ) : ℝ) := by push_cast; positivity
  have hθ' : 0 < θ - 2 * δ := by linarith
  -- comparison of the sums
  set M := ⌊(W : ℝ) * (N : ℝ) ^ (θ - 2 * δ)⌋₊ with hM
  have hMQ : M ≤ Q ((N + h₀ : ℕ) : ℝ) := by
    simp only [hQ, hM]
    refine Nat.floor_le_floor ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.rpow_le_rpow hNpos.le ?_ hθ'.le
    push_cast; linarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)]
  have hMle : (M : ℝ) ≤ W * (N : ℝ) ^ (θ - 2 * δ) := Nat.floor_le (by positivity)
  have hterm : ∀ q ∈ Finset.Icc 1 M, (if hq : 0 < q then
        PrimeDistribution.primitiveDiscrepancy
          (vonMangoldtIco (N + h₀) (N + h₀ + N)) ⟨q, hq⟩ else 0) ≤
      (if hq : 0 < q then PrimeDistribution.primitiveDiscrepancy
        (PrimeDistribution.dyadicVonMangoldt ((N + h₀ : ℕ) : ℝ)) ⟨q, hq⟩ else 0) +
        6 * (h₀ + 1) * L := by
    intro q hq
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    rw [dite_eq_left hq0, dite_eq_left hq0, dyadicVonMangoldt_natCast (by omega : 0 < N + h₀)]
    refine (primitiveDiscrepancy_vonMangoldtIco_le_add (by omega) (by omega : N ≤ N + h₀ + 1)
      ⟨q, hq0⟩).trans ?_
    refine add_le_add_right ?_ _
    push_cast
    have h1 : Real.log (N + h₀ + (N + h₀ + 1)) ≤ 3 * L := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hL, ← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      nlinarith [sq_nonneg ((N : ℝ) - 4)]
    calc 2 * ((N : ℝ) + h₀ + 1 - N) * Real.log (N + h₀ + (N + h₀ + 1))
        = 2 * (h₀ + 1) * Real.log (N + h₀ + (N + h₀ + 1)) := by ring
      _ ≤ 2 * (h₀ + 1) * (3 * L) := by gcongr
      _ = 6 * (h₀ + 1) * L := by ring
  have hdisc0 : ∀ q : ℕ, 0 ≤ (if hq : 0 < q then PrimeDistribution.primitiveDiscrepancy
      (PrimeDistribution.dyadicVonMangoldt ((N + h₀ : ℕ) : ℝ)) ⟨q, hq⟩ else 0) := fun q => by
    split_ifs
    · exact primitiveDiscrepancy_nonneg _ _
    · exact le_rfl
  have hsum1 : ∑ q ∈ Finset.Icc 1 M, (if hq : 0 < q then
        PrimeDistribution.primitiveDiscrepancy
          (vonMangoldtIco (N + h₀) (N + h₀ + N)) ⟨q, hq⟩ else 0) ≤
      C * ((N + h₀ : ℕ) : ℝ) / Real.log ((N + h₀ : ℕ) : ℝ) ^ (A : ℝ) + M * (6 * (h₀ + 1) * L) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    refine add_le_add_left (le_trans ?_ hN) _
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMQ)
      fun q _ _ => hdisc0 q
  refine hsum1.trans ?_
  have h1 : C * ((N + h₀ : ℕ) : ℝ) / Real.log ((N + h₀ : ℕ) : ℝ) ^ (A : ℝ) ≤
      2 * C * N / L ^ A := by
    rw [Real.rpow_natCast]
    have hlogle : L ≤ Real.log ((N + h₀ : ℕ) : ℝ) :=
      Real.log_le_log hNpos (by push_cast; linarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)])
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hL0.le hlogle A)
    push_cast
    nlinarith
  have h2 : (M : ℝ) * (6 * (h₀ + 1) * L) ≤ N / L ^ A := by
    rw [le_div_iff₀ (by positivity)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast, abs_of_pos (by positivity),
      abs_of_pos (by positivity)] at hbN
    have h3 : (N : ℝ) ^ (θ - 2 * δ) * (N : ℝ) ^ (2 * δ) ≤ N := by
      rw [← Real.rpow_add hNpos]
      calc (N : ℝ) ^ (θ - 2 * δ + 2 * δ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = N := Real.rpow_one _
    calc (M : ℝ) * (6 * (h₀ + 1) * L) * L ^ A
        ≤ (W * (N : ℝ) ^ (θ - 2 * δ)) * (6 * (h₀ + 1) * L) * L ^ A := by gcongr
      _ = K * (N : ℝ) ^ (θ - 2 * δ) * L ^ (A + 1) := by rw [hK, pow_succ]; ring
      _ ≤ K * (N : ℝ) ^ (θ - 2 * δ) * (1 / (K + 1) * (N : ℝ) ^ (2 * δ)) := by gcongr
      _ = K / (K + 1) * ((N : ℝ) ^ (θ - 2 * δ) * (N : ℝ) ^ (2 * δ)) := by ring
      _ ≤ 1 * N := by
          refine mul_le_mul ?_ h3 (by positivity) zero_le_one
          rw [div_le_one (by linarith)]; linarith
      _ = N := one_mul _
  calc _ ≤ 2 * C * N / L ^ A + N / L ^ A := add_le_add h1 h2
    _ = (2 * C + 1) * N / L ^ A := by ring

/-- **Reducing the discrepancy sum to one modulus variable.** If `|F| ≤ B`, `F(t) = 0` unless
`∑ tᵢ < 1`, and `R > 1`, then for every `V > 0` the sum `∑_{d, e} |λ_d λ_e| discrepancyTerm W h N m
d e` is at most `(B (∑_{n ≤ R} 1/φ(n))^k)²` times `V ∑_n D(n) + V⁻¹ ∑_n τ(n)^{4k} D(n)`, the last
two sums running over `n ≤ R²`, where `D(n)` is the primitive discrepancy of `Λ` on
`[N + h_m, 2N + h_m)` at the modulus `W n`. -/
private theorem sum_discrepancyTerm_le {k : ℕ} (h : Fin k → ℕ) {W : ℕ}
    (F : (Fin k → ℝ) → ℝ) {B : ℝ} (hB : ∀ x, |F x| ≤ B) (hsupp : ∀ x, F x ≠ 0 → ∑ i, x i < 1)
    {R : ℝ} (hR : 1 < R) (N : ℕ) (m : Fin k) {V : ℝ} (hV : 0 < V) :
    ∑ d ∈ tupleBox k ⌊R⌋₊, ∑ e ∈ tupleBox k ⌊R⌋₊,
        |lamCoeff W F R d * lamCoeff W F R e| * discrepancyTerm W h N m d e ≤
      (B * (∑ n ∈ Finset.Icc 1 ⌊R⌋₊, (1 : ℝ) / Nat.totient n) ^ k) ^ 2 *
        (V * ∑ n ∈ Finset.Icc 1 ⌊R ^ 2⌋₊, (if hq : 0 < W * n then
            PrimeDistribution.primitiveDiscrepancy
              (vonMangoldtIco (N + h m) (N + h m + N)) ⟨W * n, hq⟩ else 0) +
          1 / V * ∑ n ∈ Finset.Icc 1 ⌊R ^ 2⌋₊, (n.divisors.card : ℝ) ^ (4 * k) *
            (if hq : 0 < W * n then PrimeDistribution.primitiveDiscrepancy
              (vonMangoldtIco (N + h m) (N + h m + N)) ⟨W * n, hq⟩ else 0)) := by
  classical
  set Bx := tupleBox k ⌊R⌋₊ with hBx
  set X := ⌊R ^ 2⌋₊ with hX
  set Lm := B * (∑ n ∈ Finset.Icc 1 ⌊R⌋₊, (1 : ℝ) / Nat.totient n) ^ k with hLm
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLm0 : 0 ≤ Lm := by
    rw [hLm]
    exact mul_nonneg hB0 (pow_nonneg (Finset.sum_nonneg fun t _ => by positivity) k)
  set D : ℕ → ℝ := fun n => if hq : 0 < W * n then PrimeDistribution.primitiveDiscrepancy
      (vonMangoldtIco (N + h m) (N + h m + N)) ⟨W * n, hq⟩ else 0 with hD
  have hD0 : ∀ n, 0 ≤ D n := fun n => by
    simp only [hD]
    split_ifs
    · exact primitiveDiscrepancy_nonneg _ _
    · exact le_rfl
  set ℓ : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun x => ∏ i, Nat.lcm (x.1 i) (x.2 i) with hℓ
  have hdt : ∀ d e, discrepancyTerm W h N m d e ≤ D (ℓ (d, e)) := by
    intro d e
    unfold discrepancyTerm
    simp only [hD, hℓ]
    rw [show 2 * N + h m = N + h m + N by ring]
    by_cases h1 : d m = 1 ∧ e m = 1
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      exact hD0 (ℓ (d, e))
  have hdt0 : ∀ d e, 0 ≤ discrepancyTerm W h N m d e := discrepancyTerm_nonneg W h N m
  have hpt : ∀ x ∈ Bx ×ˢ Bx, |lamCoeff W F R x.1 * lamCoeff W F R x.2| *
      discrepancyTerm W h N m x.1 x.2 ≤
      if ℓ x ∈ Finset.Icc 1 X then Lm ^ 2 * D (ℓ x) else 0 := by
    rintro ⟨d, e⟩ hx
    rw [Finset.mem_product] at hx
    simp only
    by_cases hz : lamCoeff W F R d * lamCoeff W F R e = 0
    · rw [hz, abs_zero, zero_mul]
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (hD0 _)
      · exact le_rfl
    · have hdz := left_ne_zero_of_mul hz
      have hez := right_ne_zero_of_mul hz
      have hds := isSieveTuple_of_lamCoeff_ne_zero hdz
      have hes := isSieveTuple_of_lamCoeff_ne_zero hez
      have hdR := prod_lt_of_lamCoeff_ne_zero hsupp hR hdz
      have heR := prod_lt_of_lamCoeff_ne_zero hsupp hR hez
      have hmem : ℓ (d, e) ∈ Finset.Icc 1 X := by
        rw [Finset.mem_Icc]
        refine ⟨Finset.prod_pos fun i _ =>
          Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hds.ne_zero i) (hes.ne_zero i)), ?_⟩
        refine Nat.le_floor ?_
        have h1 : ℓ (d, e) ≤ (∏ i, d i) * ∏ i, e i := by
          simp only [hℓ]
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod fun i _ => Nat.le_of_dvd
            (Nat.mul_pos (Nat.pos_of_ne_zero (hds.ne_zero i))
              (Nat.pos_of_ne_zero (hes.ne_zero i))) (Nat.lcm_dvd_mul _ _)
        calc ((ℓ (d, e) : ℕ) : ℝ) ≤ ((∏ i, d i : ℕ) : ℝ) * ((∏ i, e i : ℕ) : ℝ) := by
              exact_mod_cast h1
          _ ≤ R * R := mul_le_mul hdR.le heR.le (by positivity) (by linarith)
          _ = R ^ 2 := (sq R).symm
      rw [ite_eq_left hmem, abs_mul, sq]
      refine mul_le_mul (mul_le_mul (abs_lamCoeff_le W F hB R d) (abs_lamCoeff_le W F hB R e)
        (abs_nonneg _) hLm0) (hdt d e) (hdt0 d e) (mul_nonneg hLm0 hLm0)
  rw [← Finset.sum_product' Bx Bx (fun d e => |lamCoeff W F R d * lamCoeff W F R e| *
    discrepancyTerm W h N m d e)]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hfib : ∑ x ∈ (Bx ×ˢ Bx).filter (fun x => ℓ x ∈ Finset.Icc 1 X), D (ℓ x) =
      ∑ n ∈ Finset.Icc 1 X, ∑ x ∈ ((Bx ×ˢ Bx).filter (fun x => ℓ x ∈ Finset.Icc 1 X)).filter
        (fun x => ℓ x = n), D (ℓ x) :=
    (Finset.sum_fiberwise_of_maps_to (fun x hx => (Finset.mem_filter.mp hx).2) _).symm
  rw [hfib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn0 : n ≠ 0 := by
    have := (Finset.mem_Icc.mp hn).1
    omega
  have h1 : ∑ x ∈ ((Bx ×ˢ Bx).filter (fun x => ℓ x ∈ Finset.Icc 1 X)).filter
        (fun x => ℓ x = n), D (ℓ x) ≤ (n.divisors.card : ℝ) ^ (2 * k) * D n := by
    calc _ = ∑ _x ∈ ((Bx ×ˢ Bx).filter (fun x => ℓ x ∈ Finset.Icc 1 X)).filter
          (fun x => ℓ x = n), D n := Finset.sum_congr rfl fun x hx => by
            rw [(Finset.mem_filter.mp hx).2]
      _ = (((Bx ×ˢ Bx).filter (fun x => ℓ x ∈ Finset.Icc 1 X)).filter
          (fun x => ℓ x = n)).card * D n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n.divisors.card : ℝ) ^ (2 * k) * D n := by
          refine mul_le_mul_of_nonneg_right ?_ (hD0 n)
          have h2 := card_filter_prod_lcm_eq_le (k := k) (M := ⌊R⌋₊) hn0
          have h3 : (((Bx ×ˢ Bx).filter (fun x => ℓ x ∈ Finset.Icc 1 X)).filter
              (fun x => ℓ x = n)).card ≤ ((Bx ×ˢ Bx).filter (fun x => ℓ x = n)).card := by
            refine Finset.card_le_card fun x hx => ?_
            rw [Finset.mem_filter, Finset.mem_filter] at hx
            exact Finset.mem_filter.mpr ⟨hx.1.1, hx.2⟩
          exact_mod_cast h3.trans h2
  refine h1.trans ?_
  change (n.divisors.card : ℝ) ^ (2 * k) * D n ≤
    V * D n + 1 / V * ((n.divisors.card : ℝ) ^ (4 * k) * D n)
  set t := (n.divisors.card : ℝ) ^ (2 * k) with ht
  have ht4 : (n.divisors.card : ℝ) ^ (4 * k) = t ^ 2 := by rw [ht, ← pow_mul]; ring_nf
  rw [ht4]
  have ht0 : 0 ≤ t := by positivity
  have hkey : t ≤ V + 1 / V * t ^ 2 := by
    have h4 : V + 1 / V * t ^ 2 - 2 * t = (V - t) ^ 2 / V := by field_simp; ring
    have h5 : 0 ≤ (V - t) ^ 2 / V := by positivity
    linarith
  calc t * D n ≤ (V + 1 / V * t ^ 2) * D n := mul_le_mul_of_nonneg_right hkey (hD0 n)
    _ = V * D n + 1 / V * (t ^ 2 * D n) := by ring

/-- **Moments of the divisor function against the trivial bound.** For `W X ≤ N`, `W ≥ 1` and
`N' ≥ 1`, `∑_{n ≤ X} τ(n)^j Δ*(W n) ≤ 2 N log(N' + N) (1 + log X)^{2^{j+1}}`, where `Δ*(q)` is the
primitive discrepancy of `Λ` on `[N', N' + N)` modulo `q`. -/
private theorem sum_card_divisors_pow_mul_discrepancy_le {W : ℕ} (hW : 0 < W) {N N' X : ℕ}
    (hN' : 0 < N') (hWX : W * X ≤ N) (j : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ j *
        (if hq : 0 < W * n then PrimeDistribution.primitiveDiscrepancy
          (vonMangoldtIco N' (N' + N)) ⟨W * n, hq⟩ else 0) ≤
      2 * N * Real.log (N' + N) * (1 + Real.log X) ^ 2 ^ (j + 1) := by
  have hlog0 : 0 ≤ Real.log (N' + N) := by
    have := Real.log_natCast_nonneg (N' + N)
    push_cast at this
    exact this
  refine le_trans (Finset.sum_le_sum fun n hn => ?_)
    ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left
      (MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le (j + 1) X) (by positivity)))
  rw [Finset.mem_Icc] at hn
  have hq : 0 < W * n := Nat.mul_pos hW hn.1
  rw [dite_eq_left hq]
  have h1 := primitiveDiscrepancy_vonMangoldtIco_le (N := N) hN' ⟨W * n, hq⟩
    (le_trans (Nat.mul_le_mul_left W hn.2) hWX)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
  have hφn : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.mpr hn.1
  have hφle : (Nat.totient n : ℝ) ≤ Nat.totient (W * n) := by
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hq)
      (Nat.totient_dvd_of_dvd (dvd_mul_left n W))
  have h2 := self_div_totient_le_card_divisors (n := n) (by omega)
  have h3 : 1 / (Nat.totient n : ℝ) ≤ n.divisors.card / n := by
    rw [le_div_iff₀ hn0]
    calc 1 / (Nat.totient n : ℝ) * n = n / Nat.totient n := by ring
      _ ≤ _ := h2
  calc (n.divisors.card : ℝ) ^ j * PrimeDistribution.primitiveDiscrepancy
        (vonMangoldtIco N' (N' + N)) ⟨W * n, hq⟩
      ≤ (n.divisors.card : ℝ) ^ j * (2 * N * Real.log (N' + N) / Nat.totient (W * n)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (n.divisors.card : ℝ) ^ j * (2 * N * Real.log (N' + N) / Nat.totient n) := by
        gcongr
    _ = (n.divisors.card : ℝ) ^ j * (2 * N * Real.log (N' + N)) * (1 / Nat.totient n) := by ring
    _ ≤ (n.divisors.card : ℝ) ^ j * (2 * N * Real.log (N' + N)) * (n.divisors.card / n) := by
        gcongr
    _ = 2 * N * Real.log (N' + N) * ((n.divisors.card : ℝ) ^ (j + 1) / n) := by
        rw [pow_succ]; ring

/-- **The weighted discrepancies under Elliott–Halberstam.** Let `F` be a Lipschitz profile and
`W ≥ 1`. Under the Elliott–Halberstam estimate at level `θ ≤ 1`, for `R = N^{θ/2 - δ}` with
`0 < δ < θ/2` and every `ε > 0`, the sum `∑_{d, e} |λ_d λ_e| discrepancyTerm W h N m d e` over
entries in `[1, R]`, where `λ_d = lamCoeff W F R d`, is at most `ε N` for all large `N`. -/
private theorem eventually_sum_discrepancyTerm_le {k : ℕ} (h : Fin k → ℕ) {W : ℕ} (hW : 0 < W)
    (F : (Fin k → ℝ) → ℝ) (hF : IsLipschitzProfile k F) {θ δ : ℝ} (hθ1 : θ ≤ 1)
    (hEH : ElliottHalberstamAt θ) (hδ : 0 < δ) (hδθ : δ < θ / 2) (m : Fin k) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∑ d ∈ tupleBox k ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊, ∑ e ∈ tupleBox k ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊,
          |lamCoeff W F ((N : ℝ) ^ (θ / 2 - δ)) d * lamCoeff W F ((N : ℝ) ^ (θ / 2 - δ)) e| *
            discrepancyTerm W h N m d e ≤ ε * N := by
  obtain ⟨B, hB0, hB⟩ := hF.exists_bound
  have hsupp : ∀ x, F x ≠ 0 → ∑ i, x i < 1 := fun x hx => hF.sum_lt_one hx
  set P := 2 ^ (4 * k + 1) with hP
  set J := 2 * k + P + 3 with hJ
  clear_value J
  obtain ⟨C, hC0, hC⟩ := exists_eventually_sum_primitiveDiscrepancy_le hEH hδ hδθ hθ1 W (h m)
    (A := J + 2 * k + 1) (Nat.le_add_left 1 _)
  set C₁ : ℝ := B ^ 2 * (2 * Real.exp 2) ^ (2 * k) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set e := θ / 2 - δ with he
  have he0 : 0 < e := by rw [he]; linarith
  have he1 : e ≤ 1 := by rw [he]; linarith
  have hlogtop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hWN : ∀ᶠ N : ℕ in atTop, (W : ℝ) * (N : ℝ) ^ (θ - 2 * δ) ≤ N := by
    have h1 : Tendsto (fun x : ℝ => x ^ (2 * δ)) atTop atTop := tendsto_rpow_atTop (by linarith)
    filter_upwards [(h1.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (W : ℝ)),
      eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    calc (W : ℝ) * (N : ℝ) ^ (θ - 2 * δ) ≤ (N : ℝ) ^ (2 * δ) * (N : ℝ) ^ (θ - 2 * δ) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (N : ℝ) ^ θ := by rw [← Real.rpow_add hNpos]; ring_nf
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1' hθ1
      _ = N := Real.rpow_one _
  filter_upwards [hC, hWN, eventually_ge_atTop (max 4 (h m)),
    hlogtop.eventually (eventually_ge_atTop (C₁ * (C + 6 * 2 ^ P) / ε))] with N hN hWN hN4 hLε
  have hN4' : 4 ≤ N := le_trans (le_max_left _ _) hN4
  have hNh : h m ≤ N := le_trans (le_max_right _ _) hN4
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4'
  have hNpos : (0 : ℝ) < N := by linarith
  have hhr : ((h m : ℕ) : ℝ) ≤ N := by exact_mod_cast hNh
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_three
    linarith
  have hL0 : 0 < L := by linarith
  set Rn : ℝ := (N : ℝ) ^ e with hRn
  have hRn1 : 1 < Rn := Real.one_lt_rpow (by linarith) he0
  have hRnN : Rn ≤ N := Real.rpow_le_self_of_one_le (by linarith) he1
  have hRsq : Rn ^ 2 = (N : ℝ) ^ (θ - 2 * δ) := by
    rw [hRn, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1
    rw [he]; push_cast; ring
  have hV : (0 : ℝ) < L ^ J := by positivity
  have hmain := sum_discrepancyTerm_le (W := W) h F hB hsupp hRn1 N m hV
  set S := ∑ n ∈ Finset.Icc 1 ⌊Rn⌋₊, (1 : ℝ) / Nat.totient n with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun t _ => by positivity
  have hS1 : S ≤ 2 * Real.exp 2 * L := by
    have h1 := sum_inv_totient_le ⌊Rn⌋₊
    have h2 : Real.log ⌊Rn⌋₊ ≤ L := by
      have h3 : 1 ≤ ⌊Rn⌋₊ := Nat.le_floor (by exact_mod_cast hRn1.le)
      exact Real.log_le_log (by exact_mod_cast h3)
        (le_trans (Nat.floor_le (by linarith)) hRnN)
    have h4 : Real.exp 2 * (1 + Real.log ⌊Rn⌋₊) ≤ Real.exp 2 * (2 * L) := by
      gcongr; linarith
    linarith
  have hLm : (B * S ^ k) ^ 2 ≤ C₁ * L ^ (2 * k) := by
    calc (B * S ^ k) ^ 2 ≤ (B * (2 * Real.exp 2 * L) ^ k) ^ 2 := by gcongr
      _ = C₁ * L ^ (2 * k) := by rw [hC₁]; ring
  set X := ⌊Rn ^ 2⌋₊ with hX
  have hXle : (X : ℝ) ≤ (N : ℝ) ^ (θ - 2 * δ) := by
    rw [← hRsq]; exact Nat.floor_le (by positivity)
  have hX1 : 1 ≤ X := Nat.le_floor (by
    rw [Nat.cast_one]; exact one_le_pow₀ hRn1.le)
  have hWX : W * X ≤ N := by
    have h1 : ((W * X : ℕ) : ℝ) ≤ N := by
      push_cast
      exact (mul_le_mul_of_nonneg_left hXle (by positivity)).trans hWN
    exact_mod_cast h1
  -- first sum
  have hfirst : ∑ n ∈ Finset.Icc 1 X, (if hq : 0 < W * n then
      PrimeDistribution.primitiveDiscrepancy
        (vonMangoldtIco (N + h m) (N + h m + N)) ⟨W * n, hq⟩ else 0) ≤
      C * N / L ^ (J + 2 * k + 1) := by
    refine le_trans ?_ hN
    set D : ℕ → ℝ := fun q => if hq : 0 < q then PrimeDistribution.primitiveDiscrepancy
      (vonMangoldtIco (N + h m) (N + h m + N)) ⟨q, hq⟩ else 0 with hD
    have hD0 : ∀ q, 0 ≤ D q := fun q => by
      simp only [hD]
      split_ifs
      · exact primitiveDiscrepancy_nonneg _ _
      · exact le_rfl
    change ∑ n ∈ Finset.Icc 1 X, D (W * n) ≤
      ∑ q ∈ Finset.Icc 1 ⌊(W : ℝ) * (N : ℝ) ^ (θ - 2 * δ)⌋₊, D q
    rw [← Finset.sum_image (f := D) (g := fun n => W * n)
      (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hW hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hD0 q
    intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_Icc] at hn ⊢
    refine ⟨Nat.mul_pos hW hn.1, Nat.le_floor ?_⟩
    push_cast
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hXle) (by positivity)
    exact_mod_cast hn.2
  -- second sum
  have hsecond := sum_card_divisors_pow_mul_discrepancy_le hW (N := N) (N' := N + h m)
    (by omega) hWX (4 * k)
  have hlog3 : Real.log (((N + h m : ℕ) : ℝ) + N) ≤ 3 * L := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hL, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith [sq_nonneg ((N : ℝ) - 4)]
  have hlogX : 1 + Real.log X ≤ 2 * L := by
    have h1 : Real.log X ≤ L := by
      refine Real.log_le_log (by exact_mod_cast hX1) (hXle.trans ?_)
      calc (N : ℝ) ^ (θ - 2 * δ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = N := Real.rpow_one _
    linarith
  have hlogX0 : 0 ≤ 1 + Real.log X := by
    have := Real.log_natCast_nonneg X
    linarith
  have hsecond' : ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ (4 * k) *
      (if hq : 0 < W * n then PrimeDistribution.primitiveDiscrepancy
        (vonMangoldtIco (N + h m) (N + h m + N)) ⟨W * n, hq⟩ else 0) ≤
      6 * 2 ^ P * N * L ^ (P + 1) := by
    refine hsecond.trans ?_
    calc 2 * (N : ℝ) * Real.log (((N + h m : ℕ) : ℝ) + N) * (1 + Real.log X) ^ 2 ^ (4 * k + 1)
        ≤ 2 * (N : ℝ) * (3 * L) * (2 * L) ^ P := by gcongr
      _ = 6 * 2 ^ P * N * L ^ (P + 1) := by rw [mul_pow, pow_succ]; ring
  refine hmain.trans ?_
  have hsum : L ^ J * ∑ n ∈ Finset.Icc 1 X, (if hq : 0 < W * n then
        PrimeDistribution.primitiveDiscrepancy
          (vonMangoldtIco (N + h m) (N + h m + N)) ⟨W * n, hq⟩ else 0) +
      1 / L ^ J * ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ (4 * k) *
        (if hq : 0 < W * n then PrimeDistribution.primitiveDiscrepancy
          (vonMangoldtIco (N + h m) (N + h m + N)) ⟨W * n, hq⟩ else 0) ≤
      (C + 6 * 2 ^ P) * N / L ^ (2 * k + 1) := by
    have e1 : L ^ J * (C * N / L ^ (J + 2 * k + 1)) = C * N / L ^ (2 * k + 1) := by
      rw [show J + 2 * k + 1 = J + (2 * k + 1) by ring, pow_add L J, mul_div_assoc',
        mul_div_mul_left _ _ hV.ne']
    have e2 : 1 / L ^ J * (6 * 2 ^ P * N * L ^ (P + 1)) = 6 * 2 ^ P * N / L ^ (2 * k + 2) := by
      rw [hJ, show 2 * k + P + 3 = (P + 1) + (2 * k + 2) by ring, pow_add]
      field_simp
    have e3 : 6 * 2 ^ P * (N : ℝ) / L ^ (2 * k + 2) ≤ 6 * 2 ^ P * N / L ^ (2 * k + 1) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact pow_le_pow_right₀ hL1 (by omega)
    calc _ ≤ L ^ J * (C * N / L ^ (J + 2 * k + 1)) +
          1 / L ^ J * (6 * 2 ^ P * N * L ^ (P + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left hfirst hV.le)
            (mul_le_mul_of_nonneg_left hsecond' (by positivity))
      _ ≤ C * N / L ^ (2 * k + 1) + 6 * 2 ^ P * N / L ^ (2 * k + 1) := by
          rw [e1, e2]; exact add_le_add_right e3 _
      _ = (C + 6 * 2 ^ P) * N / L ^ (2 * k + 1) := by ring
  calc _ ≤ C₁ * L ^ (2 * k) * ((C + 6 * 2 ^ P) * N / L ^ (2 * k + 1)) := by
        refine mul_le_mul hLm hsum ?_ (by positivity)
        refine add_nonneg (mul_nonneg hV.le (Finset.sum_nonneg fun n _ => ?_))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) ?_))
        all_goals
          split_ifs
          · exact primitiveDiscrepancy_nonneg _ _
          · exact le_rfl
    _ = C₁ * (C + 6 * 2 ^ P) / L * N := by rw [pow_succ]; field_simp
    _ ≤ ε * N := by
        refine mul_le_mul_of_nonneg_right ?_ hNpos.le
        rw [div_le_iff₀ hε] at hLε
        rw [div_le_iff₀ hL0]
        linarith

/-- **The logarithm in the expansion is eventually `O(log N)`.** -/
private theorem eventually_log_factor_le (W k : ℕ) (hW : 0 < W) {e : ℝ} (he1 : e ≤ 1) :
    ∀ᶠ N : ℕ in atTop, Real.log (W * ((N : ℝ) ^ e) ^ (2 * k)) ≤
      (1 + Real.log W + 2 * k) * Real.log N := by
  filter_upwards [eventually_ge_atTop 3] with N hN3
  have hN : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    exact Real.exp_one_lt_three.le.trans hN
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  have hlogW : 0 ≤ Real.log W := Real.log_natCast_nonneg W
  rw [Real.log_mul hWpos.ne' (by positivity), Real.log_pow, Real.log_rpow hNpos]
  push_cast
  have h1 : 2 * (k : ℝ) * (e * Real.log N) ≤ 2 * k * Real.log N :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith

/-- **The prime-weighted sum of the sieve weights under Elliott–Halberstam.** Let `W ≥ 1` be coprime
to every `v₀ + hᵢ` and divisible by every prime dividing a difference `hᵢ - hⱼ` (`i ≠ j`), let `F`
be a Lipschitz profile, and assume the Elliott–Halberstam estimate at level `θ ≤ 1`. For `R = N^e`
with `0 < e < θ/2`, every `ε > 0` and all large `N`, the sum `∑_{N ≤ n < 2N} Λ(n + h_m) w_n`, with
`w_n = sieveWeight W v₀ h F R n`, is within `ε N` of `(∑_{N ≤ n < 2N} Λ(n + h_m)) / φ(W)` times
`mainTermTwo W F R m`. -/
theorem eventually_abs_sum_vonMangoldt_mul_sieveWeight_sub_le {k : ℕ} (h : Fin k → ℕ) {W v₀ : ℕ}
    (hW : 0 < W) (hv₀ : ∀ i, Nat.Coprime (v₀ + h i) W)
    (hdiff : ∀ i j, i ≠ j → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h i : ℤ) - h j) → p ∣ W)
    (F : (Fin k → ℝ) → ℝ) (hF : IsLipschitzProfile k F) {θ e : ℝ} (hθ1 : θ ≤ 1)
    (hEH : ElliottHalberstamAt θ) (he0 : 0 < e) (heθ : e < θ / 2) (m : Fin k) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |∑ n ∈ Finset.Ico N (2 * N), (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) *
            sieveWeight W v₀ h F ((N : ℝ) ^ e) n -
          (∑ n ∈ Finset.Ico N (2 * N), (ArithmeticFunction.vonMangoldt (n + h m) : ℝ)) /
            (Nat.totient W : ℝ) * mainTermTwo W F ((N : ℝ) ^ e) m| ≤ ε * N := by
  obtain ⟨δ, hδ, hδθ, rfl⟩ : ∃ δ, 0 < δ ∧ δ < θ / 2 ∧ θ / 2 - δ = e :=
    ⟨θ / 2 - e, by linarith, by linarith, by ring⟩
  obtain ⟨B, -, hB⟩ := hF.exists_bound
  have hlogW : 0 ≤ Real.log W := Real.log_natCast_nonneg W
  set K : ℝ := 1 + Real.log W + 2 * k with hK
  have hK0 : 0 < K := by positivity
  filter_upwards [eventually_sum_discrepancyTerm_le h hW F hF hθ1 hEH hδ hδθ m (half_pos hε),
    eventually_sum_abs_lamCoeff_sq_mul_log_pow_le W F hB (fun x hx => hF.sum_lt_one hx) he0
      (by linarith) 1 (show 0 < ε / 2 / K by positivity),
    eventually_log_factor_le W k hW (e := θ / 2 - δ) (by linarith), eventually_ge_atTop 1]
    with N h1 h2 h3 hN
  have hR : (1 : ℝ) ≤ (N : ℝ) ^ (θ / 2 - δ) :=
    Real.one_le_rpow (by exact_mod_cast hN) he0.le
  refine (abs_sum_vonMangoldt_mul_sieveWeight_sub_le h hW hv₀ hdiff F hR m hN).trans ?_
  set L := ∑ d ∈ tupleBox k ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊,
    |lamCoeff W F ((N : ℝ) ^ (θ / 2 - δ)) d| with hL
  rw [pow_one] at h2
  calc _ ≤ L ^ 2 * (K * Real.log N) + ε / 2 * N :=
        add_le_add (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) h1
    _ = K * (L ^ 2 * Real.log N) + ε / 2 * N := by ring
    _ ≤ K * (ε / 2 / K * N) + ε / 2 * N := by gcongr
    _ = ε * N := by field_simp; ring

end MathlibExt.NumberTheory.MaynardSieve

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Cofactors and level sets of the totient ratio
-/

@[expose] public section

open Filter Finset Real Asymptotics

namespace MathlibExt.NumberTheory.TotientChains

/-- The largest prime factor of `n` (`0` for `n ≤ 1`). -/
def largestPrimeFactor (n : ℕ) : ℕ := n.primeFactors.sup id

/-- The largest prime factor of a natural number at least two is a prime factor. -/
theorem largestPrimeFactor_mem {n : ℕ} (hn : 2 ≤ n) : largestPrimeFactor n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [largestPrimeFactor, he]
  exact hi

/-- For `n ≥ 2`, the cofactor times the largest prime factor is `n`. -/
theorem div_largestPrimeFactor_mul {n : ℕ} (hn : 2 ≤ n) :
    n / largestPrimeFactor n * largestPrimeFactor n = n :=
  Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (largestPrimeFactor_mem hn))

/-- If the cofactor `m = n / P⁺(n)` is smaller than `p = P⁺(n)`, then `φ(n) = φ(m) (p - 1)`. -/
theorem totient_eq_of_div_largestPrimeFactor_lt {n : ℕ} (hn : 2 ≤ n)
    (h : n / largestPrimeFactor n < largestPrimeFactor n) :
    n.totient = (n / largestPrimeFactor n).totient * (largestPrimeFactor n - 1) := by
  have hp : (largestPrimeFactor n).Prime :=
    Nat.prime_of_mem_primeFactors (largestPrimeFactor_mem hn)
  have hnm := div_largestPrimeFactor_mul hn
  have hm0 : 0 < n / largestPrimeFactor n := by
    rcases Nat.eq_zero_or_pos (n / largestPrimeFactor n) with h0 | h0
    · rw [h0, zero_mul] at hnm; omega
    · exact h0
  have hcop : Nat.Coprime (n / largestPrimeFactor n) (largestPrimeFactor n) := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    exact absurd (Nat.le_of_dvd hm0 hdvd) (not_le.mpr h)
  conv_lhs => rw [← hnm]
  rw [Nat.totient_mul hcop, Nat.totient_prime hp]

/-- Distinct values of `φ(m) / m` for `1 ≤ m ≤ M` differ by a factor at least `1 + 1 / M²`. -/
private theorem totient_div_gap {M m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (hmM : m ≤ M) (hm'M : m' ≤ M)
    (h : (m.totient : ℝ) / m < (m'.totient : ℝ) / m') :
    (1 + 1 / (M : ℝ) ^ 2) * ((m.totient : ℝ) / m) ≤ (m'.totient : ℝ) / m' := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hm'r : (0 : ℝ) < m' := by exact_mod_cast hm'
  have hMr : (0 : ℝ) < M := by exact_mod_cast (hm.trans hmM)
  have hint : (m.totient : ℝ) * m' < m'.totient * m := by
    rw [div_lt_div_iff₀ hmr hm'r] at h; linarith
  have hnat : m.totient * m' < m'.totient * m := by exact_mod_cast hint
  have h1 : (m.totient : ℝ) * m' + 1 ≤ m'.totient * m := by
    exact_mod_cast (show m.totient * m' + 1 ≤ m'.totient * m by omega)
  have ht1 : (m.totient : ℝ) / m ≤ 1 :=
    (div_le_one hmr).mpr (by exact_mod_cast Nat.totient_le m)
  have ht0 : 0 ≤ (m.totient : ℝ) / m := by positivity
  have hdiff : 1 / ((m : ℝ) * m') ≤ (m'.totient : ℝ) / m' - (m.totient : ℝ) / m := by
    have e : (m'.totient : ℝ) / m' - (m.totient : ℝ) / m =
        ((m'.totient : ℝ) * m - m.totient * m') / (m * m') := by
      field_simp
    have hX : (1 : ℝ) ≤ (m'.totient : ℝ) * m - m.totient * m' := by linarith
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right hX (by positivity)
  have hMM : 1 / (M : ℝ) ^ 2 ≤ 1 / ((m : ℝ) * m') := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have : (m' : ℝ) ≤ M := by exact_mod_cast hm'M
    nlinarith
  nlinarith

/-- For small `η` and large `u`, along a set on which `φ` is strictly increasing inside
`(u, u + ⌈η u⌉]`, elements with cofactor `n / P⁺(n) ≤ M` have non-decreasing `φ(m) / m`,
`m` the cofactor. -/
theorem totient_div_le_of_totient_lt (M : ℕ) (hM : 1 ≤ M) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u →
      ∀ n n' : ℕ, n ∈ Finset.Ioc u (u + ⌈η * u⌉₊) → n' ∈ Finset.Ioc u (u + ⌈η * u⌉₊) →
        n / largestPrimeFactor n ≤ M → n' / largestPrimeFactor n' ≤ M →
        n.totient < n'.totient →
        ((n / largestPrimeFactor n).totient : ℝ) / (n / largestPrimeFactor n : ℕ) ≤
          ((n' / largestPrimeFactor n').totient : ℝ) / (n' / largestPrimeFactor n' : ℕ) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨1 / (2 * (M : ℝ) ^ 2), by positivity, fun η hη hη₀ => ⟨8 * M ^ 3 + 8, ?_⟩⟩
  intro u hu n n' hn hn' hm hm' hφ
  simp only [Finset.mem_Ioc] at hn hn'
  have hMM : M * M < u + 1 := by nlinarith
  -- structure of an element with a small cofactor
  have key : ∀ k : ℕ, u < k → k / largestPrimeFactor k ≤ M →
      1 ≤ k / largestPrimeFactor k ∧ k / largestPrimeFactor k < largestPrimeFactor k ∧
      k / largestPrimeFactor k * largestPrimeFactor k = k ∧
      k.totient = (k / largestPrimeFactor k).totient * (largestPrimeFactor k - 1) := by
    intro k hk hkM
    have hk2 : 2 ≤ k := by nlinarith
    have hmul := div_largestPrimeFactor_mul hk2
    have hpos : 1 ≤ k / largestPrimeFactor k := by
      rcases Nat.eq_zero_or_pos (k / largestPrimeFactor k) with h0 | h0
      · rw [h0, zero_mul] at hmul; omega
      · exact h0
    have hlt : k / largestPrimeFactor k < largestPrimeFactor k := by
      by_contra hc
      have hc' : largestPrimeFactor k ≤ M := (not_lt.mp hc).trans hkM
      have : k ≤ M * M := by
        calc k = k / largestPrimeFactor k * largestPrimeFactor k := hmul.symm
          _ ≤ M * M := Nat.mul_le_mul hkM hc'
      omega
    exact ⟨hpos, hlt, hmul, totient_eq_of_div_largestPrimeFactor_lt hk2 hlt⟩
  obtain ⟨hm1, hmp, hmul, hφn⟩ := key n hn.1 hm
  obtain ⟨hm1', hmp', hmul', hφn'⟩ := key n' hn'.1 hm'
  set m := n / largestPrimeFactor n
  set p := largestPrimeFactor n
  set m' := n' / largestPrimeFactor n'
  set p' := largestPrimeFactor n'
  by_contra hcon
  have hlt := not_le.mp hcon
  have hgap := totient_div_gap hm1' hm1 hm' hm hlt
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm'r : (0 : ℝ) < m' := by exact_mod_cast hm1'
  have ht' : 0 < (m'.totient : ℝ) / m' := by
    have : 0 < m'.totient := Nat.totient_pos.mpr (by omega)
    positivity
  have hp1 : 1 ≤ p := by omega
  have hp1' : 1 ≤ p' := by omega
  -- real forms of φ(n) and φ(n')
  have hφr : (n.totient : ℝ) = (m.totient : ℝ) / m * ((n : ℝ) - m) := by
    rw [hφn, ← hmul]; push_cast [Nat.cast_sub hp1]; field_simp
  have hφr' : (n'.totient : ℝ) ≤ (m'.totient : ℝ) / m' * n' := by
    rw [hφn', ← hmul']; push_cast [Nat.cast_sub hp1']; field_simp
    nlinarith [Nat.zero_le m'.totient]
  have hφlt : (n.totient : ℝ) < n'.totient := by exact_mod_cast hφ
  have hnm : (u : ℝ) + 1 - M ≤ (n : ℝ) - m := by
    have : (u : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
    have : (m : ℝ) ≤ M := by exact_mod_cast hm
    linarith
  have hn'u : (n' : ℝ) ≤ u + η * u + 1 := by
    have h1 : (n' : ℝ) ≤ u + ⌈η * u⌉₊ := by exact_mod_cast hn'.2
    have h2 : (⌈η * u⌉₊ : ℝ) < η * u + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hur : (8 : ℝ) * M ^ 3 + 8 ≤ u := by exact_mod_cast hu
  -- (1 + 1/M²) (n - m) < n'
  have hmain : (1 + 1 / (M : ℝ) ^ 2) * ((n : ℝ) - m) < n' := by
    have hnmpos : 0 ≤ (n : ℝ) - m := by nlinarith
    have : (1 + 1 / (M : ℝ) ^ 2) * ((m'.totient : ℝ) / m') * ((n : ℝ) - m) <
        (m'.totient : ℝ) / m' * n' := by
      calc (1 + 1 / (M : ℝ) ^ 2) * ((m'.totient : ℝ) / m') * ((n : ℝ) - m)
          ≤ (m.totient : ℝ) / m * ((n : ℝ) - m) := mul_le_mul_of_nonneg_right hgap hnmpos
        _ = n.totient := hφr.symm
        _ < n'.totient := hφlt
        _ ≤ (m'.totient : ℝ) / m' * n' := hφr'
    nlinarith
  have hg : 1 / (M : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hηg : η ≤ 1 / (2 * (M : ℝ) ^ 2) := hη₀
  have e : 1 / (2 * (M : ℝ) ^ 2) = (1 / (M : ℝ) ^ 2) / 2 := by ring
  rw [e] at hηg
  have hgpos : 0 < 1 / (M : ℝ) ^ 2 := by positivity
  have hMu : (M : ℝ) ^ 2 * (1 / (M : ℝ) ^ 2) = 1 := by field_simp
  nlinarith

private theorem inv_prod_le_one {S : Finset ℕ} (hSprime : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, ((p : ℝ) - 1)⁻¹ ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro p hp
    have : (1 : ℝ) < p := by exact_mod_cast (hSprime p hp).one_lt
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hSprime p hp).two_le
    exact inv_le_one_of_one_le₀ (by linarith)

private theorem sum_inv_le_prod {S F : Finset ℕ} (hSprime : ∀ p ∈ S, p.Prime)
    (hmF : ∀ m ∈ F, 1 ≤ m ∧ m.primeFactors = S) :
    ∑ m ∈ F, (1 : ℝ) / m ≤ ∏ p ∈ S, ((p : ℝ) - 1)⁻¹ := by
  classical
  set R := ∏ p ∈ S, p with hR
  have hRpos : 0 < R := Finset.prod_pos fun p hp => (hSprime p hp).pos
  have hRr : (0 : ℝ) < R := by exact_mod_cast hRpos
  have hdvd : ∀ m ∈ F, R ∣ m := fun m hm => by
    rw [hR, ← (hmF m hm).2]; exact Nat.prod_primeFactors_dvd m
  have hfac : ∀ m ∈ F, m / R ∈ Nat.factoredNumbers S := by
    intro m hm
    have hmS : m ∈ Nat.factoredNumbers S := by
      rw [Nat.mem_factoredNumbers']
      intro p hp hpm
      rw [← (hmF m hm).2]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpm, by have := (hmF m hm).1; omega⟩
    exact Nat.mem_factoredNumbers_of_dvd hmS (Nat.div_dvd_of_dvd (hdvd m hm))
  have hinj : Set.InjOn (fun m => m / R) (F : Set ℕ) := by
    intro a ha b hb hab
    simp only at hab
    rw [← Nat.div_mul_cancel (hdvd a ha), ← Nat.div_mul_cancel (hdvd b hb), hab]
  set f : ℕ →* ℝ := invMonoidHom.comp (Nat.castRingHom ℝ : ℕ →* ℝ) with hfdef
  have hf : ∀ k : ℕ, f k = (k : ℝ)⁻¹ := fun k => rfl
  have hprime : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    rw [hf, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  obtain ⟨-, hsum⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hprime S
  set T := (F.image (fun m => m / R)).subtype (· ∈ Nat.factoredNumbers S)
  have hT : ∑ k ∈ T, f k = ∑ k ∈ F.image (fun m => m / R), f k :=
    Finset.sum_subtype_of_mem (fun k => f k) (fun k hk => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk; exact hfac m hm)
  have hle : ∑ k ∈ T, f k ≤ ∏ p ∈ S with p.Prime, (1 - f p)⁻¹ :=
    sum_le_hasSum T (fun k _ => by rw [hf]; positivity) hsum
  have hsumF : ∑ m ∈ F, (1 : ℝ) / m = (1 / (R : ℝ)) * ∑ k ∈ F.image (fun m => m / R), f k := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hf]
    have hmR : ((m / R : ℕ) : ℝ) * R = m := by exact_mod_cast Nat.div_mul_cancel (hdvd m hm)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (hmF m hm).1
    rw [← hmR]
    field_simp
  have hprod : (1 / (R : ℝ)) * ∏ p ∈ S with p.Prime, (1 - f p)⁻¹ =
      ∏ p ∈ S, ((p : ℝ) - 1)⁻¹ := by
    rw [Finset.filter_true_of_mem hSprime, hR, Nat.cast_prod, one_div,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [hf]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hSprime p hp).one_lt
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  calc ∑ m ∈ F, (1 : ℝ) / m = (1 / (R : ℝ)) * ∑ k ∈ F.image (fun m => m / R), f k := hsumF
    _ = (1 / (R : ℝ)) * ∑ k ∈ T, f k := by rw [hT]
    _ ≤ (1 / (R : ℝ)) * ∏ p ∈ S with p.Prime, (1 - f p)⁻¹ :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ∏ p ∈ S, ((p : ℝ) - 1)⁻¹ := hprod

/-- For a finite set `S`, the sum of `1 / m` over `1 ≤ m ≤ M` whose set of prime factors is `S`
is at most `1`. -/
private theorem sum_inv_le_one_of_primeFactors_eq (S : Finset ℕ) (M : ℕ) :
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.primeFactors = S), (1 : ℝ) / m ≤ 1 := by
  classical
  set F := (Finset.Icc 1 M).filter (fun m => m.primeFactors = S) with hFdef
  rcases F.eq_empty_or_nonempty with hF | ⟨m₀, hm₀⟩
  · rw [hF, Finset.sum_empty]; norm_num
  have hm₀S : m₀.primeFactors = S := (Finset.mem_filter.mp hm₀).2
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => by
    rw [← hm₀S] at hp; exact Nat.prime_of_mem_primeFactors hp
  apply le_trans _ (inv_prod_le_one hSprime)
  exact sum_inv_le_prod hSprime fun m hm =>
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, (Finset.mem_filter.mp hm).2⟩

/-- Uniformly over all common prime supports, the sum of the reciprocal cofactors above
`M` tends to zero. -/
theorem small_sum_inv (δ : ℝ) (hδ : 0 < δ) : ∃ M : ℕ, ∀ F : Finset ℕ,
    (∀ m ∈ F, M < m) → (∀ m ∈ F, ∀ k ∈ F, m.primeFactors = k.primeFactors) →
    ∑ m ∈ F, (1 : ℝ) / m ≤ δ := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ + 1)
  let P := Finset.range K
  let f : ℕ →* ℝ := invMonoidHom.comp (Nat.castRingHom ℝ : ℕ →* ℝ)
  have hf : ∀ k : ℕ, f k = (k : ℝ)⁻¹ := fun _ => rfl
  have hprime : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    rw [hf, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  obtain ⟨-, hsum⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hprime P
  obtain ⟨E,hE⟩ := summable_iff_vanishing.mp hsum.summable (Set.Iio δ) (gt_mem_nhds hδ)
  refine ⟨E.sup Subtype.val, fun F hF hsame => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨m,hm⟩
  · simpa using hδ.le
  by_cases hsub : m.primeFactors ⊆ P
  · have hmem : ∀ k ∈ F, k ∈ Nat.factoredNumbers P := by
      intro k hk
      rw [Nat.mem_factoredNumbers']
      intro p hp hpk
      apply hsub
      rw [hsame m hm k hk]
      exact Nat.mem_primeFactors.mpr ⟨hp,hpk,by have := hF k hk; omega⟩
    let T := F.subtype (· ∈ Nat.factoredNumbers P)
    have hd : Disjoint T E := by
      rw [disjoint_left]
      intro k hk he
      have h1 := hF k.val (Finset.mem_subtype.mp hk)
      exact h1.not_ge (Finset.le_sup (f := Subtype.val) he)
    have hl : ∑ k ∈ T, f k < δ := hE T hd
    have ht : ∑ k ∈ T, f k = ∑ k ∈ F, f k := Finset.sum_subtype_of_mem (fun k => f k) hmem
    rw [ht] at hl
    simpa only [one_div, hf] using hl.le
  obtain ⟨p,hp,hKp⟩ := Finset.not_subset.mp hsub
  have hpK : (K : ℝ) ≤ p := by exact_mod_cast not_lt.mp (mt mem_range.mpr hKp)
  have hp1 : (1 : ℝ) < p := by linarith [one_div_pos.mpr hδ]
  have hg : ((p : ℝ) - 1)⁻¹ ≤ δ := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    have hle : 1 / δ ≤ (p : ℝ) - 1 := by linarith
    linarith [(div_le_iff₀ hδ).mp hle]
  have hsp : ∀ q ∈ m.primeFactors, q.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  refine (sum_inv_le_prod hsp (F := F) fun k hk =>
    ⟨by have := hF k hk; omega, hsame k hk m hm⟩).trans ?_
  rw [← Finset.mul_prod_erase _ _ hp]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (by linarith))
    (inv_prod_le_one fun q h => hsp q (mem_of_mem_erase h))).trans hg

private theorem prod_sub_one_mul_ne {S S' : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS' : ∀ p ∈ S', p.Prime) {P : ℕ} (hPS : P ∈ S) (hPS' : P ∉ S')
    (hmax : ∀ q, P < q → (q ∈ S ↔ q ∈ S')) :
    (∏ p ∈ S, (p - 1)) * ∏ p ∈ S', p ≠ (∏ p ∈ S', (p - 1)) * ∏ p ∈ S, p := by
  classical
  have hP : P.Prime := hS P hPS
  have hne1 : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → ∀ p ∈ T, p - 1 ≠ 0 := fun T hT p hp => by
    have := (hT p hp).two_le; omega
  have hne2 : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → ∀ p ∈ T, p ≠ 0 := fun T hT p hp =>
    (hT p hp).ne_zero
  have hval : ∀ T U : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ U, p.Prime) →
      ((∏ p ∈ T, (p - 1)) * ∏ p ∈ U, p).factorization P =
        (∑ p ∈ T, (p - 1).factorization P) + ∑ p ∈ U, p.factorization P := by
    intro T U hT hU
    rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr (hne1 T hT))
      (Finset.prod_ne_zero_iff.mpr (hne2 U hU)), Finsupp.add_apply,
      Nat.factorization_prod_apply (hne1 T hT), Nat.factorization_prod_apply (hne2 U hU)]
  have hprime_val : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) →
      ∑ p ∈ U, p.factorization P = if P ∈ U then 1 else 0 := by
    intro U hU
    by_cases hPU : P ∈ U
    · rw [ite_eq_left hPU, Finset.sum_eq_single P (fun q hq hqP => by
        rw [(hU q hq).factorization, Finsupp.single_apply, ite_eq_right hqP])
          (fun h => absurd hPU h)]
      exact hP.factorization_self
    · rw [ite_eq_right hPU]
      apply Finset.sum_eq_zero
      intro q hq
      have hqP : q ≠ P := fun h => hPU (h ▸ hq)
      rw [(hU q hq).factorization, Finsupp.single_apply, ite_eq_right hqP]
  have hsub_val : ∀ U : Finset ℕ,
      ∑ p ∈ U, (p - 1).factorization P = ∑ p ∈ U with P < p, (p - 1).factorization P := by
    intro U
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rfl
    · rcases Nat.eq_zero_or_pos (q - 1) with h0 | h0
      · rw [h0, Nat.factorization_zero, Finsupp.zero_apply]
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        have := Nat.le_of_dvd h0 hdvd
        omega
  have hfilt : (S.filter (fun p => P < p)) = (S'.filter (fun p => P < p)) := by
    ext q; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq, hlt⟩; exact ⟨(hmax q hlt).mp hq, hlt⟩
    · rintro ⟨hq, hlt⟩; exact ⟨(hmax q hlt).mpr hq, hlt⟩
  intro heq
  have h1 := congrArg (fun n => n.factorization P) heq
  rw [hval S S' hS hS', hval S' S hS' hS, hprime_val S' hS', hprime_val S hS, ite_eq_right hPS',
    ite_eq_left hPS, hsub_val S, hsub_val S', hfilt] at h1
  omega

/-- `φ(m) / m` determines the set of prime factors of `m`. -/
theorem primeFactors_eq_of_totient_div_eq {m m' : ℕ} (hm : m ≠ 0) (hm' : m' ≠ 0)
    (h : (m.totient : ℝ) / m = (m'.totient : ℝ) / m') : m.primeFactors = m'.primeFactors := by
  classical
  have hS : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hS' : ∀ p ∈ m'.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have h' : m.totient * m' = m'.totient * m := by
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hm'r : (m' : ℝ) ≠ 0 := by exact_mod_cast hm'
    rw [div_eq_div_iff hmr hm'r] at h
    exact_mod_cast h
  have e1 := Nat.totient_mul_prod_primeFactors m
  have e2 := Nat.totient_mul_prod_primeFactors m'
  have key : (∏ p ∈ m.primeFactors, (p - 1)) * ∏ p ∈ m'.primeFactors, p =
      (∏ p ∈ m'.primeFactors, (p - 1)) * ∏ p ∈ m.primeFactors, p := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (Nat.mul_ne_zero hm hm'))
    calc m * m' * ((∏ p ∈ m.primeFactors, (p - 1)) * ∏ p ∈ m'.primeFactors, p)
        = (m * ∏ p ∈ m.primeFactors, (p - 1)) * (m' * ∏ p ∈ m'.primeFactors, p) := by ring
      _ = (m.totient * ∏ p ∈ m.primeFactors, p) * (m' * ∏ p ∈ m'.primeFactors, p) := by
          rw [e1]
      _ = (m.totient * m') * ((∏ p ∈ m.primeFactors, p) * ∏ p ∈ m'.primeFactors, p) := by ring
      _ = (m'.totient * m) * ((∏ p ∈ m.primeFactors, p) * ∏ p ∈ m'.primeFactors, p) := by
          rw [h']
      _ = (m'.totient * ∏ p ∈ m'.primeFactors, p) * (m * ∏ p ∈ m.primeFactors, p) := by ring
      _ = (m' * ∏ p ∈ m'.primeFactors, (p - 1)) * (m * ∏ p ∈ m.primeFactors, p) := by
          rw [e2]
      _ = m * m' * ((∏ p ∈ m'.primeFactors, (p - 1)) * ∏ p ∈ m.primeFactors, p) := by ring
  by_contra hne
  have hD : (symmDiff m.primeFactors m'.primeFactors).Nonempty := Finset.symmDiff_nonempty.mpr hne
  set P := (symmDiff m.primeFactors m'.primeFactors).max' hD with hPdef
  have hPmem : P ∈ symmDiff m.primeFactors m'.primeFactors := Finset.max'_mem _ hD
  have hmax : ∀ q, P < q → (q ∈ m.primeFactors ↔ q ∈ m'.primeFactors) := by
    intro q hq
    by_contra hiff
    have hqD : q ∈ symmDiff m.primeFactors m'.primeFactors := by
      rw [Finset.mem_symmDiff]; tauto
    have := Finset.le_max' _ q hqD
    omega
  rcases Finset.mem_symmDiff.mp hPmem with ⟨hPS, hPS'⟩ | ⟨hPS', hPS⟩
  · exact prod_sub_one_mul_ne hS hS' hPS hPS' hmax key
  · exact prod_sub_one_mul_ne hS' hS hPS' hPS (fun q hq => (hmax q hq).symm) key.symm

/-- For any `c`, the sum of `1 / m` over `1 ≤ m ≤ M` with `φ(m) / m = c` is at most `1`. -/
theorem sum_inv_le_one_of_totient_div_eq (M : ℕ) (c : ℝ) :
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ => (m.totient : ℝ) / m = c), (1 : ℝ) / m ≤ 1 := by
  classical
  rcases ((Finset.Icc 1 M).filter (fun m : ℕ => (m.totient : ℝ) / m = c)).eq_empty_or_nonempty with
    h | ⟨m₀, hm₀⟩
  · rw [h, Finset.sum_empty]; norm_num
  have hm₀' := Finset.mem_filter.mp hm₀
  have hsub : (Finset.Icc 1 M).filter (fun m : ℕ => (m.totient : ℝ) / m = c) ⊆
      (Finset.Icc 1 M).filter (fun m : ℕ => m.primeFactors = m₀.primeFactors) := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hm'.1, ?_⟩
    have h1 : 1 ≤ m := (Finset.mem_Icc.mp hm'.1).1
    have h2 : 1 ≤ m₀ := (Finset.mem_Icc.mp hm₀'.1).1
    exact primeFactors_eq_of_totient_div_eq (by omega) (by omega) (hm'.2.trans hm₀'.2.symm)
  calc _ ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ => m.primeFactors = m₀.primeFactors),
        (1 : ℝ) / m := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 := sum_inv_le_one_of_primeFactors_eq _ M

end MathlibExt.NumberTheory.TotientChains

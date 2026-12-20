/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith

/-!
# Units modulo `L` whose square is not `1`

The number of residues `j < L` coprime to `L` with `j ^ 2 ≢ 1 [MOD L]` is `φ L` minus the number
of square roots of `1` modulo `L`, which is counted prime power by prime power with the
Chinese remainder theorem.
-/

public section

namespace MetaMathlibExt

private def sqRoots (n : ℕ) : Finset ℕ := (Finset.range n).filter fun j => j ^ 2 ≡ 1 [MOD n]

private def expo (n : ℕ) : ℕ := (n.primeFactors.filter Odd).card + min 2 (n.factorization 2 - 1)

private lemma card_sqRoots_eq (n : ℕ) (hn : 0 < n) :
    (sqRoots n).card = Nat.card {x : ZMod n // x ^ 2 = 1} := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun j _ => (j : ZMod n)) ?_ ?_ ?_
  · intro j hj
    simp only [sqRoots, Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 hj.2
  · intro a ha b hb h
    simp only [sqRoots, Finset.mem_filter, Finset.mem_range] at ha hb
    have := (ZMod.natCast_eq_natCast_iff _ _ _).1 h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [sqRoots, Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hx

private lemma card_sqRoots_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    (sqRoots (a * b)).card = (sqRoots a).card * (sqRoots b).card := by
  rw [card_sqRoots_eq _ (Nat.mul_pos ha hb), card_sqRoots_eq _ ha, card_sqRoots_eq _ hb,
    ← Nat.card_prod]
  refine Nat.card_congr ?_
  refine Equiv.trans
    ((ZMod.chineseRemainder h).toEquiv.subtypeEquiv
      (q := fun y : ZMod a × ZMod b => y.1 ^ 2 = 1 ∧ y.2 ^ 2 = 1) ?_)
    (Equiv.subtypeProdEquivProd (p := fun x : ZMod a => x ^ 2 = 1)
      (q := fun x : ZMod b => x ^ 2 = 1))
  intro x
  have : x ^ 2 = 1 ↔ (ZMod.chineseRemainder h x) ^ 2 = 1 := by
    rw [← map_pow, ← map_one (ZMod.chineseRemainder h)]
    exact (ZMod.chineseRemainder h).injective.eq_iff.symm
  rw [this, Prod.ext_iff]
  simp

private lemma eq_of_dvd_sub_one {N j : ℕ} (hN : 2 ≤ N) (hj : j < N) (h : (N : ℤ) ∣ (j : ℤ) - 1) :
    j = 1 := by
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
  omega

private lemma eq_of_dvd_add_one {N j : ℕ} (hj : j < N) (h : (N : ℤ) ∣ (j : ℤ) + 1) :
    j + 1 = N := by
  have h' : (N : ℤ) ∣ (j : ℤ) + 1 - N := dvd_sub h dvd_rfl
  have := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; constructor <;> omega)
  omega

private lemma dvd_cases_odd (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x : ℤ)
    (h : (p : ℤ) ^ k ∣ x ^ 2 - 1) : (p : ℤ) ^ k ∣ x - 1 ∨ (p : ℤ) ^ k ∣ x + 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
  rw [hfac] at h
  have hno : (p : ℤ) ∣ x - 1 → (p : ℤ) ∣ x + 1 → False := by
    intro h1 h2
    have h3 : (p : ℤ) ∣ (x + 1) - (x - 1) := dvd_sub h2 h1
    have h4 : (p : ℤ) ∣ ((2 : ℕ) : ℤ) := by simpa using (by ring_nf at h3 ⊢; exact h3 : _)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (Int.natCast_dvd_natCast.1 h4))
  by_cases h1 : (p : ℤ) ∣ x - 1
  · exact Or.inl (hpZ.pow_dvd_of_dvd_mul_right k (fun h2 => hno h1 h2) h)
  · exact Or.inr (hpZ.pow_dvd_of_dvd_mul_left k h1 h)

private lemma card_sqRoots_odd_pow (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    (sqRoots (p ^ k)).card = 2 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hN : 3 ≤ p ^ k := hp3.trans (Nat.le_self_pow hk.ne' p)
  have hNZ : (((p ^ k : ℕ)) : ℤ) = (p : ℤ) ^ k := by push_cast; rfl
  generalize p ^ k = N at hN hNZ ⊢
  have hset : sqRoots N = {1, N - 1} := by
    ext j
    simp only [sqRoots, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hmod⟩
      have h : (p : ℤ) ^ k ∣ (j : ℤ) ^ 2 - 1 := by
        have := Nat.modEq_iff_dvd.1 hmod.symm
        push_cast at this
        rwa [hNZ] at this
      rcases dvd_cases_odd p k hp hp2 _ h with h1 | h1
      · rw [← hNZ] at h1
        exact Or.inl (eq_of_dvd_sub_one (by omega) hj h1)
      · rw [← hNZ] at h1
        have := eq_of_dvd_add_one hj h1
        omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, Nat.ModEq.refl _⟩
      · refine ⟨by omega, ?_⟩
        rw [Nat.modEq_iff_dvd]
        have hc : (((N - 1 : ℕ)) : ℤ) = (N : ℤ) - 1 := by omega
        push_cast [hc]
        exact ⟨2 - (N : ℤ), by ring⟩
  rw [hset, Finset.card_pair (by omega)]

private lemma dvd_cases_two_pow (m : ℕ) (x : ℤ) (h : (2 : ℤ) ^ (m + 3) ∣ x ^ 2 - 1) :
    (2 : ℤ) ^ (m + 2) ∣ x - 1 ∨ (2 : ℤ) ^ (m + 2) ∣ x + 1 := by
  obtain ⟨y, rfl | rfl⟩ := Int.even_or_odd' x
  · exfalso
    have h2 : (2 : ℤ) ∣ (2 * y) ^ 2 - 1 := dvd_trans (dvd_pow_self 2 (by omega)) h
    have h3 : (2 * y) ^ 2 - 1 = 2 * (2 * y ^ 2) - 1 := by ring
    rw [h3] at h2
    omega
  · have h3 : (2 * y + 1) ^ 2 - 1 = 4 * (y * (y + 1)) := by ring
    have h4 : (2 : ℤ) ^ (m + 3) = 4 * 2 ^ (m + 1) := by ring
    rw [h3, h4, mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)] at h
    have h5 : (2 : ℤ) ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    obtain ⟨z, hz | hz⟩ := Int.even_or_odd' y
    · have := Int.prime_two.pow_dvd_of_dvd_mul_right (m + 1) (by omega) h
      left
      rw [h5, show 2 * y + 1 - 1 = 2 * y by ring]
      exact mul_dvd_mul_left 2 this
    · have := Int.prime_two.pow_dvd_of_dvd_mul_left (m + 1) (by omega) h
      right
      rw [h5, show 2 * y + 1 + 1 = 2 * (y + 1) by ring]
      exact mul_dvd_mul_left 2 this

private lemma card_sqRoots_two_pow_add_three (m : ℕ) : (sqRoots (2 ^ (m + 3))).card = 4 := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ (m + 1) := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := hK ▸ Nat.le_self_pow (by omega) 2
  have hN : 2 ^ (m + 3) = 4 * K := by rw [hK]; ring
  have hH : (2 : ℤ) ^ (m + 2) = 2 * K := by rw [hK]; push_cast; ring
  have hset : sqRoots (4 * K) = {1, 2 * K - 1, 2 * K + 1, 4 * K - 1} := by
    ext j
    simp only [sqRoots, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hmod⟩
      have h : (2 : ℤ) ^ (m + 3) ∣ (j : ℤ) ^ 2 - 1 := by
        have := Nat.modEq_iff_dvd.1 hmod.symm
        push_cast at this
        have h4 : (2 : ℤ) ^ (m + 3) = 4 * K := by
          have := congrArg (fun n : ℕ => (n : ℤ)) hN
          simpa using this
        rw [h4]
        exact this
      rcases dvd_cases_two_pow m _ h with h1 | h1
      · rw [hH] at h1
        obtain ⟨c, hc⟩ := h1
        have hc0 : 0 ≤ c := by nlinarith
        have hc1 : c ≤ 1 := by nlinarith
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl <;> omega
      · rw [hH] at h1
        obtain ⟨c, hc⟩ := h1
        have hc0 : 1 ≤ c := by nlinarith
        have hc1 : c ≤ 2 := by nlinarith
        have : c = 1 ∨ c = 2 := by omega
        rcases this with rfl | rfl <;> omega
    · intro h
      have hj : j < 4 * K := by omega
      refine ⟨hj, ?_⟩
      rw [Nat.modEq_iff_dvd]
      rcases h with rfl | rfl | rfl | rfl
      · simp
      · have hc : (((2 * K - 1 : ℕ)) : ℤ) = 2 * (K : ℤ) - 1 := by omega
        push_cast [hc]
        exact ⟨-(K - 1), by ring⟩
      · push_cast
        exact ⟨-(K + 1), by ring⟩
      · have hc : (((4 * K - 1 : ℕ)) : ℤ) = 4 * (K : ℤ) - 1 := by omega
        push_cast [hc]
        exact ⟨-(4 * K - 2), by ring⟩
  rw [hN, hset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  all_goals simp
  all_goals omega

private lemma expo_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    expo (a * b) = expo a + expo b := by
  unfold expo
  rw [h.primeFactors_mul, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h.disjoint_primeFactors),
    Nat.factorization_mul ha hb, Finsupp.add_apply]
  have : a.factorization 2 = 0 ∨ b.factorization 2 = 0 := by
    by_cases h2 : 2 ∣ a
    · right
      exact Nat.factorization_eq_zero_of_not_dvd
        fun h3 => Nat.not_coprime_of_dvd_of_dvd one_lt_two h2 h3 h
    · left
      exact Nat.factorization_eq_zero_of_not_dvd h2
  omega

private lemma expo_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    expo (p ^ k) = if p = 2 then min 2 (k - 1) else 1 := by
  unfold expo
  rw [Nat.primeFactors_prime_pow hk.ne' hp, Nat.factorization_pow, Finsupp.smul_apply]
  by_cases h2 : p = 2
  · subst h2
    simp [Nat.Prime.factorization_self Nat.prime_two]
  · have hodd : Odd p := hp.odd_of_ne_two h2
    have hnd : ¬ 2 ∣ p := fun hd => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd).symm
    simp [h2, hodd, Nat.factorization_eq_zero_of_not_dvd hnd, Finset.filter_singleton]

private lemma card_sqRoots_eq_two_pow (n : ℕ) (hn : 0 < n) : (sqRoots n).card = 2 ^ expo n := by
  revert hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    have hp' : p.Prime := hp
    rw [expo_prime_pow p k hp' hk]
    by_cases h2 : p = 2
    · subst h2
      rcases k with _ | _ | _ | m
      · omega
      · decide
      · decide
      · simp [card_sqRoots_two_pow_add_three m]
    · rw [card_sqRoots_odd_pow p k hp' h2 hk]
      simp [h2]
  | zero => intro h; omega
  | one =>
    intro _
    have h1 : (sqRoots 1).card = 1 := by decide
    have h2 : expo 1 = 0 := by simp [expo]
    rw [h1, h2]
    rfl
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [card_sqRoots_mul (by omega) (by omega) hab, iha (by omega), ihb (by omega),
      expo_mul (by omega) (by omega) hab, pow_add]

/-- **Units modulo $L$ whose square is not $1$.** Let $L \ge 1$, let $e$ be the exponent of $2$
in $L$ and let $f$ be the number of distinct odd prime factors of $L$. Then the number of
integers $0 \le j < L$ with $\gcd(j, L) = 1$ and $j^2 \not\equiv 1 \pmod{L}$ is
$\varphi(L) - 2^{f + g(e)}$, where $g(e) = \max(0, \min(2, e - 1))$.

In the paper these $j$ index the Class A columns of a repetend table.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 2 (`integers-2025-A26-thm-2`). -/
theorem card_coprime_not_sq_modEq_one (L : ℕ) (hL : 0 < L) :
    ((Finset.range L).filter fun j => Nat.Coprime j L ∧ ¬ j ^ 2 ≡ 1 [MOD L]).card =
      L.totient - 2 ^ ((L.primeFactors.filter Odd).card + min 2 (L.factorization 2 - 1)) := by
  have hT : L.totient = ((Finset.range L).filter fun j => Nat.Coprime j L).card := by
    rw [Nat.totient_eq_card_coprime]
    exact congrArg Finset.card (Finset.filter_congr fun j _ => Nat.coprime_comm)
  have hsq : sqRoots L = ((Finset.range L).filter fun j => Nat.Coprime j L).filter
      fun j => j ^ 2 ≡ 1 [MOD L] := by
    ext j
    simp only [sqRoots, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h⟩
      exact ⟨⟨hj, Nat.coprime_of_mul_modEq_one j (by rwa [← pow_two])⟩, h⟩
    · rintro ⟨⟨hj, _⟩, h⟩
      exact ⟨hj, h⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.range L).filter fun j => Nat.Coprime j L) (fun j => j ^ 2 ≡ 1 [MOD L])
  have hfilt : ((Finset.range L).filter fun j => Nat.Coprime j L ∧ ¬ j ^ 2 ≡ 1 [MOD L]) =
      ((Finset.range L).filter fun j => Nat.Coprime j L).filter
        fun j => ¬ j ^ 2 ≡ 1 [MOD L] := by
    rw [Finset.filter_filter]
  have hcard := card_sqRoots_eq_two_pow L hL
  rw [hfilt]
  change _ = L.totient - 2 ^ expo L
  rw [← hcard, hsq]
  omega

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
import Mathlib.Data.FinEnum

/-!
# Deterministic symmetric ciphers are not CPA secure

The **re-encryption adversary** `CPAAdversary.reEncrypt m₀ m₁` against a private-key encryption
scheme challenges with the pair `(m₀, m₁)`, asks its encryption oracle for an encryption of `m₀`,
and guesses `1` (`true`) exactly when this answer differs from the challenge ciphertext: it
outputs `0` iff the two ciphertexts are equal. In the left-or-right experiment of Boneh and Shoup
(Attack Game 5.2), where every query is a pair of messages, these are the queries `(m₀, m₁)` and
then `(m₀, m₀)`, those of their Example 5.1, whose adversary outputs the opposite bit. It uses no
coins and makes one oracle query (`CPAAdversary.reEncrypt_queryBounded`).

`Cslib.Crypto.PRG.replayAttack` (`CSLibExt.Crypto.SymmetricKey.PRG`) is the same attack, there
on the stream cipher, but it is typed `CPAAdversary Y Y Unit`, with ciphertexts of the message
type, and it queries `m₀` before the challenge. `reEncrypt` allows ciphertexts of any type, as the
schemes here need, and asks for the challenge first, as in Boneh and Shoup's Example 5.1.

* `cpaExp_reEncrypt`: let the scheme be correct (`SymmEncScheme.Correct`), let `m₀ ≠ m₁`, and
  let the encryption of `m₀` be a point mass under every key in the support of key generation.
  Then the experiment `cpaExp` with challenge bit `b` outputs `b` with probability `1`. Under
  `b = 0` both ciphertexts encrypt `m₀` and are equal; under `b = 1` the challenge decrypts to
  `m₁` and the oracle's answer to `m₀`, so they differ. Hence the adversary wins the CPA game
  `cpaGame` with probability `1` (`cpaGame_reEncrypt`), its distinguishing advantage
  `|Pr[b' = 1 | b = 1] - Pr[b' = 1 | b = 0]|`, the CPA advantage of Boneh and Shoup, is `1`
  (`advantage_cpaExp_reEncrypt`), and its guessing advantage `cpaAdvantage` is `1 / 2`, the
  largest possible (`cpaAdvantage_reEncrypt`).
* `SymmEncScheme.exists_bijective_of_card_le`: a correct scheme whose ciphertext type `C` is
  finite, with `Nat.card C ≤ Nat.card M` for its message type `M`, encrypts, under every key in
  the support of key generation, by a bijection from messages to ciphertexts, so
  deterministically. Distinct messages have disjoint sets of possible ciphertexts, as decryption
  tells them apart.
* `deterministic_reEncrypt_attack`: let `S n` be a private-key encryption scheme on the `n`-bit
  messages `BitVec n` for every security parameter `n`, with ciphertexts of decidable equality,
  correct for every `n ≥ n₀`. If for every `n ≥ n₀` the encryption of `0ⁿ` is a point mass under
  every key in the support of key generation, the adversary `reEncrypt 0ⁿ 1ⁿ` wins the CPA game
  with probability `1`, and has distinguishing advantage `1`, for every `n ≥ n₀` with `n > 0`
  (for `n = 0` the two messages coincide). If for every `n ≥ n₀` the ciphertext type is finite
  with at most `2 ^ n` elements (no ciphertext expansion), the guessing advantage of this
  adversary family is not negligible (`NegligibleAdv`).
* `not_polyQueryCPASecure_of_card_le`: under the hypotheses of the second case, the family is
  not `PolyQueryCPASecure`, for any nonempty types of adversary coins.

The framework has no model of efficient computation (`CSLibExt.Crypto.Framework.Asymptotic`).
The adversary here is explicit: it makes one query and compares two ciphertexts.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 5.3 (Attack Game 5.2 and Example 5.1) and Exercise 5.10(a).
-/

@[expose] public section

namespace Cslib.Crypto.Framework

variable {M K C : Type*}

-- A distribution whose support lies in `{a}` is the point mass at `a`.
private theorem eq_pure_of_forall_mem_support {α : Type*} {p : PMF α} {a : α}
    (h : ∀ x ∈ p.support, x = a) : p = PMF.pure a := by
  have ha : a ∈ p.support := by
    obtain ⟨x, hx⟩ := p.support_nonempty
    exact h x hx ▸ hx
  ext x
  by_cases hx : x = a
  · subst hx
    rw [PMF.pure_apply_self, PMF.apply_eq_one_iff]
    exact Set.Subset.antisymm (fun y hy => h y hy) (Set.singleton_subset_iff.mpr ha)
  · rw [PMF.pure_apply_of_ne a x hx, PMF.apply_eq_zero_iff]
    exact fun hmem => hx (h x hmem)

namespace CPAAdversary

variable [DecidableEq C]

/-- **The re-encryption adversary** against a private-key encryption scheme. It challenges with
the pair `(m₀, m₁)`, asks its encryption oracle for an encryption of `m₀`, and guesses `true`
(the bit `1`) exactly when this answer differs from the challenge ciphertext, so it outputs `0`
iff the two ciphertexts are equal. It uses no coins. In Boneh and Shoup's left-or-right
experiment its two queries are `(m₀, m₁)` and `(m₀, m₀)`, those of their Example 5.1, whose
adversary outputs the opposite bit.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 5.3, Example 5.1. -/
noncomputable def reEncrypt (m₀ m₁ : M) : CPAAdversary M C Unit where
  coins := PMF.pure ()
  run _ := OracleComp.done ((m₀, m₁), fun c =>
    OracleComp.query m₀ fun c' => OracleComp.done (decide (c ≠ c')))

theorem reEncrypt_queryBounded (m₀ m₁ : M) : (reEncrypt (C := C) m₀ m₁).QueryBounded 1 :=
  fun _ _ _ => trivial

end CPAAdversary

/-! ### The attack on one scheme -/

namespace SymmEncScheme

/-- For a correct scheme and a key `k` in the support of key generation, a ciphertext that is a
possible encryption under `k` of both `m` and `m'` forces `m = m'`. -/
private theorem eq_of_mem_support_enc (S : SymmEncScheme M K C) (hS : S.Correct) {k : K}
    (hk : k ∈ S.gen.support) {m m' : M} {c : C} (h : c ∈ (S.enc k m).support)
    (h' : c ∈ (S.enc k m').support) : m = m' :=
  Option.some_injective _ ((hS k hk m c h).symm.trans (hS k hk m' c h'))

-- A correct scheme with at most as many ciphertexts as messages encrypts, under every key in the
-- support of key generation, by a bijection from messages to ciphertexts.
theorem exists_bijective_of_card_le (S : SymmEncScheme M K C) (hS : S.Correct) [Finite C]
    (hcard : Nat.card C ≤ Nat.card M) :
    ∀ k ∈ S.gen.support, ∃ e : M → C, Function.Bijective e ∧ ∀ m, S.enc k m = PMF.pure (e m) := by
  intro k hk
  choose e he using fun m => (S.enc k m).support_nonempty
  have hinj : Function.Injective e := fun m m' h =>
    S.eq_of_mem_support_enc hS hk (he m) (h ▸ he m')
  have hbij := hinj.bijective_of_nat_card_le hcard
  refine ⟨e, hbij, fun m => eq_pure_of_forall_mem_support fun c hc => ?_⟩
  obtain ⟨m', rfl⟩ := hbij.2 c
  rw [S.eq_of_mem_support_enc hS hk hc (he m')]

end SymmEncScheme

variable [DecidableEq C]

-- The re-encryption adversary always guesses the challenge bit.
theorem cpaExp_reEncrypt (S : SymmEncScheme M K C) (hS : S.Correct) {m₀ m₁ : M} (hm : m₀ ≠ m₁)
    (hdet : ∀ k ∈ S.gen.support, ∃ c, S.enc k m₀ = PMF.pure c) (b : Bool) :
    cpaExp S (CPAAdversary.reEncrypt m₀ m₁) b = PMF.pure b := by
  refine eq_pure_of_forall_mem_support fun g hg => ?_
  simp only [cpaExp, CPAAdversary.reEncrypt, OracleComp.done, OracleComp.query,
    FreeM.evalPMF_pure', FreeM.evalPMF_liftBind, PMF.pure_bind, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hg
  obtain ⟨k, hk, c, hc, c', hc', rfl⟩ := hg
  obtain ⟨c₀, hc₀⟩ := hdet k hk
  cases b with
  | false =>
    simp only [pick_false, hc₀, PMF.mem_support_pure_iff] at hc hc'
    simp [hc, hc']
  | true =>
    rw [pick_true] at hc
    apply decide_eq_true
    rintro rfl
    exact hm (S.eq_of_mem_support_enc hS hk hc' hc)

-- The re-encryption adversary wins the CPA game with probability `1`.
theorem cpaGame_reEncrypt (S : SymmEncScheme M K C) (hS : S.Correct) {m₀ m₁ : M} (hm : m₀ ≠ m₁)
    (hdet : ∀ k ∈ S.gen.support, ∃ c, S.enc k m₀ = PMF.pure c) :
    cpaGame S (CPAAdversary.reEncrypt m₀ m₁) = PMF.pure true := by
  simp only [cpaGame, bitGame, cpaExp_reEncrypt S hS hm hdet, PMF.pure_map, beq_self_eq_true,
    PMF.bind_const]

-- The distinguishing advantage of the re-encryption adversary is `1`.
theorem advantage_cpaExp_reEncrypt (S : SymmEncScheme M K C) (hS : S.Correct) {m₀ m₁ : M}
    (hm : m₀ ≠ m₁) (hdet : ∀ k ∈ S.gen.support, ∃ c, S.enc k m₀ = PMF.pure c) :
    advantage (cpaExp S (CPAAdversary.reEncrypt m₀ m₁) true)
      (cpaExp S (CPAAdversary.reEncrypt m₀ m₁) false) = 1 := by
  simp [cpaExp_reEncrypt S hS hm hdet, advantage]

-- The guessing advantage of the re-encryption adversary is `1 / 2`.
theorem cpaAdvantage_reEncrypt (S : SymmEncScheme M K C) (hS : S.Correct) {m₀ m₁ : M}
    (hm : m₀ ≠ m₁) (hdet : ∀ k ∈ S.gen.support, ∃ c, S.enc k m₀ = PMF.pure c) :
    cpaAdvantage S (CPAAdversary.reEncrypt m₀ m₁) = 1 / 2 := by
  rw [cpaAdvantage_eq, advantage_cpaExp_reEncrypt S hS hm hdet]

/-! ### Families of schemes on `n`-bit messages -/

-- A function equal to a positive constant from some point on is not negligible.
private theorem not_negligibleAdv_of_eq_of_le {ε : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (h : ∀ n, N ≤ n → ε n = δ) : ¬ NegligibleAdv ε := by
  intro hε
  obtain ⟨N', hN'⟩ := hε.eventually_le 1
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hle := hN' (max (max N N') (m + 1)) (by omega)
  rw [h _ (by omega), pow_one] at hle
  have hpos : (0 : ℝ) < ((max (max N N') (m + 1) : ℕ) : ℝ) := by positivity
  have hmn : (m : ℝ) < ((max (max N N') (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m < max (max N N') (m + 1))
  rw [le_div_iff₀ hpos] at hle
  rw [div_lt_iff₀ hδ] at hm
  nlinarith

-- `0ⁿ` and `1ⁿ` differ for `n > 0`.
private theorem zero_ne_allOnes {n : ℕ} (hn : 0 < n) : (0 : BitVec n) ≠ BitVec.allOnes n :=
  fun h => hn.ne' (BitVec.allOnes_eq_zero_iff.mp h.symm)

-- There are `2 ^ n` messages of `n` bits.
private theorem natCard_bitVec (n : ℕ) : Nat.card (BitVec n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]

/-- **Deterministic symmetric ciphers are not CPA secure** (Boneh and Shoup, Example 5.1 and
Exercise 5.10(a)). Let `S n` be a private-key encryption scheme on the `n`-bit messages `BitVec n`
for every `n`, with ciphertexts of decidable equality, correct (`SymmEncScheme.Correct`) for
every `n ≥ n₀`. Let `A n` be the re-encryption adversary
`CPAAdversary.reEncrypt 0 (BitVec.allOnes n)`: it challenges with `(0ⁿ, 1ⁿ)`, then asks its
encryption oracle for an encryption of `0ⁿ`, and outputs `0` iff the two ciphertexts are equal.

1. If for every `n ≥ n₀` the encryption of `0ⁿ` is a point mass under every key in the support
   of key generation, then for every `n ≥ n₀` with `n > 0` the adversary `A n` wins the CPA
   indistinguishability experiment `cpaGame` with probability `1`, and its distinguishing
   advantage `|Pr[b' = 1 | b = 1] - Pr[b' = 1 | b = 0]|` (`advantage` of the two worlds of
   `cpaExp`), the CPA advantage of Boneh and Shoup, is `1`.
2. If for every `n ≥ n₀` the ciphertext type of `S n` is finite with at most `2 ^ n` elements,
   the number of messages (zero ciphertext expansion), then the guessing advantage
   `cpaAdvantage` of the adversary family `A` is not negligible (`NegligibleAdv`).

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 5.3, Example 5.1, and Exercise 5.10(a). -/
theorem deterministic_reEncrypt_attack {K C : ℕ → Type*} [∀ n, DecidableEq (C n)]
    (S : (n : ℕ) → SymmEncScheme (BitVec n) (K n) (C n)) (n₀ : ℕ)
    (hS : ∀ n ≥ n₀, (S n).Correct) :
    ((∀ n ≥ n₀, ∀ k ∈ (S n).gen.support, ∃ c, (S n).enc k 0 = PMF.pure c) →
      ∀ n ≥ n₀, 0 < n →
        cpaGame (S n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) = PMF.pure true ∧
        advantage (cpaExp (S n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) true)
          (cpaExp (S n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) false) = 1) ∧
    ((∀ n ≥ n₀, Finite (C n) ∧ Nat.card (C n) ≤ 2 ^ n) →
      ¬ NegligibleAdv fun n =>
        cpaAdvantage (S n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n))) := by
  refine ⟨fun hdet n hn hpos => ⟨cpaGame_reEncrypt _ (hS n hn) (zero_ne_allOnes hpos) (hdet n hn),
    advantage_cpaExp_reEncrypt _ (hS n hn) (zero_ne_allOnes hpos) (hdet n hn)⟩, fun hcard => ?_⟩
  refine not_negligibleAdv_of_eq_of_le (δ := 1 / 2) (N := max n₀ 1) (by norm_num) fun n hn => ?_
  have hn₀ : n₀ ≤ n := le_of_max_le_left hn
  have hpos : 0 < n := le_of_max_le_right hn
  obtain ⟨_, hc⟩ := hcard n hn₀
  refine cpaAdvantage_reEncrypt _ (hS n hn₀) (zero_ne_allOnes hpos) fun k hk => ?_
  obtain ⟨e, -, he⟩ :=
    (S n).exists_bijective_of_card_le (hS n hn₀) (by rwa [natCard_bitVec]) k hk
  exact ⟨e 0, he 0⟩

-- Under the hypotheses of the second case of `deterministic_reEncrypt_attack`, the family is not
-- `PolyQueryCPASecure`, whatever the (nonempty) types of adversary coins: the re-encryption
-- adversary, with its coins fixed, makes one query.
theorem not_polyQueryCPASecure_of_card_le {K C : ℕ → Type*}
    (S : (n : ℕ) → SymmEncScheme (BitVec n) (K n) (C n)) (n₀ : ℕ)
    (hS : ∀ n ≥ n₀, (S n).Correct) (hcard : ∀ n ≥ n₀, Finite (C n) ∧ Nat.card (C n) ≤ 2 ^ n)
    (R : ℕ → Type*) [∀ n, Nonempty (R n)] : ¬ PolyQueryCPASecure S R := by
  classical
  intro hsec
  let A : (n : ℕ) → CPAAdversary (BitVec n) (C n) (R n) := fun n =>
    { coins := PMF.pure (Classical.arbitrary (R n))
      run := fun _ => (CPAAdversary.reEncrypt (C := C n) (0 : BitVec n) (BitVec.allOnes n)).run () }
  have hqb : ∀ n, (A n).QueryBounded 1 := fun n _ =>
    CPAAdversary.reEncrypt_queryBounded (C := C n) (0 : BitVec n) (BitVec.allOnes n) ()
  have hA : PolyQueryBounded (fun _ q A => CPAAdversary.QueryBounded q A) A :=
    ⟨1, fun n => by simpa using hqb n⟩
  have hexp : ∀ n,
      cpaExp (S n) (A n) = cpaExp (S n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) :=
    fun n => funext fun b => by simp only [cpaExp, A, CPAAdversary.reEncrypt, PMF.pure_bind]
  have hadv : ∀ n, cpaAdvantage (S n) (A n) =
      cpaAdvantage (S n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) := fun n => by
    rw [cpaAdvantage, cpaAdvantage, cpaGame, cpaGame, hexp]
  exact (deterministic_reEncrypt_attack S n₀ hS).2 hcard ((hsec A hA).mono fun n => (hadv n).ge)

end Cslib.Crypto.Framework

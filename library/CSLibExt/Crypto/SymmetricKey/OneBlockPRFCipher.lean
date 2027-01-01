/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Migration
public import CSLibExt.Crypto.SymmetricKey.RandomIVStream
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs
import CSLibExt.Crypto.Framework.Negligible

/-!
# The one-block PRF cipher is CPA secure but not CCA secure

The one-block PRF cipher `Cslib.Crypto.Framework.Migration.prfEnc F` encrypts an `n`-bit message
`m` under the key `k` as `(r, F k r + m)` for a uniform `n`-bit string `r`
(`Cslib.Crypto.PRF.encrypt`); here `n`-bit strings are functions `Fin n → ZMod 2`, added bitwise.
`polyQueryCPASecure_and_not_polyQueryCCASecure_prfEnc` shows, for a family of these ciphers indexed
by the security parameter, that it is CPA secure when the keyed functions form a PRF and `2^{-n}`
is negligible, but that it is not CCA secure: `oneBlockFlipAdversary` makes one decryption query
and always outputs the challenge bit.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Crypto.Framework Cslib.Crypto.Framework.Migration

/-- **The bit-flip attack on the one-block PRF cipher.** For $n$-bit messages, the
chosen-ciphertext adversary that challenges with $0^n$ and $1^n$, asks for the decryption of the
challenge ciphertext $(r, c)$ with the first bit of $c$ flipped, flips that bit back in the answer
and outputs true exactly when it obtains $1^n$. Its coins, drawn from `coins`, are not used.

Writing $n$-bit strings as functions `Fin n → ZMod 2`, added bitwise, deciding by flipping the
first bit of the answer back and outputting true exactly when this gives $1^n$, and drawing coins
that the adversary ignores, is introduced here.

Source: the adversary in the statement on the repository page `one-block-prf-cipher-not-cca.md` in
`graph/roadmap/ComputerScience/cryptography/symmetric-key/symmetric-encryption-security-notions/`,
which credits [J. Katz and Y. Lindell, *Introduction to Modern Cryptography* (Construction 3.28,
Theorem 3.29 and Section 5.1)][katz2020modern] (not read; unverified). -/
def oneBlockFlipAdversary (n : ℕ) {R : Type} (coins : PMF R) :
    CCAAdversary (Fin n → ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) R where
  coins := coins
  run _ := .pure ((0, 1), fun c =>
    .liftBind (.inr (c.1, c.2 + fun i : Fin n => if (i : ℕ) = 0 then 1 else 0)) fun a =>
      .pure (decide (Option.map (· + fun i : Fin n => if (i : ℕ) = 0 then 1 else 0) a = some 1)))

/-! ### The one-block PRF cipher as random-IV stream encryption -/

section Bridge

variable {n : ℕ} {K : Type}

-- An `n`-bit string as a vector of booleans, `true` for `1`, and as a list.
private def toVector (v : Fin n → ZMod 2) : List.Vector Bool n :=
  List.Vector.ofFn fun i => decide (v i = 1)

private def bits (v : Fin n → ZMod 2) : List Bool := (toVector v).toList

private theorem bits_eq (v : Fin n → ZMod 2) : bits v = List.ofFn fun i => decide (v i = 1) := by
  simp [bits, toVector]

private theorem length_bits (v : Fin n → ZMod 2) : (bits v).length = n := by
  simp [bits_eq]

private theorem decide_eq_one_injective :
    Function.Injective fun x : ZMod 2 => decide (x = 1) := by
  decide

private theorem bits_injective : Function.Injective (bits (n := n)) := by
  intro v w h
  rw [bits_eq, bits_eq] at h
  funext i
  exact decide_eq_one_injective (congrFun (List.ofFn_injective h) i)

private theorem xor_decide_eq_one (x y : ZMod 2) :
    xor (decide (x = 1)) (decide (y = 1)) = decide (x + y = 1) := by
  revert x y
  decide

private theorem zipWith_xor_bits (v w : Fin n → ZMod 2) :
    List.zipWith xor (bits v) (bits w) = bits (v + w) := by
  apply List.ext_getElem
  · simp [bits_eq]
  · intro i h₁ h₂
    simp [bits_eq, xor_decide_eq_one]

private theorem bits_zero : bits (0 : Fin n → ZMod 2) = List.replicate n false := by
  apply List.ext_getElem <;> simp [bits_eq]

private theorem bits_one : bits (1 : Fin n → ZMod 2) = List.replicate n true := by
  apply List.ext_getElem <;> simp [bits_eq]

private theorem bits_firstBit (hn : 0 < n) :
    bits (fun i : Fin n => if (i : ℕ) = 0 then 1 else 0) = Modes.flipFirst n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  apply List.ext_getElem
  · simp [bits_eq, Modes.flipFirst]
  · intro i h₁ h₂
    rcases i with _ | i
    · simp [bits_eq, Modes.flipFirst]
    · simp [bits_eq, Modes.flipFirst]

private def ofVector (w : List.Vector Bool n) : Fin n → ZMod 2 := fun i => if w.get i then 1 else 0

private theorem ofVector_toVector (v : Fin n → ZMod 2) : ofVector (toVector v) = v := by
  funext i
  have : ∀ x : ZMod 2, (if decide (x = 1) then 1 else 0) = x := by decide
  simpa [ofVector, toVector, List.Vector.get_ofFn] using this (v i)

private theorem toVector_ofVector (w : List.Vector Bool n) : toVector (ofVector w) = w := by
  apply List.Vector.ext
  intro i
  simp only [toVector, ofVector, List.Vector.get_ofFn]
  have : ∀ x : Bool, decide ((if x = true then (1 : ZMod 2) else 0) = 1) = x := by decide
  exact this _

private def vectorEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ List.Vector Bool n where
  toFun := toVector
  invFun := ofVector
  left_inv := ofVector_toVector
  right_inv := toVector_ofVector

-- The keystream of the one-block PRF cipher: the `n` bits of `F k r` for the IV `r`, cut or
-- padded with zeros to the requested length.
private def keystream (F : K → (Fin n → ZMod 2) → (Fin n → ZMod 2)) (k : K)
    (iv : List.Vector Bool n) (ℓ : ℕ) : List.Vector Bool ℓ :=
  ⟨(bits (F k (ofVector iv))).take ℓ ++ List.replicate (ℓ - n) false, by
    simp [length_bits]
    omega⟩

private theorem keystream_toList (F : K → (Fin n → ZMod 2) → (Fin n → ZMod 2)) (k : K)
    (r : Fin n → ZMod 2) {ℓ : ℕ} (hℓ : ℓ = n) :
    (keystream F k (toVector r) ℓ).toList = bits (F k r) := by
  subst hℓ
  simp [keystream, ofVector_toVector, List.take_of_length_le (length_bits _).le]

-- A ciphertext `(r, c)` as the bit string `r ‖ c`.
private def code (c : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : List Bool := bits c.1 ++ bits c.2

private theorem code_injective : Function.Injective (code (n := n)) := by
  intro c d h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [length_bits])
  exact Prod.ext (bits_injective h₁) (bits_injective h₂)

private theorem ivStreamEnc_toVector (F : K → (Fin n → ZMod 2) → (Fin n → ZMod 2)) (k : K)
    (r m : Fin n → ZMod 2) :
    Modes.ivStreamEnc (keystream F) k (toVector r) (bits m) = code (r, F k r + m) := by
  simp only [Modes.ivStreamEnc, keystream_toList F k r (length_bits m), zipWith_xor_bits, code]
  rfl

private theorem enc_bits [Fintype K] [Nonempty K] (F : K → (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (gen : PMF K) (k : K)
    (m : Fin n → ZMod 2) :
    (Modes.randomIVStream n gen (keystream F)).enc k (bits m) = ((prfEnc F).enc k m).map code := by
  change (Cslib.Probability.PMF.uniformOfFintype (List.Vector Bool n)).map
      (fun iv => Modes.ivStreamEnc (keystream F) k iv (bits m)) =
    ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)).map
      (fun r => encrypt (F k) m r)).map code
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (vectorEquiv n), PMF.map_comp,
    PMF.map_comp]
  congr 1
  funext r
  simp [vectorEquiv, ivStreamEnc_toVector, encrypt]

private theorem dec_code [Fintype K] [Nonempty K] (F : K → (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (gen : PMF K) (k : K)
    (c : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (Modes.randomIVStream n gen (keystream F)).dec k (code c) =
      ((prfEnc F).dec k c).map bits := by
  have h : code c = Modes.ivStreamEnc (keystream F) k (toVector c.1) (bits (c.2 - F k c.1)) := by
    rw [ivStreamEnc_toVector, add_sub_cancel]
  rw [h, Modes.dec_ivStreamEnc]
  rfl

private theorem maskBody_code (hn : 0 < n) (c : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Modes.maskBody n (code c, Modes.flipFirst n) =
      code (c.1, c.2 + fun i : Fin n => if (i : ℕ) = 0 then 1 else 0) := by
  simp only [Modes.maskBody, code]
  rw [List.take_left' (length_bits _), List.drop_left' (length_bits _), ← bits_firstBit hn,
    zipWith_xor_bits]

-- The decisions of the two attacks agree on corresponding answers.
private theorem decide_answer (hn : 0 < n) (a : Option (Fin n → ZMod 2)) :
    decide (Option.map (· + (fun i : Fin n => if (i : ℕ) = 0 then 1 else 0)) a = some 1) =
      decide ((a.map bits).map (fun m => List.zipWith xor m (Modes.flipFirst n)) =
        some (bits (1 : Fin n → ZMod 2))) := by
  rcases a with _ | x
  · simp
  · rw [Option.map_some, Option.map_some, Option.map_some, ← bits_firstBit hn, zipWith_xor_bits]
    exact decide_eq_decide.mpr ⟨fun h => by rw [Option.some.inj h],
      fun h => by rw [bits_injective (Option.some.inj h)]⟩

-- The CCA experiment of the one-block PRF cipher against the bit-flip attack is that of random-IV
-- stream encryption with the keystream `keystream F` against `Modes.bitFlipAdversary`.
private theorem ccaGame_eq_randomIVStream [Fintype K] [Nonempty K]
    (F : K → (Fin n → ZMod 2) → (Fin n → ZMod 2)) (hn : 0 < n) {R : Type} (coins : PMF R) :
    ccaGame (prfEnc F) (oneBlockFlipAdversary n coins) =
      ccaGame (Modes.randomIVStream n (Cslib.Probability.PMF.uniformOfFintype K) (keystream F))
        (Modes.bitFlipAdversary n (bits (0 : Fin n → ZMod 2)) (bits (1 : Fin n → ZMod 2))
          coins) := by
  have hlen : (bits (0 : Fin n → ZMod 2)).length = n := length_bits _
  simp only [ccaGame]
  congr 1
  funext b
  simp only [ccaExp, oneBlockFlipAdversary, Modes.bitFlipAdversary, FreeM.evalPMF_pure',
    PMF.pure_bind, hlen]
  change (Cslib.Probability.PMF.uniformOfFintype K).bind _ =
    (Cslib.Probability.PMF.uniformOfFintype K).bind _
  congr 1
  funext k
  congr 1
  funext _
  have hpick : Framework.pick (bits (0 : Fin n → ZMod 2), bits (1 : Fin n → ZMod 2)) b =
      bits (Framework.pick ((0 : Fin n → ZMod 2), 1) b) := by
    cases b <;> rfl
  simp only [hpick, enc_bits, PMF.bind_map]
  congr 1
  funext c
  have hiff : (some (code c) =
      some (code (c.1, c.2 + fun i : Fin n => if (i : ℕ) = 0 then 1 else 0))) ↔
      (some c = some (c.1, c.2 + fun i : Fin n => if (i : ℕ) = 0 then 1 else 0)) := by
    simp only [Option.some.injEq]
    exact code_injective.eq_iff
  simp only [Function.comp_apply, FreeM.evalPMF_liftBind, ccaOracle, PMF.pure_bind,
    FreeM.evalPMF_pure', length_bits, maskBody_code hn, dec_code]
  congr 1
  by_cases h : some c = some (c.1, c.2 + fun i : Fin n => if (i : ℕ) = 0 then 1 else 0)
  · simp only [h, hiff.mpr h, ↓reduceIte]
    exact decide_answer hn none
  · simp only [h, mt hiff.mp h, ↓reduceIte]
    exact decide_answer hn _

end Bridge

/-! ### The attack -/

private theorem queryBounded_oneBlockFlipAdversary (n : ℕ) {R : Type} (coins : PMF R) :
    (oneBlockFlipAdversary n coins).QueryBounded 1 :=
  fun _ _ _ => trivial

private theorem ccaGame_oneBlockFlipAdversary {n : ℕ} {K : Type} [Fintype K] [Nonempty K]
    (F : K → (Fin n → ZMod 2) → (Fin n → ZMod 2)) (hn : 0 < n) {R : Type} (coins : PMF R) :
    ccaGame (prfEnc F) (oneBlockFlipAdversary n coins) = PMF.pure true := by
  rw [ccaGame_eq_randomIVStream F hn coins]
  have h01 : bits (0 : Fin n → ZMod 2) ≠ bits (1 : Fin n → ZMod 2) := by
    rw [bits_zero, bits_one]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [List.replicate_succ]
  have hmal := (Modes.randomIVStream_malleable n (Cslib.Probability.PMF.uniformOfFintype K)
    (keystream F)).2.2 (bits (0 : Fin n → ZMod 2)) (bits (1 : Fin n → ZMod 2))
    (by rw [length_bits, length_bits]) h01
  have hcoins : ccaGame (Modes.randomIVStream n (Cslib.Probability.PMF.uniformOfFintype K)
      (keystream F)) (Modes.bitFlipAdversary n (bits (0 : Fin n → ZMod 2))
        (bits (1 : Fin n → ZMod 2)) coins) =
      ccaGame (Modes.randomIVStream n (Cslib.Probability.PMF.uniformOfFintype K) (keystream F))
        (Modes.bitFlipAdversary n (bits (0 : Fin n → ZMod 2)) (bits (1 : Fin n → ZMod 2))
          (PMF.pure ())) := by
    simp only [ccaGame]
    congr 1
    funext b
    simp only [ccaExp, Modes.bitFlipAdversary, PMF.bind_const]
  rw [hcoins]
  exact hmal.2.1

/-! ### CPA security -/

section CPA

-- Fixing the coins of a CPA adversary: some coins in the support of its coin distribution give an
-- adversary with deterministic coins and at least the same advantage.
private theorem exists_cpaAdvantage_le_fixed {M K C R : Type*} (S : SymmEncScheme M K C)
    (A : Framework.CPAAdversary M C R) :
    ∃ r ∈ A.coins.support, Framework.cpaAdvantage S A ≤
      Framework.cpaAdvantage S ⟨Cslib.Probability.PMF.uniformOfFintype Unit, fun _ => A.run r⟩ := by
  set f : R → PMF Bool := fun r =>
    Framework.cpaGame S ⟨Cslib.Probability.PMF.uniformOfFintype Unit, fun _ => A.run r⟩ with hf
  have hgame : Framework.cpaGame S A = A.coins.bind f := by
    simp only [hf, Framework.cpaGame, bitGame, cpaExp, PMF.map_bind, PMF.bind_const]
    conv_lhs => arg 2; ext b; rw [PMF.bind_comm]
    conv_lhs => rw [PMF.bind_comm]
  by_cases hge : 1 / 2 ≤ winProb (Framework.cpaGame S A)
  · obtain ⟨r, hr, hle⟩ := Cslib.Probability.PMF.exists_mem_support_bind_apply_le A.coins f true
    refine ⟨r, hr, ?_⟩
    have hw : winProb (Framework.cpaGame S A) ≤ winProb (f r) := by
      rw [winProb, winProb, hgame]
      exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
    simp only [Framework.cpaAdvantage, guessAdvantage]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by simpa [hf] using (by linarith : (0 : ℝ) ≤
      winProb (f r) - 1 / 2))]
    simpa [hf] using (by linarith : winProb (Framework.cpaGame S A) - 1 / 2 ≤ winProb (f r) - 1 / 2)
  · obtain ⟨r, hr, hle⟩ := Cslib.Probability.PMF.exists_mem_support_bind_apply_le A.coins f false
    refine ⟨r, hr, ?_⟩
    have hw : (Framework.cpaGame S A false).toReal ≤ (f r false).toReal := by
      rw [hgame]
      exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
    rw [toReal_apply_false, toReal_apply_false] at hw
    simp only [Framework.cpaAdvantage, guessAdvantage]
    rw [abs_of_neg (by linarith), abs_of_nonpos (by simpa [hf] using (by linarith : winProb (f r) -
      1 / 2 ≤ 0))]
    simpa [hf] using
      (by linarith : -(winProb (Framework.cpaGame S A) - 1 / 2) ≤ -(winProb (f r) - 1 / 2))

-- The statistical term of the PRF reduction is negligible when `2^{-n}` is.
private theorem negligibleAdv_eval_div_card {n : ℕ → ℕ}
    (hn : NegligibleAdv fun s => (2 : ℝ)⁻¹ ^ n s) (p : Polynomial ℕ) :
    NegligibleAdv fun s =>
      ((p.eval s : ℕ) : ℝ) / (2 * (Fintype.card (Fin (n s) → ZMod 2) : ℝ)) := by
  have h0 : ∀ᶠ s in Filter.atTop, (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n s :=
    Filter.Eventually.of_forall fun _ => by positivity
  have hd := (hn.superpolynomialDecay h0).polynomial_mul (p.map (Nat.castRingHom ℝ))
  refine ((NegligibleAdv.of_superpolynomialDecay hd).const_mul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).mono fun s => le_of_eq ?_
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Polynomial.eval_natCast_map,
    Nat.cast_pow, Nat.cast_ofNat, Nat.coe_castRingHom, inv_pow, Nat.cast_id]
  field_simp

end CPA

/-! ### The theorem -/

/-- **The one-block PRF cipher is CPA secure but not CCA secure.** For each security parameter
$s$ let $K_s$ be a finite nonempty set of keys, $n_s$ a block length and
$F_s \colon K_s \times \{0,1\}^{n_s} \to \{0,1\}^{n_s}$ a keyed function, with $n_s$-bit strings
written as functions `Fin (n s) → ZMod 2` and added bitwise. The one-block PRF cipher
`prfEnc (F s)` encrypts an $n_s$-bit message $m$ under a uniform key $k$ as
$(r, F_s(k, r) \oplus m)$ for a uniform $n_s$-bit string $r$ (`encrypt`). Suppose that
$2^{-n_s}$ is negligible, and that $F$ is a PRF: for every query bound $q$, $F$ is PRF-secure
(`PRFSecure`) against a class of distinguisher families that contains, for every polynomial
$p$, the PRF distinguishers (`cpaReduction`) built from every family of CPA adversaries with
deterministic coins making at most $p(s)$ encryption queries. Then:

* the family of ciphers is CPA secure against adversary families making polynomially many queries
  (`PolyQueryCPASecure`), for any nonempty coin types;
* whenever $n_s \ge 1$, the adversary `oneBlockFlipAdversary`, which challenges with $0^{n_s}$ and
  $1^{n_s}$ and asks for the decryption of the challenge ciphertext with the first bit of its second
  component flipped, makes at most one query and wins the CCA experiment `ccaGame` with probability
  $1$;
* so the family is not CCA secure against adversary families making polynomially many queries
  (`PolyQueryCCASecure`), for any nonempty coin types.

`PolyQueryCPASecure` and `PolyQueryCCASecure` take no class of admissible adversaries: they bound
only the number of oracle queries, by a polynomial in $s$, and allow unbounded local computation,
so they are not the probabilistic polynomial-time notions. The efficiency of $F$ is not modelled,
and the only restriction on PRF distinguishers is what the classes `Adm q` encode.

Writing $n_s$-bit strings as functions `Fin (n s) → ZMod 2`, added bitwise, is introduced here.
Reading "$F$ is a PRF" as PRF security, for every query bound, against classes that contain the
reductions of polynomial-query CPA adversaries (the assumption `hred` relating the classes) is
introduced here. The proof transports the attack of `Cslib.Crypto.Modes.randomIVStream_malleable`
along an encoding of the cipher as random-IV stream encryption, and bounds the CPA advantage with
`Cslib.Crypto.Framework.Migration.prf_cpaAdvantage_le` after fixing the adversary's coins.

Source: as stated on the repository page `one-block-prf-cipher-not-cca.md` in
`graph/roadmap/ComputerScience/cryptography/symmetric-key/symmetric-encryption-security-notions/`,
which credits [J. Katz and Y. Lindell, *Introduction to Modern Cryptography* (Construction 3.28,
Theorem 3.29 and Section 5.1)][katz2020modern] (not read; unverified). -/
theorem polyQueryCPASecure_and_not_polyQueryCCASecure_prfEnc {K : ℕ → Type}
    [∀ s, Fintype (K s)] [∀ s, Nonempty (K s)] {n : ℕ → ℕ}
    (F : (s : ℕ) → K s → (Fin (n s) → ZMod 2) → Fin (n s) → ZMod 2)
    (hn : NegligibleAdv fun s => (2 : ℝ)⁻¹ ^ n s)
    (Adm : (q : ℕ → ℕ) → ((s : ℕ) → (Fin (q s) → Fin (n s) → ZMod 2) × (Fin (n s) → ZMod 2) ×
      Bool × Unit → OracleComp (Fin (n s) → ZMod 2) (Fin (n s) → ZMod 2) Bool) → Prop)
    (hred : ∀ (p : Polynomial ℕ)
      (B : (s : ℕ) → PRF.CPAAdversary (Fin (n s) → ZMod 2) (Fin (n s) → ZMod 2) Unit),
      (∀ s, (toCPAAdversary (B s)).QueryBounded (p.eval s)) →
        Adm (fun s => p.eval s) fun s => cpaReduction (p.eval s) (B s))
    (hF : ∀ q, PRFSecure F (Adm q)) (R : ℕ → Type) [∀ s, Nonempty (R s)] :
    PolyQueryCPASecure (fun s => prfEnc (F s)) R ∧
      (∀ s, 0 < n s → ∀ {T : Type} (coins : PMF T),
        (oneBlockFlipAdversary (n s) coins).QueryBounded 1 ∧
          ccaGame (prfEnc (F s)) (oneBlockFlipAdversary (n s) coins) = PMF.pure true) ∧
      ¬ PolyQueryCCASecure (fun s => prfEnc (F s)) R := by
  refine ⟨fun A hA => ?_, fun s hs T coins => ⟨queryBounded_oneBlockFlipAdversary _ _,
    ccaGame_oneBlockFlipAdversary (F s) hs coins⟩, fun h => ?_⟩
  · obtain ⟨p, hp⟩ := hA
    choose r _ hle using fun s => exists_cpaAdvantage_le_fixed (prfEnc (F s)) (A s)
    let B : (s : ℕ) → PRF.CPAAdversary (Fin (n s) → ZMod 2) (Fin (n s) → ZMod 2) Unit :=
      fun s _ => (A s).run (r s)
    have hB : ∀ s, (toCPAAdversary (B s)).QueryBounded (p.eval s) := fun s _ => hp s (r s)
    refine ((hF (fun s => p.eval s) _ (hred p B hB)).add
      (negligibleAdv_eval_div_card hn p)).mono fun s => ?_
    exact (hle s).trans (prf_cpaAdvantage_le (F s) (B s) (hB s))
  · have hA := h (fun s => oneBlockFlipAdversary (n s) (PMF.pure (Classical.arbitrary (R s))))
      ⟨1, fun s => by simpa using queryBounded_oneBlockFlipAdversary (n s) _⟩
    obtain ⟨N₂, hN₂⟩ := hn.eventually_le 1
    refine not_negligibleAdv_const (by norm_num : (0 : ℝ) < 1 / 2)
      (NegligibleAdv.of_eventually_le fun c => ?_)
    obtain ⟨N₁, hN₁⟩ := hA.eventually_le c
    refine ⟨max (max N₁ N₂) 3, fun s hs => ?_⟩
    have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast (le_trans (le_max_right _ _) hs)
    have hpos : 0 < n s := by
      by_contra h0
      have := hN₂ s (by omega)
      rw [Nat.eq_zero_of_not_pos h0, pow_zero, pow_one, le_div_iff₀ (by linarith)] at this
      linarith
    have h12 : guessAdvantage (PMF.pure true) = 1 / 2 := by norm_num [guessAdvantage]
    have := hN₁ s (by omega)
    change ccaAdvantage _ _ ≤ _ at this
    rwa [ccaAdvantage, ccaGame_oneBlockFlipAdversary (F _) hpos, h12] at this

end Cslib.Crypto.PRF

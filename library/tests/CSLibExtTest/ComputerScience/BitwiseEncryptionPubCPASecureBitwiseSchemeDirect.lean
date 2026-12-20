/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.BitwiseEncryptionPubCPASecureBitwiseSchemeDirect

/-!
# Bitwise encryption `ℓ`-factor bound (tests)

Concrete checks of `Cslib.Crypto.PublicKey.pubCPASecure_bitwiseScheme_direct`: a scheme sending
the bit in the clear gives a two-bit distinguisher with advantage `1/2`, so the direct reduction
has advantage at least `1/4`; empty words have advantage `0`; the asymptotic clause derives CPA
security of the bitwise family from a single-bit family leaking the bit with probability `2⁻ⁿ`,
whose advantage is nonzero but negligible, with word lengths `ℓ n = n`; and the asymptotic
clause applies to a blind family as a boundary check.

The cleartext, empty-word and blind-scheme tests adapt
`CSLibExtTest/Crypto/PublicKey/BitwiseEncryptionTests.lean`; the leaky-family tests are separate.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.BitwiseEncryptionPubCPASecureBitwiseSchemeDirect

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

/-! ### A scheme that sends the bit in the clear -/

private noncomputable def plain : PKEScheme Bool Unit Unit Bool where
  gen := PMF.pure ((), ())
  enc _ m := PMF.pure m
  dec _ c := some c

private noncomputable def distinguisher :
    PubCPAAdversary (Fin 2 → Bool) Unit (Fin 2 → Bool) Unit where
  coins := PMF.pure ()
  choose _ _ := (fun _ => false, fun _ => true)
  guess _ c _ := c 0

private theorem pubCpaExp_distinguisher (b : Bool) :
    pubCpaExp (bitwiseScheme plain 2) distinguisher b = PMF.pure b := by
  cases b <;> simp [pubCpaExp, bitwiseScheme, plain, distinguisher, Bitwise.piPMF_pure,
    PMF.pure_map]

private theorem pubCpaAdvantage_distinguisher :
    pubCpaAdvantage (bitwiseScheme plain 2) distinguisher = 1 / 2 := by
  rw [pubCpaAdvantage_eq, pubCpaExp_distinguisher, pubCpaExp_distinguisher]
  simp [advantage]

example : (1 : ℝ) / 4 ≤ pubCpaAdvantage plain
    (directBitwiseReduction (fun _ m (_ : Unit) => m) (PMF.pure ()) distinguisher) := by
  have hb := (pubCPASecure_bitwiseScheme_direct (R := fun _ => Unit) (Rnd := fun _ => Unit)
    (fun _ => plain) (fun _ => 2) (fun _ _ m _ => m) (fun _ => PMF.pure ())
    (fun _ _ m => (PMF.pure_map (fun _ => m) ()).symm) (fun _ => True) (fun _ => True)).1 0
    distinguisher
  rw [pubCpaAdvantage_distinguisher] at hb
  push_cast at hb
  linarith

/-! ### Empty words -/

private noncomputable def emptyAdversary :
    PubCPAAdversary (Fin 0 → Bool) Unit (Fin 0 → Bool) Unit where
  coins := PMF.pure ()
  choose _ _ := (Fin.elim0, Fin.elim0)
  guess _ _ _ := true

example : pubCpaAdvantage (bitwiseScheme plain 0) emptyAdversary = 0 := by
  have h := (pubCPASecure_bitwiseScheme_direct (R := fun _ => Unit) (Rnd := fun _ => Unit)
    (fun _ => plain) (fun _ => 0) (fun _ _ m _ => m) (fun _ => PMF.pure ())
    (fun _ _ m => (PMF.pure_map (fun _ => m) ()).symm) (fun _ => True) (fun _ => True)).1 0
    emptyAdversary
  simp only [Nat.cast_zero, zero_mul] at h
  exact le_antisymm h (abs_nonneg _)

/-! ### The asymptotic clause on a leaky family -/

/-- Uniform coins for the leaky scheme: the bit leaks exactly when the draw equals `0`. -/
private noncomputable def leakCoins (n : ℕ) : PMF (Fin (2 ^ n)) :=
  uniformOfFintype (Fin (2 ^ n))

/-- Leak the message bit when the coin draw is `0`, and output no information otherwise. -/
private def leakEnc (n : ℕ) (_ : Unit) (m : Bool) (x : Fin (2 ^ n)) : Option Bool :=
  if x = 0 then some m else none

/-- The single-bit scheme family leaking its message bit with probability `2⁻ⁿ`. -/
private noncomputable def leaky (n : ℕ) : PKEScheme Bool Unit Unit (Option Bool) where
  gen := PMF.pure ((), ())
  enc pk m := (leakCoins n).map (leakEnc n pk m)
  dec _ c := c

/-- The joint adversary and encryption coins behind the leaky experiment. -/
private noncomputable def leakMu {R : Type*} (B : PubCPAAdversary Bool Unit (Option Bool) R)
    (n : ℕ) : PMF (R × Fin (2 ^ n)) :=
  B.coins.bind fun r => (leakCoins n).map fun x => (r, x)

/-- The outcome of the leaky experiment with challenge bit `b`, as a function of joint coins. -/
private def leakOutcome {R : Type*} (B : PubCPAAdversary Bool Unit (Option Bool) R) (n : ℕ)
    (b : Bool) : R × Fin (2 ^ n) → Bool :=
  fun ω => B.guess () (leakEnc n () (pick (B.choose () ω.1) b) ω.2) ω.1

/-- The bad event: the uniform coin draw equals `0`, so the challenge bit leaks. -/
private def leakBad {R : Type*} (n : ℕ) : R × Fin (2 ^ n) → Bool :=
  fun ω => decide (ω.2 = 0)

/-- The leaky experiment is the joint-coins map of the outcome function. -/
private theorem pubCpaExp_leaky {R : Type*} (B : PubCPAAdversary Bool Unit (Option Bool) R)
    (n : ℕ) (b : Bool) :
    pubCpaExp (leaky n) B b = (leakMu B n).map (leakOutcome B n b) := by
  simp only [pubCpaExp, leaky, leakMu, PMF.pure_bind, PMF.map_bind, PMF.map_comp]
  unfold leakOutcome
  congr 1

/-- Off the bad event, both challenge experiments output the guess on no leak. -/
private theorem leakOutcome_agree {R : Type*} (B : PubCPAAdversary Bool Unit (Option Bool) R)
    (n : ℕ) (ω : R × Fin (2 ^ n)) (hω : leakBad n ω = false) :
    leakOutcome B n true ω = leakOutcome B n false ω := by
  obtain ⟨r, x⟩ := ω
  by_cases hx : x = 0
  · simp [leakBad, hx] at hω
  · simp only [leakOutcome, leakEnc, ite_eq_right hx]

/-- The bad event has probability `2⁻ⁿ`: one of the `2 ^ n` uniform draws equals `0`. -/
private theorem winProb_leakBad {R : Type*} (B : PubCPAAdversary Bool Unit (Option Bool) R)
    (n : ℕ) : winProb ((leakMu B n).map (leakBad n)) = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  have hmap : (leakMu B n).map (leakBad n)
      = (uniformOfFintype (Fin (2 ^ n))).map fun x => decide (x = 0) := by
    simp only [leakMu, leakCoins, PMF.map_bind, PMF.map_comp]
    unfold leakBad
    have hconst : ∀ a : R, PMF.map
            ((fun ω : R × Fin (2 ^ n) => decide (ω.2 = 0)) ∘ fun x => (a, x))
            (uniformOfFintype (Fin (2 ^ n)))
          = (uniformOfFintype (Fin (2 ^ n))).map fun x => decide (x = 0) := by
      intro a
      congr 1
    simp only [hconst, PMF.bind_const]
  rw [hmap, winProb_map_uniform]
  have hcard : (Finset.univ.filter fun x : Fin (2 ^ n) => decide (x = 0) = true).card = 1 := by
    have hset : Finset.univ.filter (fun x : Fin (2 ^ n) => decide (x = 0) = true) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      simp
    rw [hset, Finset.card_singleton]
  rw [hcard, Fintype.card_fin]
  simp [one_div]

/-- Every adversary against the leaky scheme has advantage at most `2⁻ⁿ`, by the difference
lemma: the two challenge experiments agree unless the uniform coin draw equals `0`. -/
private theorem pubCpaAdvantage_leaky_le (n : ℕ) {R : Type*}
    (B : PubCPAAdversary Bool Unit (Option Bool) R) :
    pubCpaAdvantage (leaky n) B ≤ ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  rw [pubCpaAdvantage_eq, pubCpaExp_leaky, pubCpaExp_leaky]
  have hle := advantage_le_winProb_of_eq_of_not_bad (leakMu B n) (leakOutcome B n true)
    (leakOutcome B n false) (leakBad n) (leakOutcome_agree B n)
  rw [winProb_leakBad] at hle
  have hnn : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ)⁻¹ := by positivity
  linarith

/-- `2⁻ⁿ` is a negligible advantage, by superpolynomial decay of the geometric sequence. -/
private theorem negligibleAdv_two_pow_inv :
    NegligibleAdv fun n : ℕ => ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  apply NegligibleAdv.of_superpolynomialDecay
  intro k
  change Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k * ((2 ^ n : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0)
  have h1 : |(2 : ℝ)⁻¹| < 1 := by norm_num
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one k h1
  have hfun : (fun n : ℕ => (n : ℝ) ^ k * ((2 ^ n : ℕ) : ℝ)⁻¹)
      = fun n : ℕ => (n : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ n := by
    funext n
    congr 1
    push_cast
    rw [inv_pow]
  rw [hfun]
  exact hlim

/-- The bitwise family over the leaky scheme is CPA secure, by the `ℓ`-factor bound: word
lengths `ℓ n = n` are polynomially bounded, all single-bit families are admissible, and the
`ℓ n` loss against the negligible `2⁻ⁿ` bound stays negligible. -/
example : PubCPASecure (fun n => bitwiseScheme (leaky n) n) (fun _ => Unit) fun _ => True := by
  refine (pubCPASecure_bitwiseScheme_direct (R := fun _ => Unit) (Rnd := fun n => Fin (2 ^ n))
    (fun n => leaky n) (fun n => n) (fun n => leakEnc n) (fun n => leakCoins n)
    (fun n pk m => rfl) (fun _ => True) (fun _ => True)).2
    ⟨1, 0, fun n _ => by simp⟩ (fun _ _ => trivial) ?_
  intro B _
  exact negligibleAdv_two_pow_inv.mono fun n => pubCpaAdvantage_leaky_le n (B n)

/-- A witness adversary challenging with `(false, true)` and guessing the leaked bit. -/
private noncomputable def leakyWitness : PubCPAAdversary Bool Unit (Option Bool) Unit where
  coins := PMF.pure ()
  choose _ _ := (false, true)
  guess _ c _ := c.getD false

/-- At `n = 0` the uniform coin is constantly `0`, so the leak always fires. -/
private theorem uniformOfFintype_fin_one : uniformOfFintype (Fin 1) = PMF.pure 0 := by
  ext x
  rw [uniformOfFintype_apply, PMF.pure_apply]
  have hx : x = 0 := Fin.eq_zero x
  simp [hx]

/-- At `n = 0` the leak always fires, so the witness always guesses the challenge bit. -/
private theorem leakCoins_zero : leakCoins 0 = PMF.pure 0 := by
  show uniformOfFintype (Fin (2 ^ 0)) = PMF.pure 0
  exact uniformOfFintype_fin_one

private theorem pubCpaExp_leakyWitness (b : Bool) :
    pubCpaExp (leaky 0) leakyWitness b = PMF.pure b := by
  cases b <;> simp [pubCpaExp, leaky, leakyWitness, leakEnc, leakCoins_zero, PMF.pure_map]

private theorem pubCpaAdvantage_leakyWitness :
    pubCpaAdvantage (leaky 0) leakyWitness = 1 / 2 := by
  rw [pubCpaAdvantage_eq, pubCpaExp_leakyWitness, pubCpaExp_leakyWitness]
  simp [advantage]

/-- The leaky family has nonzero advantage: the witness distinguishes at `n = 0`. -/
example : pubCpaAdvantage (leaky 0) leakyWitness ≠ 0 := by
  rw [pubCpaAdvantage_leakyWitness]
  norm_num

/-! ### The asymptotic clause on a blind family (boundary check) -/

private noncomputable def blind : PKEScheme Bool Unit Unit Unit where
  gen := PMF.pure ((), ())
  enc _ _ := PMF.pure ()
  dec _ _ := none

private theorem pubCpaAdvantage_blind {R : Type*} (B : PubCPAAdversary Bool Unit Unit R) :
    pubCpaAdvantage blind B = 0 := by
  rw [pubCpaAdvantage_eq]
  have h : pubCpaExp blind B true = pubCpaExp blind B false := rfl
  rw [h, advantage_self, zero_div]

example : PubCPASecure (fun n => bitwiseScheme blind n) (fun _ => Unit) fun _ => True := by
  refine (pubCPASecure_bitwiseScheme_direct (R := fun _ => Unit) (Rnd := fun _ => Unit)
    (fun _ => blind) (fun n => n) (fun _ _ _ _ => ()) (fun _ => PMF.pure ())
    (fun _ _ _ => (PMF.pure_map (fun _ => ()) ()).symm) (fun _ => True) (fun _ => True)).2
    ⟨1, 0, fun n _ => by simp⟩ (fun _ _ => trivial) ?_
  intro B _
  exact negligibleAdv_zero.mono fun n => (pubCpaAdvantage_blind (B n)).le

end CSLibExtTest.ComputerScience.BitwiseEncryptionPubCPASecureBitwiseSchemeDirect

end

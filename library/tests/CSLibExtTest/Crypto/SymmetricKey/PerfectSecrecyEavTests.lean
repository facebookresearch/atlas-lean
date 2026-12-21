/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.PerfectSecrecyEav
import CSLibExt.Crypto.Protocols.PerfectSecrecy.GroupOneTimePad
import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-! # Regression tests for one-time semantic security -/

namespace Cslib.Crypto.FrameworkTests.PerfectSecrecyEav

open Cslib.Crypto.Framework Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability.PMF
open scoped ENNReal

/-! ## Randomized encryption and nonuniform keys

The key consists of a fair pad bit and a flag which is true with probability `1/4`. Encryption
outputs the XOR-masked message and a flag which is true only if the key flag and a fresh fair
bit are both true. For the first adversary coin, the guess is `true` if both ciphertext bits
are true (`1/16`); for the second coin, the messages are swapped and the guess is `true` when
just the ciphertext flag is false (`7/8`). Thus in each world the guess is `true` with probability
`(1/16 + 7/8)/2 = 15/32`, not necessarily a fair guess, whereas the winning probability is `1/2`.
-/

private noncomputable def bit : PMF Bool := uniformOfFintype Bool

private noncomputable def toyScheme : SymmEncScheme Bool (Bool × Bool) (Bool × Bool) where
  gen := bit.bind fun k => bit.bind fun u => bit.map fun v => (k, u && v)
  enc k m := bit.map fun s => (Bool.xor k.1 m, k.2 && s)
  dec k c := some (Bool.xor k.1 c.1)

private def toyMessages (r : Bool) : Bool × Bool := (r, !r)

private def toyGuess (r : Bool) (c : Bool × Bool) : Bool :=
  if r then !c.2 else c.1 && c.2

private noncomputable def toyAdversary : CPAAdversary Bool (Bool × Bool) Bool where
  coins := bit
  run r := OracleComp.done (toyMessages r, fun c => OracleComp.done (toyGuess r c))

private theorem toyMass (b g : Bool) :
    ((cpaExp toyScheme toyAdversary b) g).toReal = if g then 15 / 32 else 17 / 32 := by
  rw [cpaExp_eq_bind_map_of_run_eq_pure _ _ (m := toyMessages) (guess := toyGuess) (fun _ => rfl)]
  simp only [toyAdversary, toyScheme, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  cases b <;> cases g <;> simp [toyMessages, toyGuess, bit, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  all_goals
    simp (disch := simp [ENNReal.add_ne_top, ENNReal.mul_eq_top]) only
      [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num

example : winProb (bitGame (cpaExp toyScheme toyAdversary)) = 1 / 2 := by
  rw [winProb_bitGame, ← toReal_apply_false]
  have h := toReal_apply_false (cpaExp toyScheme toyAdversary true)
  rw [toyMass] at h ⊢
  simp only [Bool.false_eq_true, ite_false] at h ⊢
  linarith

/-! ## Fixed-length one-time pads -/

-- In the group of residues modulo three, only the key `1` maps message `1` to ciphertext `2`.
example :
    ((groupOTP (Multiplicative (ZMod 3))).ciphertextDist (Multiplicative.ofAdd 1))
      (Multiplicative.ofAdd 2) = 1 / 3 := by
  rw [groupOTP_ciphertextDist_eq_uniform, uniformOfFintype_apply, Fintype.card_multiplicative,
    ZMod.card]
  simp [one_div]

-- Of the four two-bit keys, only `10` maps message `01` to ciphertext `11`.
example : ((otp 2).ciphertextDist 1#2) 3#2 = 1 / 4 := by
  have e : BitVec 2 ≃ Fin (2 ^ 2) :=
    ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩
  rw [otp_ciphertextDist_eq_uniform, uniformOfFintype_apply, Fintype.card_congr e]
  simp [one_div]

example {G R : Type*} [Group G] [Fintype G] (A : CPAAdversary G G R) (hA : A.QueryBounded 0) :
    cpaAdvantage (SymmEncScheme.ofEncScheme (groupOTP G)) A = 0 := by
  refine cpaAdvantage_eq_zero_of_perfect_secrecy_of_queryBounded_zero _ _ (fun _ _ => True) hA
    (fun _ _ _ _ => trivial) ?_
  intro m₀ m₁
  rw [SymmEncScheme.ofEncScheme_ciphertextDist, SymmEncScheme.ofEncScheme_ciphertextDist,
    groupOTP_ciphertextDist_eq_uniform, groupOTP_ciphertextDist_eq_uniform]

example {R : Type*} {n : ℕ} (A : CPAAdversary (BitVec n) (BitVec n) R)
    (hA : A.QueryBounded 0) : cpaAdvantage (SymmEncScheme.ofEncScheme (otp n)) A = 0 := by
  refine cpaAdvantage_eq_zero_of_perfect_secrecy_of_queryBounded_zero _ _ (fun _ _ => True) hA
    (fun _ _ _ _ => trivial) ?_
  intro m₀ m₁
  rw [SymmEncScheme.ofEncScheme_ciphertextDist, SymmEncScheme.ofEncScheme_ciphertextDist,
    otp_ciphertextDist_eq_uniform, otp_ciphertextDist_eq_uniform]

/-! ## Variable-length OTP

For maximum length `L`, a key has `L` bits. A message (and its ciphertext) carries a length
`n ≤ L` and `n` bits. For a fixed `n`, each prefix has `2^(L - n)` extensions to a key; masking by
XOR permutes the prefixes. Equal-length pairs therefore have the same ciphertext law, even if
the choice of length varies between runs of the same adversary.
-/

private abbrev Bits (n : ℕ) := Fin n → Bool
private abbrev Message (L : ℕ) := Σ n : Fin (L + 1), Bits n.val

private def splitKey {L : ℕ} (n : Fin (L + 1)) : Bits L ≃ Bits n.val × Bits (L - n.val) :=
  let e : Fin n.val ⊕ Fin (L - n.val) ≃ Fin L :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ n.isLt)))
  ((e.arrowCongr (Equiv.refl Bool)).symm).trans (Equiv.sumArrowEquivProdArrow _ _ _)

private def xorBits {n : ℕ} (m : Bits n) : Bits n ≃ Bits n where
  toFun k i := Bool.xor (m i) (k i)
  invFun k i := Bool.xor (m i) (k i)
  left_inv k := by
    funext i
    change Bool.xor (m i) (Bool.xor (m i) (k i)) = k i
    cases m i <;> cases k i <;> rfl
  right_inv k := by
    funext i
    change Bool.xor (m i) (Bool.xor (m i) (k i)) = k i
    cases m i <;> cases k i <;> rfl

private def mask {L : ℕ} (k : Bits L) (m : Message L) : Message L :=
  ⟨m.1, xorBits m.2 (splitKey m.1 k).1⟩

private noncomputable def variableOTP (L : ℕ) : SymmEncScheme (Message L) (Bits L) (Message L) where
  gen := uniformOfFintype _
  enc k m := PMF.pure (mask k m)
  dec k c := some (mask k c)

private theorem uniformPrefix {L : ℕ} (n : Fin (L + 1)) :
    (uniformOfFintype (Bits L)).map (fun k => (splitKey n k).1) = uniformOfFintype (Bits n.val) := by
  calc
    _ = (uniformOfFintype (Bits n.val × Bits (L - n.val))).map Prod.fst := by
      rw [← uniformOfFintype_map_equiv (splitKey n), PMF.map_comp]
      rfl
    _ = _ := by
      rw [← uniformOfFintype_prod (Bits n.val) (Bits (L - n.val)), PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      have h (a : Bits n.val) :
          (uniformOfFintype (Bits (L - n.val))).map (fun _ => a) = PMF.pure a :=
        PMF.map_const _ _
      simp only [h, PMF.bind_pure]

private theorem variableLaw {L : ℕ} (n : Fin (L + 1)) (m : Bits n.val) :
    ((variableOTP L).gen.bind fun k => (variableOTP L).enc k ⟨n, m⟩) =
      (uniformOfFintype (Bits n.val)).map (Sigma.mk n) := by
  change (uniformOfFintype (Bits L)).map
    (fun k => (⟨n, xorBits m (splitKey n k).1⟩ : Message L)) = _
  rw [← uniformOfFintype_map_equiv (xorBits m), ← uniformPrefix n, PMF.map_comp, PMF.map_comp]
  rfl

private theorem sameTagMass {L : ℕ} (n : Fin (L + 1)) (m c : Bits n.val) :
    ((variableOTP L).gen.bind fun k => (variableOTP L).enc k ⟨n, m⟩) ⟨n, c⟩ =
      (Fintype.card (Bits n.val) : ℝ≥0∞)⁻¹ := by
  rw [variableLaw, PMF.map_apply, tsum_eq_single c]
  · simp
  · intro x hx
    simp [Ne.symm hx]

-- For L = 2, the empty prefix has four extensions, one-bit prefixes have two, and full keys one.
example : ((variableOTP 2).gen.bind fun k => (variableOTP 2).enc k ⟨0, fun _ => false⟩)
    ⟨0, fun _ => false⟩ = 1 := by
  rw [sameTagMass]
  simp

example : ((variableOTP 2).gen.bind fun k => (variableOTP 2).enc k ⟨1, fun _ => true⟩)
    ⟨1, fun _ => false⟩ = 1 / 2 := by
  rw [sameTagMass]
  simp [one_div]

example : ((variableOTP 2).gen.bind fun k => (variableOTP 2).enc k ⟨2, fun _ => true⟩)
    ⟨2, fun _ => false⟩ = 1 / 4 := by
  rw [sameTagMass]
  simp [one_div]

example {L : ℕ} {R : Type*} (A : CPAAdversary (Message L) (Message L) R)
    (hA : A.QueryBounded 0)
    (hLen : ∀ r ∈ A.coins.support, ∀ out,
      A.run r = OracleComp.done out → out.1.1.1 = out.1.2.1) :
    cpaAdvantage (variableOTP L) A = 0 := by
  refine cpaAdvantage_eq_zero_of_equal_admissible_ciphertext_laws_of_queryBounded_zero _ _
    (fun m₀ m₁ => m₀.1 = m₁.1) hA hLen ?_
  rintro ⟨n, m₀⟩ ⟨j, m₁⟩ h
  change n = j at h
  subst j
  rw [variableLaw, variableLaw]

-- Negative control: an empty message versus a one-bit message can be distinguished by the tag.
private def lengthPair : Message 2 × Message 2 := (⟨0, fun _ => false⟩, ⟨1, fun _ => false⟩)
private def lengthGuess (c : Message 2) : Bool := decide (c.1.val ≠ 0)
private noncomputable def lengthAdversary : CPAAdversary (Message 2) (Message 2) Unit where
  coins := PMF.pure ()
  run _ := OracleComp.done (lengthPair, fun c => OracleComp.done (lengthGuess c))

example (b : Bool) : cpaExp (variableOTP 2) lengthAdversary b = PMF.pure b := by
  rw [cpaExp_eq_bind_map_of_run_eq_pure _ _ (m := fun _ => lengthPair)
    (guess := fun _ => lengthGuess) (fun _ => rfl)]
  cases b <;> simp [lengthAdversary, lengthPair, lengthGuess, variableLaw, PMF.map_comp,
    Function.comp_def] <;> exact PMF.map_const _ _

end Cslib.Crypto.FrameworkTests.PerfectSecrecyEav

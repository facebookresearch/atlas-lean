/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage
import CSLibExt.Crypto.Framework.Averaging
import Mathlib.Tactic.Ring

/-!
# Predicting a hidden bit from a distinguishing test

For an arbitrary joint probability mass function of side information and a hidden bit, a
randomized test's signed acceptance gap (real bit versus an independent fair bit) transfers
exactly to the signed bias of a predictor. Conversely, testing a randomized predictor's agreement
with the supplied bit gives the same signed gap as its prediction bias.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
  (January 2023), §3.5: Lemma 3.5 (distinguisher to predictor) and the proof of Theorem 3.4
  (the agreement test and its acceptance probability on a fresh bit).
  https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf
* ATLAS, *Predicting a hidden bit from a distinguishing test*, Statement and Proof sketch
  (the two signed identities for a general joint law).
-/

@[expose] public section

namespace Cslib.Crypto.Framework

private theorem winProb_bind_fairCoin {A : Type*} (μ : PMF A) (bit : A → Bool)
    (G : A → Bool → PMF Bool) :
    winProb (μ.bind fun a => fairCoin.bind (G a)) =
      (winProb (μ.bind fun a => G a (bit a)) + winProb (μ.bind fun a => G a (!(bit a)))) / 2 := by
  -- Reindex the fair draw at each input so the two branches try the bit and its complement.
  have hcoin (b : Bool) : twoPoint (!b) b = fairCoin := by
    rw [twoPoint, fairCoin]
    exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _
      (show Function.Bijective (pick (!b, b)) from by cases b <;> decide))
  have h (a : A) : fairCoin.bind (G a) =
      fairCoin.bind (fun c => G a (pick (!(bit a), bit a) c)) := by
    calc
      _ = (twoPoint (!(bit a)) (bit a)).bind (G a) := by rw [hcoin]
      _ = _ := by rw [twoPoint, PMF.bind_map]; rfl
  calc
    _ = winProb (μ.bind fun a => fairCoin.bind fun c => G a (pick (!(bit a), bit a) c)) :=
      congrArg (fun F => winProb (μ.bind F)) (funext h)
    _ = _ := by
      rw [PMF.bind_comm, ← hcoin false, winProb_twoPoint_bind]
      simp only [Bool.not_false, pick_true, pick_false]

private theorem winProb_map_not (G : PMF Bool) : winProb (G.map (!·)) = 1 - winProb G := by
  rw [← toReal_apply_false G, winProb, PMF.map_apply, tsum_eq_single false]
  · simp
  · intro b hb
    cases b <;> simp_all

/-- **Predicting a hidden bit from a distinguishing test.** Draw `(z, b)` from any joint `PMF`
with side information in `Z` and hidden bit `b`. The bit need not be fair or independent of `z`.

* For each randomized Boolean test `D`, the predictor draws a fair bit `r` independently of
  `(z, b)`, runs `D z r`, and outputs `r` on acceptance and `!r` on rejection. Its success
  probability minus `1/2` equals the acceptance probability of `D` on `(z, b)` minus its
  acceptance probability on `(z, r)` with an independent fair bit.
* For each randomized predictor `P`, the test that samples `P z` and accepts iff the sample
  equals the supplied bit has signed acceptance gap (real bit minus independent fair bit) equal
  to the success probability of `P` minus `1/2`.

Both identities are in `ℝ` and include negative gaps. Taking absolute values gives the stated
corresponding equalities between `guessAdvantage` and `advantage`.

Source: Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
§3.5, Lemma 3.5 and the proof of Theorem 3.4, in the signed, randomized-test form of the ATLAS
page *Predicting a hidden bit from a distinguishing test*. -/
theorem hidden_bit_signed_gap_eq_prediction_bias {Z : Type*} (joint : PMF (Z × Bool)) :
    (∀ D : Z → Bool → PMF Bool,
      let real := joint.bind fun zb => D zb.1 zb.2
      let fresh := joint.bind fun zb => fairCoin.bind (D zb.1)
      let wins := joint.bind fun zb => fairCoin.bind fun r =>
        (D zb.1 r).map fun a => (if a then r else !r) == zb.2
      winProb wins - 1 / 2 = winProb real - winProb fresh ∧
        guessAdvantage wins = advantage real fresh) ∧
    (∀ P : Z → PMF Bool,
      let agree := fun z b => (P z).map (· == b)
      let real := joint.bind fun zb => agree zb.1 zb.2
      let fresh := joint.bind fun zb => fairCoin.bind (agree zb.1)
      winProb real - winProb fresh = winProb real - 1 / 2 ∧
        advantage real fresh = guessAdvantage real) := by
  constructor
  · intro D real fresh wins
    have keep (b : Bool) : (fun a : Bool => (if a then b else !b) == b) = id := by
      funext a
      cases a <;> cases b <;> rfl
    have flip (b : Bool) : (fun a : Bool => (if a then !b else !(!b)) == b) = (!·) := by
      funext a
      cases a <;> cases b <;> rfl
    have hs : winProb wins - 1 / 2 = winProb real - winProb fresh := by
      dsimp only [wins, real, fresh]
      rw [winProb_bind_fairCoin joint Prod.snd, winProb_bind_fairCoin joint Prod.snd]
      simp only [keep, flip, PMF.map_id, ← PMF.map_bind, winProb_map_not]
      ring
    exact ⟨hs, congrArg abs hs⟩
  · intro P agree real fresh
    have opposite (b : Bool) : (fun a : Bool => a == !b) = (!·) ∘ (· == b) := by
      funext a
      cases a <;> cases b <;> rfl
    have hf : winProb fresh = 1 / 2 := by
      dsimp only [fresh, agree]
      rw [winProb_bind_fairCoin joint Prod.snd]
      simp only [opposite, ← PMF.map_comp, ← PMF.map_bind, winProb_map_not]
      ring
    have hs : winProb real - winProb fresh = winProb real - 1 / 2 := by rw [hf]
    exact ⟨hs, congrArg abs hs⟩

end Cslib.Crypto.Framework

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.CarterWegmanDUFReduction
public import CSLibExtTest.Crypto.SymmetricKey.CarterWegmanSecurityTests
public import Mathlib.Data.ZMod.Defs

/-!
# Tests for the Carter–Wegman MAC bound with the difference adversary `B_H`

* **The output of `B_H`.** On a transcript whose forgery shares its randomizer with several
  answered queries, `dufTriple` skips the query of the forged message, takes the first query of
  another message, lists that message first and outputs its value minus the forged value. Without
  an answered query at the forgery's randomizer it outputs the default triple.
* **`B_H` turns Remark 7.5's forgery into a difference.** Against the one-block polynomial hash
  `k + m` over `ZMod 3`, `B_H` built from Remark 7.5's forger always outputs `(0, 1, -1)`, and
  `H(k, 0) - H(k, 1) = -1` for every key, so it wins with probability `1`. The forger also wins
  with probability `1`, so the difference term of the bound is the whole forgery probability here.
* **A bound for a hash that is not a statistical DUF.** For a forger that makes no query, `B_H`
  always outputs its default triple `(0, 1, 0)`, which never wins against `k + m`. So against a
  truly random function the forger wins with probability at most `1 / 3`, although `k + m` is not
  a `1 / 2`-DUF.
* **The two forms of Definition 7.5.** Every key-blind adversary wins with probability at most
  `1 / 5` against the linear hash `k m` over `ZMod 5`, a `1 / 5`-DUF; some key-blind adversary
  wins with probability more than `1 / 2` against `k + m`.
* **The statistical bound follows.** With `ε = 1 / 5`, the bound of Games 1 and 2 with `B_H` gives
  the bound `13 / 20` for one-query forgers against the linear hash and randomizers in `Bool`.
* **The query bound and the uniform-coin hypothesis are needed.** With the query budget `0`, the
  bounds fail for Remark 7.6's two-query collision forger, which wins with probability `3 / 5`,
  while `B_H` wins with probability at most `1 / 5`. A forger whose point-mass coins select a
  strong forgery against the identically zero keyed function wins with probability `1`, above
  `3 / 10 + 1 / 5 + 1 / 4 + 1 / 5`.
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman.DUFReductionTests

open Cslib.Crypto.Framework Cslib.Crypto.CarterWegman
open Cslib.Crypto.UniversalHashing (differenceGame)
open Cslib.Crypto.PRF (prfAdvantage)
open Cslib.Probability.PMF (uniformOfFintype)

/-- The default triple `(0, 1, 0)` for messages and digests in `ZMod 5`. -/
def d5 : {p : ZMod 5 × ZMod 5 // p.1 ≠ p.2} × ZMod 5 := (⟨(0, 1), by decide⟩, 0)

/-- The default triple `(0, 1, 0)` for messages and digests in `ZMod 3`. -/
def d3 : {p : ZMod 3 × ZMod 3 // p.1 ≠ p.2} × ZMod 3 := (⟨(0, 1), by decide⟩, 0)

/-- A forger that makes no tagging query and outputs the message `1` with the tag `(true, 0)`. -/
noncomputable def silentForger : MACForger (ZMod 3) (Bool × ZMod 3) Unit where
  coins := uniformOfFintype Unit
  forge _ := .pure (1, (true, 0))

/-- `B_H` built from Remark 7.5's forger always outputs `(0, 1, -1)`. -/
private theorem dufReduction_shiftForger :
    dufReduction (PRFTests.shiftForger Bool) d3 = PMF.pure (⟨(0, 1), by decide⟩, -1) := by
  have hout : ∀ y : Bool × ZMod 3,
      dufTriple d3 ((1 : ZMod 3), (y.1, y.2 + 1)) [((0 : ZMod 3), y)] =
        (⟨(0, 1), by decide⟩, -1) := by
    decide
  simp only [dufReduction, PRFTests.shiftForger, OracleComp.evalLog_liftBind,
    OracleComp.evalLog_pure, PMF.pure_map, PMF.map_bind, hout, PMF.bind_const]

/-- `B_H` built from a query-free forger outputs its default triple. -/
private theorem dufReduction_silentForger : dufReduction silentForger d3 = PMF.pure d3 := by
  simp only [dufReduction, silentForger, OracleComp.evalLog_pure, PMF.pure_map, PMF.bind_const]
  rfl

/-- The difference experiment with a point-mass adversary, for the one-block polynomial hash. -/
private theorem winProb_differenceGame_shiftHash_pure
    (p : {p : ZMod 3 × ZMod 3 // p.1 ≠ p.2}) (δ : ZMod 3) :
    winProb (differenceGame PRFTests.shiftHash (PMF.pure (p, δ))) =
      ((Finset.univ.filter fun k =>
        PRFTests.shiftHash k p.1.1 - PRFTests.shiftHash k p.1.2 = δ).card : ℝ) / 3 := by
  classical
  have h := Cslib.Crypto.UniversalHashing.winProb_differenceGame_map PRFTests.shiftHash
    (PMF.pure ()) (fun _ => (p, δ))
  simp only [PMF.pure_map, tsum_fintype, Fintype.sum_unique, PMF.pure_apply_self,
    ENNReal.toReal_one, one_mul, ZMod.card, Nat.cast_ofNat] at h
  rw [h]

/-- **The output of `B_H` on a transcript.** The forgery `(2, (true, 3))` shares its randomizer
with the answered queries of `2`, `1` and `3`. The query of the forged message `2` is skipped,
and the first other one, `1` answered with `(true, 0)`, gives the triple `(1, 2, 0 - 3)`. -/
theorem dufTriple_skip_match :
    dufTriple d5 ((2 : ZMod 5), (true, (3 : ZMod 5)))
        [(0, (false, 1)), (2, (true, 4)), (1, (true, 0)), (3, (true, 4))] =
      (⟨(1, 2), by decide⟩, 0 - 3) := by
  rfl

/-- **The default output of `B_H`.** Without an answered query at the forgery's randomizer,
`B_H` outputs the default triple. -/
theorem dufTriple_default :
    dufTriple d5 ((2 : ZMod 5), (true, (3 : ZMod 5))) [(0, (false, 1)), (2, (false, 3))] =
      d5 := by
  rfl

/-- **`B_H` turns Remark 7.5's forgery into a difference.** Built from Remark 7.5's forger, which
asks for the tag `(r, v)` of `0` and outputs `(1, (r, v + 1))`, `B_H` outputs `(0, 1, -1)`; it wins
the difference experiment against the one-block polynomial hash with probability `1`. -/
theorem winProb_differenceGame_dufReduction_shiftForger :
    winProb (differenceGame PRFTests.shiftHash
      (dufReduction (PRFTests.shiftForger Bool) d3)) = 1 := by
  rw [dufReduction_shiftForger, winProb_differenceGame_shiftHash_pure]
  rw [Finset.filter_true_of_mem fun k _ => by simp [PRFTests.shiftHash]]
  simp

/-- The forger `silentForger` makes no tagging query. -/
theorem queryBounded_silentForger : silentForger.QueryBounded 0 := by
  intro r
  exact FreeM.isQueryBounded_pure 0 _

/-- **`B_H` of a query-free forger.** `B_H` built from `silentForger` always outputs its default
triple `(0, 1, 0)`, and `H(k, 0) - H(k, 1) = -1 ≠ 0` for the one-block polynomial hash, so it never
wins the difference experiment. -/
theorem winProb_differenceGame_dufReduction_silentForger :
    winProb (differenceGame PRFTests.shiftHash (dufReduction silentForger d3)) = 0 := by
  rw [dufReduction_silentForger]
  unfold d3
  rw [winProb_differenceGame_shiftHash_pure]
  rw [Finset.filter_false_of_mem fun k _ => by simp [PRFTests.shiftHash]]
  simp

/-- **A bound for a hash that is not a statistical DUF.** Against the Carter–Wegman MAC with the
one-block polynomial hash and a truly random function, `silentForger` forges with probability at
most `0 + 0 + 1 / 3`, by the bound of Games 1 and 2 with `B_H`. -/
theorem winProb_macStrongGame_randomFunction_silentForger_le :
    winProb (macStrongGame (carterWegman PRFTests.shiftHash fun f : Bool → ZMod 3 => f)
      silentForger) ≤ 1 / 3 := by
  have h := winProb_macStrongGame_carterWegman_randomFunction_le_differenceGame
    PRFTests.shiftHash 0 silentForger queryBounded_silentForger d3
  rw [winProb_differenceGame_dufReduction_silentForger, ZMod.card] at h
  norm_num at h
  exact h

/-- **The adversary form of Definition 7.5 for the linear hash.** Every key-blind adversary wins
the difference experiment against `k m` over `ZMod 5` with probability at most `1 / 5`. -/
theorem winProb_differenceGame_linHash_le
    (μ : PMF ({p : ZMod 5 × ZMod 5 // p.1 ≠ p.2} × ZMod 5)) :
    winProb (differenceGame SecurityTests.linHash μ) ≤ 1 / 5 := by
  exact ((isDifferenceUnpredictable_iff_forall_winProb_differenceGame_le SecurityTests.linHash
    (1 / 5)).mp SecurityTests.isDifferenceUnpredictable_linHash).2 μ

/-- **The adversary form of Definition 7.5 fails for the one-block polynomial hash.** Not every
key-blind adversary wins the difference experiment against `k + m` over `ZMod 3` with probability
at most `1 / 2`. -/
theorem not_forall_winProb_differenceGame_shiftHash_le :
    ¬ ∀ μ : PMF ({p : ZMod 3 × ZMod 3 // p.1 ≠ p.2} × ZMod 3),
      winProb (differenceGame PRFTests.shiftHash μ) ≤ 1 / 2 := by
  intro h
  exact SecurityTests.not_isDifferenceUnpredictable_shiftHash
    ((isDifferenceUnpredictable_iff_forall_winProb_differenceGame_le PRFTests.shiftHash
      (1 / 2)).mpr ⟨by norm_num, h⟩)

/-- **Games 1 and 2 with `B_H` for one query.** With the linear hash and randomizers in `Bool`,
every forger with at most one tagging query wins against a truly random function with probability
at most `DUFadv[B_H, H] + 1 / 4 + 1 / 5`. -/
theorem winProb_macStrongGame_randomFunction_le_differenceGame_of_queryBounded_one {S : Type*}
    (A : MACForger (ZMod 5) (Bool × ZMod 5) S) (hA : A.QueryBounded 1) :
    winProb (macStrongGame (carterWegman SecurityTests.linHash fun f : Bool → ZMod 5 => f) A) ≤
      winProb (differenceGame SecurityTests.linHash (dufReduction A d5)) + 1 / 4 + 1 / 5 := by
  have h := winProb_macStrongGame_carterWegman_randomFunction_le_differenceGame
    SecurityTests.linHash 1 A hA d5
  rw [Fintype.card_bool, ZMod.card 5] at h
  norm_num at h
  linarith

/-- **The statistical bound follows.** With the adversary form of Definition 7.5 for the linear
hash, the bound of Games 1 and 2 with `B_H` gives `13 / 20` for every forger with at most one
tagging query against a truly random function, with randomizers in `Bool`. -/
theorem winProb_macStrongGame_randomFunction_le_of_queryBounded_one {S : Type*}
    (A : MACForger (ZMod 5) (Bool × ZMod 5) S) (hA : A.QueryBounded 1) :
    winProb (macStrongGame (carterWegman SecurityTests.linHash fun f : Bool → ZMod 5 => f) A) ≤
      13 / 20 := by
  linarith [winProb_macStrongGame_randomFunction_le_differenceGame_of_queryBounded_one A hA,
    winProb_differenceGame_linHash_le (dufReduction A d5)]

/-- **(7.24) with `B_H` for one query.** With the linear hash and randomizers in `Bool`, every
forger with uniform coins and at most one tagging query wins against the Carter–Wegman MAC built
from any keyed function `F` with probability at most `PRFadv[B_F, F] + DUFadv[B_H, H] + 1 / 4 +
1 / 5`. -/
theorem winProb_macStrongGame_le_differenceGame_of_queryBounded_one {KF S : Type*} [Fintype KF]
    [Nonempty KF] [Fintype S] [Nonempty S] (F : KF → Bool → ZMod 5)
    (A : MACForger (ZMod 5) (Bool × ZMod 5) S) (hcoins : A.coins = uniformOfFintype S)
    (hA : A.QueryBounded 1) :
    winProb (macStrongGame (carterWegman SecurityTests.linHash F) A) ≤
      prfAdvantage F (prfReduction SecurityTests.linHash 1 A.forge) +
        winProb (differenceGame SecurityTests.linHash (dufReduction A d5)) + 1 / 4 + 1 / 5 := by
  have h := winProb_macStrongGame_carterWegman_le_differenceGame SecurityTests.linHash F 1 A
    hcoins hA d5
  rw [Fintype.card_bool, ZMod.card 5] at h
  norm_num at h
  linarith

/-- **The query bound of Games 1 and 2 is needed.** With the query budget `0`, the bound fails for
Remark 7.6's collision forger, which makes two queries and wins with probability `3 / 5` against a
truly random function, while its `B_H` wins with probability at most `1 / 5`. -/
theorem not_winProb_macStrongGame_randomFunction_collForger_le_differenceGame :
    ¬ winProb (macStrongGame (carterWegman SecurityTests.linHash fun f : Bool → ZMod 5 => f)
        SecurityTests.collForger) ≤
      winProb (differenceGame SecurityTests.linHash
          (dufReduction SecurityTests.collForger d5)) +
        ((0 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Bool) + 1 / Fintype.card (ZMod 5) := by
  intro h
  rw [SecurityTests.winProb_macStrongGame_randomFunction_collForger, Fintype.card_bool,
    ZMod.card 5] at h
  have h2 := winProb_differenceGame_linHash_le (dufReduction SecurityTests.collForger d5)
  norm_num at h
  linarith

/-- **The query bound of (7.24) is needed.** With a truly random function as the keyed function and
the query budget `0`, the bound fails for the collision forger. -/
theorem not_winProb_macStrongGame_collForger_le_differenceGame :
    ¬ winProb (macStrongGame (carterWegman SecurityTests.linHash fun f : Bool → ZMod 5 => f)
        SecurityTests.collForger) ≤
      prfAdvantage (fun f : Bool → ZMod 5 => f)
          (prfReduction SecurityTests.linHash 0 SecurityTests.collForger.forge) +
        winProb (differenceGame SecurityTests.linHash
          (dufReduction SecurityTests.collForger d5)) +
        ((0 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Bool) + 1 / Fintype.card (ZMod 5) := by
  intro h
  rw [SecurityTests.winProb_macStrongGame_randomFunction_collForger,
    SecurityTests.prfAdvantage_randomFunction, Fintype.card_bool, ZMod.card 5] at h
  have h2 := winProb_differenceGame_linHash_le (dufReduction SecurityTests.collForger d5)
  norm_num at h
  linarith

/-- **The uniform-coin hypothesis of (7.24) is needed.** The biased forger, whose point-mass coins
select a strong forgery against the identically zero keyed function, wins with probability `1`,
while its PRF adversary has advantage `3 / 10` and its `B_H` wins with probability at most
`1 / 5`: `3 / 10 + 1 / 5 + 1 / 4 + 1 / 5 < 1`. -/
theorem not_winProb_macStrongGame_zeroF_biasedForger_le_differenceGame :
    ¬ winProb (macStrongGame (carterWegman SecurityTests.linHash SecurityTests.zeroF)
        SecurityTests.biasedForger) ≤
      prfAdvantage SecurityTests.zeroF
          (prfReduction SecurityTests.linHash 1 SecurityTests.biasedForger.forge) +
        winProb (differenceGame SecurityTests.linHash
          (dufReduction SecurityTests.biasedForger d5)) +
        ((1 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Bool) + 1 / Fintype.card (ZMod 5) := by
  intro h
  have hAdv : prfAdvantage SecurityTests.zeroF
      (prfReduction SecurityTests.linHash 1 SecurityTests.biasedForger.forge) = 3 / 10 :=
    SecurityTests.prfAdvantage_zeroF_prfReduction_mixedForge
  rw [SecurityTests.winProb_macStrongGame_zeroF_biasedForger, hAdv, Fintype.card_bool,
    ZMod.card 5] at h
  have h2 := winProb_differenceGame_linHash_le (dufReduction SecurityTests.biasedForger d5)
  norm_num at h
  linarith

end Cslib.Crypto.CarterWegman.DUFReductionTests

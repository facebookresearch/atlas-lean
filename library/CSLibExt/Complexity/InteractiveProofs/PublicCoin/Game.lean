/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.GoldwasserSipserDefs
public import CSLibExt.Complexity.InteractiveProofs.TQBFProtocol

/-!
# Public-coin games as interactive-proof games

For a fixed coin string, the public-coin interactive-proof game `PubIPGame` is the shared
interactive-proof game `Cslib.Complexity.Classes.IPGame` with a verifier that reads only the coins
revealed so far and a prover that is handed the revealed coins along with the transcript. In round
$j$ (counted from $0$, so that the transcript has length $2j$) the revealed coins are the first
$(j + 1) k$ coins, $k$ being the number of fresh coins per round.

* `pubIPGame_eq_IPGame`: the two games agree.
* `runT_reveal_congr`: the transcript of the first $i$ rounds depends only on the first $i k$
  coins.
-/

@[expose] public section

namespace Cslib.Complexity.InteractiveProofs.PublicCoin

open Cslib.Complexity.Classes MetaMathlibExt.Complexity.KeyTheorems.GoldwasserSipser
open Cslib.Complexity.TQBFProtocol

/-- **Revealing verifier.** For a number $k$ of coins per round and a verifier message function
$V$, the message function $(x, \rho, t) \mapsto V(x, \rho_{< (\lfloor |t| / 2 \rfloor + 1) k}, t)$
that reads only the first $(\lfloor |t| / 2 \rfloor + 1) k$ coins. -/
def revealMsg (chunk : ℕ) (Vmsg : List Bool × List Bool × List (List Bool) → List Bool) :
    List Bool × List Bool × List (List Bool) → List Bool :=
  fun inp => Vmsg (inp.1, inp.2.1.take ((inp.2.2.length / 2 + 1) * chunk), inp.2.2)

/-- **Revealing prover.** For a number $k$ of coins per round, a public-coin prover $P$ and a
coin string $\rho$, the prover $t \mapsto P(\rho_{< (\lfloor |t| / 2 \rfloor + 1) k}, t)$ of the
interactive-proof game. -/
def revealProver (chunk : ℕ) (P : List Bool × List (List Bool) → List Bool) (coins : List Bool) :
    List (List Bool) → List Bool :=
  fun t => P (coins.take ((t.length / 2 + 1) * chunk), t)

/-- **Public-coin games are interactive-proof games.** For a coin string $\rho$, the public-coin
game with $r$ remaining rounds out of $T$ from a transcript $t$ with $|t| + 2 r = 2 T$ has the
outcome of the interactive-proof game with the same cap, the revealing verifier, the same
decision, the revealing prover for $\rho$, $r$ rounds and transcript $t$. -/
theorem pubIPGame_eq_IPGame (cap chunk : ℕ)
    (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (Vdec : List Bool × List Bool × List (List Bool) → Bool)
    (P : List Bool × List (List Bool) → List Bool) (x coins : List Bool) (T : ℕ) :
    ∀ (rounds : ℕ) (t : List (List Bool)), t.length + 2 * rounds = 2 * T →
      PubIPGame cap chunk Vmsg Vdec P x coins rounds T t =
        IPGame cap (revealMsg chunk Vmsg) Vdec (revealProver chunk P coins) x coins rounds t
  | 0, _, _ => rfl
  | k + 1, t, ht => by
    have h1 : T - (k + 1) + 1 = t.length / 2 + 1 := by omega
    have h2 : (t.length + 1) / 2 = t.length / 2 := by omega
    have hP : PubIPGame cap chunk Vmsg Vdec P x coins (k + 1) T t =
        if (Vmsg (x, coins.take ((T - (k + 1) + 1) * chunk), t)).length ≤ cap ∧
            (P (coins.take ((T - (k + 1) + 1) * chunk),
              t ++ [Vmsg (x, coins.take ((T - (k + 1) + 1) * chunk), t)])).length ≤ cap then
          PubIPGame cap chunk Vmsg Vdec P x coins k T
            (t ++ [Vmsg (x, coins.take ((T - (k + 1) + 1) * chunk), t),
              P (coins.take ((T - (k + 1) + 1) * chunk),
                t ++ [Vmsg (x, coins.take ((T - (k + 1) + 1) * chunk), t)])])
        else false := rfl
    have hI : IPGame cap (revealMsg chunk Vmsg) Vdec (revealProver chunk P coins) x coins
        (k + 1) t =
        if (revealMsg chunk Vmsg (x, coins, t)).length ≤ cap ∧
            (revealProver chunk P coins (t ++ [revealMsg chunk Vmsg (x, coins, t)])).length ≤ cap
        then
          IPGame cap (revealMsg chunk Vmsg) Vdec (revealProver chunk P coins) x coins k
            (t ++ [revealMsg chunk Vmsg (x, coins, t),
              revealProver chunk P coins (t ++ [revealMsg chunk Vmsg (x, coins, t)])])
        else false := rfl
    have hm : revealMsg chunk Vmsg (x, coins, t) =
        Vmsg (x, coins.take ((T - (k + 1) + 1) * chunk), t) := by
      simp only [revealMsg, h1]
    have hr : ∀ m', revealProver chunk P coins (t ++ [m']) =
        P (coins.take ((T - (k + 1) + 1) * chunk), t ++ [m']) := by
      intro m'
      simp only [revealProver, List.length_append, List.length_singleton, h2, h1]
    rw [hP, hI, hm, hr]
    split_ifs
    all_goals first
      | rfl
      | (refine pubIPGame_eq_IPGame cap chunk Vmsg Vdec P x coins T k _ ?_
         simp only [List.length_append, List.length_cons, List.length_nil]
         omega)

/-- **Runs read only the revealed coins.** If two coin strings agree on their first $N$ coins,
then from a transcript $t$ of even length, $i$ further rounds with the revealing verifier and the
revealing provers of the two coin strings give the same transcript, provided
$(\lfloor |t| / 2 \rfloor + i) k \le N$. -/
theorem runT_reveal_congr (chunk : ℕ)
    (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (P : List Bool × List (List Bool) → List Bool) (x : List Bool) {N : ℕ}
    {coins coins' : List Bool} (hc : coins.take N = coins'.take N) :
    ∀ (i : ℕ) (t : List (List Bool)), t.length % 2 = 0 → (t.length / 2 + i) * chunk ≤ N →
      runT (revealMsg chunk Vmsg) (revealProver chunk P coins) x coins i t =
        runT (revealMsg chunk Vmsg) (revealProver chunk P coins') x coins' i t
  | 0, _, _, _ => rfl
  | i + 1, t, he, hle => by
    have htake : coins.take ((t.length / 2 + 1) * chunk) =
        coins'.take ((t.length / 2 + 1) * chunk) := by
      have hM : (t.length / 2 + 1) * chunk ≤ N :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) hle
      rw [← Nat.min_eq_left hM, ← List.take_take, hc, List.take_take]
    have h2 : (t.length + 1) / 2 = t.length / 2 := by omega
    have hmsg : revealMsg chunk Vmsg (x, coins, t) = revealMsg chunk Vmsg (x, coins', t) := by
      simp only [revealMsg, htake]
    have hrep : ∀ m, revealProver chunk P coins (t ++ [m]) =
        revealProver chunk P coins' (t ++ [m]) := by
      intro m
      simp only [revealProver, List.length_append, List.length_singleton, h2, htake]
    change runT (revealMsg chunk Vmsg) (revealProver chunk P coins) x coins i
        (t ++ [revealMsg chunk Vmsg (x, coins, t),
          revealProver chunk P coins (t ++ [revealMsg chunk Vmsg (x, coins, t)])]) =
      runT (revealMsg chunk Vmsg) (revealProver chunk P coins') x coins' i
        (t ++ [revealMsg chunk Vmsg (x, coins', t),
          revealProver chunk P coins' (t ++ [revealMsg chunk Vmsg (x, coins', t)])])
    rw [hmsg, hrep]
    refine runT_reveal_congr chunk Vmsg P x hc i _ ?_ ?_
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · refine le_trans (le_of_eq ?_) hle
      congr 1
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

end Cslib.Complexity.InteractiveProofs.PublicCoin

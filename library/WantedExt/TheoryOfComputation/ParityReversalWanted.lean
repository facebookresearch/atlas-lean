/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Games.ParityHistory
public import CSLibExt.Foundations.Data.OmegaSequence.MinParity

/-!
# Priority reversal in parity games

The target compares min-parity on the original game with max-parity on the same arena
with reversed priorities.
-/

public section

namespace Cslib.Games.ParityGame

/-- **Min-parity and max-parity games have the same winners after reversing priorities.**
Let $G$ be a parity game with all priorities at most $d$, and let $D$ be an even natural
number with $d \le D$. Keep the owners and moves and replace each priority $k$ by $D-k$.
Even wins a play under the least recurring priority rule before reversal if and only if
Even wins it under the greatest recurring priority rule afterwards. For each player and
starting position, the winning strategies are the same under both rules, whether strategies
may depend on the full history or are restricted to positional choices. Each player's
winning region is unchanged for each of these two strategy classes.

Source: M. Jurdziński, *Small progress measures for solving parity games*, STACS 2000,
Section 2 (min-parity convention) (not read; unverified). -/
theorem_wanted priority_reversal {V : Type*} (G : ParityGame V) {d D : ℕ}
    (hb : ∀ v, G.priority v ≤ d) (hdD : d ≤ D) (hD : Even D) :
    let G' := { G with priority := fun v => D - G.priority v }
    let minWin (p : Player) (π : ωSequence V) :=
      ∃ n : ℕ, (if p = .even then Even n else Odd n) ∧ IsLeast (π.map G.priority).infOcc n
    (∀ π, G.IsPlay π → (minWin .even π ↔ G'.WonBy .even π)) ∧
    ∀ p : Player,
      (∀ (σ : List V → G.PositionalStrategy p) (v : V),
        WinsFromWithHistory σ (minWin p) v ↔ WinsFromWithHistory σ (G'.WonBy p) v) ∧
      (∀ (σ : G.PositionalStrategy p) (v : V),
        WinsFromWithHistory (fun _ => σ) (minWin p) v ↔
          WinsFrom (G := G') (p := p) ⟨σ.next, σ.legal⟩ v) ∧
      {v | ∃ σ : List V → G.PositionalStrategy p, WinsFromWithHistory σ (minWin p) v} =
        {v | ∃ σ : List V → G.PositionalStrategy p, WinsFromWithHistory σ (G'.WonBy p) v} ∧
      {v | ∃ σ : G.PositionalStrategy p, WinsFromWithHistory (fun _ => σ) (minWin p) v} =
        G'.WinningRegion p

end Cslib.Games.ParityGame

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Games.StrategyImprovement
public import CSLibExt.Computability.OneTapeMachine

/-!
# Strategy improvement for finite parity games

We follow Chapter 2 of *Games on Graphs* (Cambridge University Press, 2026), numbered as in
arXiv:2305.10546v2 (2025). Positions are numbered by `Fin n`. Each edge has its source's
priority, so a vertex where Eve stops contributes no count. The coordinate bound `d` is
exclusive and includes a slot for priority zero, unused for the book's positive priorities.
Optimality here means winning on the whole winning region, as in Lemma 2.7, not maximizing
finite scores at losing vertices.

The chapter credits the first discrete algorithm to Vöge and Jurdziński, the variant in §2.3
to Björklund, Sandberg and Vorobyov, and exponential lower bounds for various switching
policies to Friedmann. The bound below is an upper bound for one algorithm.

## References

* [J. Fearnley and N. Fijalkow, *Parity Games*, in N. Fijalkow (ed.), *Games on Graphs*
  (§2.3, pp. 68–73 and bibliographic references, p. 97)][fearnleyFijalkowParityGamesV2].
-/

public section

namespace Cslib.Games.ParityGame.StrategyImprovement

open CSLibExt.Computability.OneTapeMachine

/-- **Initialization.** In every finite parity game Adam wins on his attractor to Adam-only
cycles of odd maximum priority. On its complement the strategy that always stops is legal
and every consistent infinite play is won by Eve.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, Fact 2.3 and Algorithm 2.4)][fearnleyFijalkowParityGamesV2]. -/
public theorem_wanted initial_admissible :
    ∀ {n : ℕ} (G : ParityGame (Fin n)),
      (live G)ᶜ ⊆ G.WinningRegion .odd ∧ Admissible G (live G) (fun _ => none)

/-- **Values exist and are attained.** In a finite parity game with priorities below `d`,
every admissible positional stopping strategy on the remaining arena has an infimum table
against general Adam strategies. At every remaining vertex the infimum is realized by a
play; it is top exactly when there is no consistent stopped play from that vertex.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, p. 69 and Lemma 2.5)][fearnleyFijalkowParityGamesV2]. -/
public theorem_wanted exists_values :
    ∀ {n d : ℕ} (G : ParityGame (Fin n)) (σ : Fin n → Option (Fin n)),
      (∀ v, G.priority v < d) → Admissible G (live G) σ →
      ∃ μ : Fin n → Value d, Values G (live G) σ μ ∧
        ∀ v ∈ live G, μ v ∈ evaluations G (live G) σ d v ∧
          (μ v = ⊤ ↔ ∀ x ∈ evaluations G (live G) σ d v, x = ⊤)

/-- **Progress.** In a finite game with priorities below `d`, start with any admissible
strategy on the remaining arena and its value table. Switching simultaneously on a nonempty
set of improving edges, at most one per source, preserves admissibility. The resulting
values are no worse at every remaining vertex and strictly better at some remaining vertex.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, Algorithm 2.4 and Lemmas 2.4–2.6)][fearnleyFijalkowParityGamesV2]. -/
public theorem_wanted switch_progress :
    ∀ {n d : ℕ} (G : ParityGame (Fin n)) (σ σ' : Fin n → Option (Fin n)) (μ : Fin n → Value d),
      (∀ v, G.priority v < d) → Admissible G (live G) σ → Values G (live G) σ μ →
      Switch G (live G) σ μ σ' → Admissible G (live G) σ' ∧
        ∃ μ' : Fin n → Value d, Values G (live G) σ' μ' ∧
          (∀ v ∈ live G, μ v ≤ μ' v) ∧ ∃ v ∈ live G, μ v < μ' v

/-- **Optimality.** In a finite game with priorities below `d`, let an admissible strategy
on the remaining arena have no improving edge for its values. The remaining vertices of
top value are precisely Eve's winning region in the original game. The strategy extends,
by filling in the missing moves, to a positional strategy winning from exactly that region.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, Algorithm 2.4 and Lemmas 2.4–2.5, 2.7)][fearnleyFijalkowParityGamesV2]. -/
public theorem_wanted optimal_of_no_improving :
    ∀ {n d : ℕ} (G : ParityGame (Fin n)) (σ : Fin n → Option (Fin n)) (μ : Fin n → Value d),
      (∀ v, G.priority v < d) → Admissible G (live G) σ → Values G (live G) σ μ →
      (∀ u v, ¬ Improving G (live G) μ u v) →
      {v ∈ live G | μ v = ⊤} = G.WinningRegion .even ∧
        ∃ ρ : G.PositionalStrategy .even, (∀ u v, σ u = some v → ρ.next u = v) ∧
          ∀ v, WinsFrom ρ v ↔ v ∈ G.WinningRegion .even

/-- **Termination for every switching policy.** In a game on `n` vertices with priorities
below `d`, any prefix of `k` successive improvements from the all-stop strategy after
preprocessing consists of admissible strategies. Its `k + 1` strategies are distinct, so
there can be no more rounds than there are legal positional strategies with stopping on
the remaining arena. This counts rounds, not machine steps.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, Algorithm 2.4, Lemma 2.6 and complexity analysis, p. 73)][fearnleyFijalkowParityGamesV2]. -/
public theorem_wanted improvement_prefix_bound :
    ∀ {n d k : ℕ} (G : ParityGame (Fin n)) (σ : Fin (k + 1) → Fin n → Option (Fin n)),
      (∀ v, G.priority v < d) → σ 0 = (fun _ => none) →
      (∀ i : Fin k, ∃ μ : Fin n → Value d, Values G (live G) (σ i.castSucc) μ ∧
        Switch G (live G) (σ i.castSucc) μ (σ i.succ)) →
      (∀ i, Admissible G (live G) (σ i)) ∧ Function.Injective σ ∧
        k + 1 ≤ Nat.card {τ : Fin n → Option (Fin n) // Legal G (live G) τ}

/-- **Exponential-time strategy improvement.** One deterministic one-tape machine and natural
constants `C, r` work for every serial encoded game. On the binary game word of length `N`
the machine halts accepting within `2 ^ (C * (N + 1) ^ r)` transitions, returning one bit per
vertex: true exactly on Eve's winning region, false exactly on Adam's.

Each visit to state 3 displays a round: the arena after removing Adam's attractor, a legal
parity-satisfying stopping strategy, its values (one coordinate per priority from zero through
the maximum, or just slot zero for an empty game), and all improving edges. There is at least
one round. They begin with all stops, follow nonempty simultaneous improving switches and end
with no improving edge. The answer selects exactly the surviving vertices of final value top.
The time includes preprocessing, all rounds and output. No behavior is prescribed on invalid
words. The source does not specify the machine, binary encoding or checkpoint convention.

Source: [J. Fearnley and N. Fijalkow, *Parity Games*
(§2.3, Theorem 2.3, Algorithm 2.4 and pp. 71–73)][fearnleyFijalkowParityGamesV2]. -/
public theorem_wanted strategy_improvement_exponential_time :
    ∃ (M : Machine) (C r : ℕ), ∀ {n : ℕ} (H : EncodedParityGame n)
        (hs : ∀ v, ∃ w, H.move v w = true),
      let G := H.toParityGame hs
      let U := live G
      let d := H.maxPriorityIn Finset.univ + 1
      let input := gameWord H
      ∃ (k T : ℕ) (t : Fin (k + 1) → ℕ) (σ : Fin (k + 1) → Fin n → Option (Fin n))
          (μ : Fin (k + 1) → Fin n → Value d) (answer : Fin n → Bool),
        T ≤ 2 ^ (C * (input.length + 1) ^ r) ∧ StrictMono t ∧ t (Fin.last k) < T ∧
        (∀ s ≤ T, (run M input s).state.val = 3 ↔ ∃ i, t i = s) ∧
        (∀ i, Output (run M input (t i)) (roundWord G U (σ i) (μ i)) ∧
          Admissible G U (σ i) ∧ Values G U (σ i) (μ i)) ∧
        σ 0 = (fun _ => none) ∧
        (∀ i : Fin k, Switch G U (σ i.castSucc) (μ i.castSucc) (σ i.succ)) ∧
        (∀ u v, ¬ Improving G U (μ (Fin.last k)) u v) ∧
        (run M input T).state = 1 ∧ Output (run M input T) (List.ofFn answer) ∧
        ∀ v, (answer v = true ↔ v ∈ U ∧ μ (Fin.last k) v = ⊤) ∧
          (answer v = true ↔ v ∈ G.WinningRegion .even) ∧
          (answer v = false ↔ v ∈ G.WinningRegion .odd)

end Cslib.Games.ParityGame.StrategyImprovement

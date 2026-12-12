# Model-checking game for the modal μ-calculus

- [Position of the μ-calculus model-checking game](game-position.md)
- [Player of the μ-calculus model-checking game](player.md)
- [Moves of the μ-calculus model-checking game](move.md)
- [Owner of a game position](owner.md)
- [Priority of a game position](prio.md)
- [Positions with no moves](no-moves.md)
- [Winner at a terminal position](terminal-win.md)
- [Parity winning condition](parity-win.md)
- [Verifier strategy](strategy.md)
- [Finite plays consistent with a strategy](play-from.md)
- [Last position of a play](play-last.md)
- [Winning strategy from a position](strategy-wins.md)
- [Verifier has a winning strategy](verifier-wins.md)

## Closed formulas and the regression for nesting-depth priorities

- [Formulas closed at depth $d$](closed-at.md)
- [Closed formulas](closed.md)
- [Closedness is monotone in the depth](mono.md)
- [Satisfaction depends only on the environment below the closure depth](sat-eq-of-closed-at.md)
- [Closed formulas are environment-independent](sat-closed.md)
- [The one-world reflexive Kripke model](counterexample-model.md)
- [A least fixpoint over a vacuous greatest fixpoint](counterexample-formula.md)
- [Starting position of the regression play](ce-pos0.md)
- [Second position of the regression play](ce-pos1.md)
- [Third position of the regression play](ce-pos2.md)
- [Step map of the regression play](ce-next.md)
- [The regression play](ce-play.md)
- [Regression cycle, first step](ce-next-ce-pos0.md)
- [Regression cycle, second step](ce-next-ce-pos1.md)
- [Regression cycle, third step](ce-next-ce-pos2.md)
- [The regression play stays on the cycle](ce-play-mem.md)
- [The regression play has period three](ce-play-period.md)
- [The regression play returns to its start every three steps](ce-play-mul-three.md)
- [The regression play is a play](ce-play-moves.md)
- [Priority of the outer binder in the regression play](ce-prio0.md)
- [Priority of the inner binder in the regression play](ce-prio1.md)
- [Verifier loses the infinite play of $\mu X.\, \nu Y.\, X$](counterexample-parity-win-false.md)
- [$\mu X.\, \nu Y.\, X$ is false in the one-world model](counterexample-sat-false.md)

## The fixpoint-free fragment

- [Fixpoint-free formulas](fix-free-formula.md)
- [Embedding of the fixpoint-free fragment into the μ-calculus](to-mu.md)
- [Backward-induction winning region of the fixpoint-free fragment](wins.md)
- [Backward-induction winning equals satisfaction on the fixpoint-free fragment](wins-iff-sat.md)

## The Wins-guided strategy

- [Size of a μ-calculus formula](size.md)
- [Partial inverse of the fixpoint-free embedding](to-mu-inv.md)
- [The partial inverse recovers fixpoint-free formulas](to-mu-inv-to-mu.md)
- [The embedding inverts the partial inverse](to-mu-to-mu-inv.md)
- [The fixpoint-free embedding is injective](to-mu-injective.md)
- [Wins-guided move](wins-move.md)
- [The Wins-guided move at a disjunction](wins-move-or.md)
- [The Wins-guided move at a diamond](wins-move-dia.md)
- [The Wins-guided move is legal](wins-move-is-move.md)
- [Wins-guided strategy](wins-strategy.md)

## Play lemmas

- [Finite plays are nonempty](ne-nil.md)
- [Prepending to a nonempty play keeps the last position](play-last-cons.md)
- [Fragment moves decrease the formula size](move-of-to-mu.md)
- [No infinite play from a fragment position](no-infinite-play-of-fix-free.md)
- [Winning strategies stay winning along consistent moves](strategy-wins-of-move.md)
- [Wins-guided strategy wins finite plays (auxiliary induction)](wins-strategy-wins-finite-aux.md)
- [Wins-guided strategy wins every complete finite play](wins-strategy-wins-finite.md)
- [Game-vs-satisfaction, strategy direction](wins-implies-verifier-wins.md)
- [Inversion for disjunction moves](or-cases.md)
- [Moves from a diamond position](dia-cases.md)
- [Game-vs-satisfaction, converse direction](verifier-wins-implies-wins.md)
- [Backward-induction winning equals game winning on the fixpoint-free fragment](wins-iff-verifier-wins.md)

## The fragment game as a canonical parity game

- [Positions of the totalized fragment game](frag-pos.md)
- [Projection of game positions onto the fragment arena](frag-of-game-pos.md)
- [Projection of an embedded position](frag-of-game-pos-to-mu.md)
- [Moves of the totalized fragment game](frag-move.md)
- [Owners in the totalized fragment game](frag-owner.md)
- [Priorities in the totalized fragment game](frag-priority.md)
- [Fragment parity game](fragment-game.md)
- [The absorbing win state](win-eq.md)
- [The losing state is absorbing](lose-eq.md)
- [Fragment moves between embedded positions are game moves](pos-move-iff.md)
- [Moves to the winning state come from terminal winning positions](pos-to-win.md)
- [Moves to the losing state come from terminal losing positions](pos-to-lose.md)
- [Owner of an embedded position in the totalized fragment game](frag-owner-pos-eq-even.md)
- [Next move in the fragment game induced by a Verifier strategy](canonical-next.md)
- [The induced move follows the Verifier strategy at Verifier positions with a move](canonical-next-pos-of-owner.md)
- [Positional strategy induced by a Verifier strategy](frag-strategy.md)
- [Game position of a fragment position](frag-to-pos.md)
- [Segment of a fragment play as game positions](frag-segment.md)
- [Splitting off the head of a segment](frag-segment-cons.md)
- [Segments of induced plays through fragment positions are plays of the model-checking game](canonical-play-from-segment.md)
- [Plays of the totalized fragment game stay at the winning state](frag-play-eq-win-of-le.md)
- [Plays of the totalized fragment game stay at the losing state](frag-play-eq-lose-of-le.md)
- [Sequences that stay at the win state are won by the even player](won-by-even-of-eventually-win.md)
- [Sequences that stay at the lose state are won by the odd player](won-by-odd-of-eventually-lose.md)
- [Segments are nonempty](frag-segment-ne-nil.md)
- [Last position of a segment](frag-segment-play-last.md)
- [Winning Verifier strategies transfer to the fragment game](fragment-bespoke-to-canonical.md)
- [Moves of the totalized fragment game, by cases](frag-move-cases.md)
- [Verifier's positional strategies make a game move at Verifier positions that have one](canonical-next-pos.md)
- [The lose play](lose-play.md)
- [The lose play starts at its fragment position](lose-play-zero.md)
- [The lose play stays at the losing state](lose-play-succ.md)
- [Terminal losing positions are not won by the even player](frag-pos-not-mem-winning-region-of-termi.md)
- [The fragment game's winning region is contained in Wins](fragment-canonical-to-wins.md)
- [Wins is the winning region of the fragment game](fragment-wins-iff-winning-region.md)

## Correctness of the model-checking game

In the binder-stack game, a position consists of a subformula, a world, and a stack of enclosing binders. Verifier chooses at disjunctions and diamonds; Refuter chooses at conjunctions and boxes. Binder unfolding pushes a binder onto the stack, and a bound variable jumps back to its binder and restores its enclosing stack. With $k$ binders on the stack, a $\mu$ binder has priority $2k+1$ and a $\nu$ binder has priority $2k+2$. This counts nesting, including binders of the same kind, so enclosing binders have lower priority numbers. Verifier wins an infinite play when the least priority recurring infinitely often is even.

For example, in the one-world reflexive model, $\mu X.\,\nu Y.\,X$ is false and Verifier loses the only infinite play, whose least recurring priority is $1$. See the [regression play](counterexample-parity-win-false.md) and the [denotation of the formula](counterexample-sat-false.md).

For the variant of the game that unfolds a fixpoint by substitution, assigns $\mu X.\psi$ the priority $2\,\mathrm{nd}(\mu X.\psi) + 1$ and $\nu X.\psi$ the
priority $2\,\mathrm{nd}(\nu X.\psi)$, where $\mathrm{nd}$ is the fixpoint nesting depth, and lets the largest recurring priority decide, the theorem holds
for arbitrary, possibly infinite, transition systems. Satisfaction implies a win for Verifier by induction on the formula, and the
converse follows by dualizing the formula and using determinacy.

This variant is from M. Hofmann and H. Rueß, [*Certification for μ calculus with winning strategies*](https://arxiv.org/abs/1401.1693v1), arXiv:1401.1693v1: §2, Lemma 1 (p. 3), §3, Theorem 1 (pp. 4–5), and §3.2, Theorem 2 and Corollary 1 (pp. 7–9). The preprint's transition relations are total (§2, p. 3). For semantic duality, see M. Hofmann, C. Neukirchen and H. Rueß, [*Certification for μ-Calculus with Winning Strategies*](https://doi.org/10.1007/978-3-319-32582-8_8), SPIN 2016, §2.1, Lemma 1 (p. 114). See also [positional determinacy for parity games on arbitrary arenas](../../../TheoryOfComputation/automata-and-formal-languages/infinite-games-and-reactive-synthesis/muller-rabin-and-streett-games/part-03/parity-games-on-arbitrary-arenas-are-positionally-determined.md).

- [Satisfaction is winning the binder-stack model-checking game](binder-stack-game-iff-satisfaction.md)
- [Approximants and signatures for the modal μ-calculus](approximants-and-signatures-for-the-modal.md)

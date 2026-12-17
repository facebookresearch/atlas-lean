# Attaining common knowledge of the state within a region of a game graph is undecidable

For finite game graphs in which several players with private observations move against Nature, no algorithm decides whether some nontrivial history staying inside a given set of states reaches a point where the current state is common knowledge among the players.

**Game graphs.** There are players $1, \dots, n$ and an agent Nature. Each player $i$ has a finite set $A^i$ of actions and a finite set $B^i$ of observations. A *game graph* $G = (V, E, (\beta^i)_i)$ has a finite set $V$ of states, an initial state $v_0$ known to all players, moves $E \subseteq V \times A \times V$ labeled by action profiles (every state has a move for every profile) and observation functions $\beta^i \colon V \to B^i$. In each round every player chooses an action, Nature chooses a successor along a move with that action profile, and every player $i$ receives the observation $\beta^i$ of the new state. A *history* is a finite sequence $v_0 a_1 v_1 \cdots a_\ell v_\ell$ of states and action profiles following the moves. Player $i$ cannot distinguish histories $\pi \sim^i \pi'$ with the same sequence of own actions and observations $\beta^i(v_0)\, a^i_1\, \beta^i(v_1) \cdots$.

**Common knowledge of the state.** For a set $F$ of histories, player $i$ knows $F$ at $\pi$ if every $\pi' \sim^i \pi$ lies in $F$, and $F$ is common knowledge at $\pi$ if $\pi$ belongs to every iterate $K^{i_1}(K^{i_2}(\cdots K^{i_k}(F)))$ of these knowledge operators. The players *attain common knowledge of the state* at $\pi$ if the set of histories that end at the same state as $\pi$ is common knowledge at $\pi$. A history is *within* $S \subseteq V$ if all its states lie in $S$, and it is *nontrivial* if it has length $\ell \ge 1$, that is, it is not the history $v_0$ consisting of the initial state alone.

**Theorem (Berwanger and Mathew).** It is undecidable whether, for a given game graph and a designated subset $S$ of states, there is a nontrivial history within $S$ at which the players attain common knowledge of the state (Proposition 4.3 of the source). The number $n$ of players is part of the game graph; the reduction, from the undecidable universality problem for corridor tilings, already uses two players.

Whether the players attain common knowledge of the state at a given history is PSPACE-complete, and whether a game allows recurring common knowledge of the state (common knowledge of the state infinitely often along every play) is decidable, as the same paper shows.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Common knowledge](../../../../GameTheory/noncooperative-games/common-knowledge-and-the-agreement-theorem/is-common-knowledge-at.md)
- [Knowledge operator](../../../../GameTheory/noncooperative-games/common-knowledge-and-the-agreement-theorem/knows.md)

## Proof depends on


- [Pair states encode vertically compatible rows](pair-states-encode-adjacent-rows.md)
- [A stack of matching rows gives an indistinguishability chain](tiling-stacks-give-observation-chains.md)
- [Unmerged endpoints in a doubled graph are not common knowledge](doubled-game-indistinguishable-histories.md)

## Expansion

The reduction uses Corridor Universality, whose undecidability is stated in Theorem 2.2(ii). Specify its exact corridor boundaries, admissible frontier words, and designated-alphabet input. Specify the full base graph, including the moves at the initial state and the two sinks, how the boundary checks govern those moves, and the observations at the endpoints. The pair-state lemma covers the local matching test, and the stack lemma gives the chain between row encodings. To obtain failure of common knowledge, verify that the chain extends to a history of the same length ending at a different state; in the converse direction, an arbitrary chain reaching a different endpoint need not come from a corridor tiling, since observation chains ignore the upward orientation of the tiling; the construction still needs a device that enforces upward orientation and preserves the specified frontier, and this requirement is open here. In the doubled graph, take $S$ to consist of the shared initial state, the shared sinks, and both copies of the singleton states for the designated dominoes. The doubling lemma excludes histories ending at an unmerged vertex. The remaining argument must classify the nontrivial histories within $S$ that end at shared vertices, including continuations after reaching a sink, and verify both directions of the equivalence: some such history attains common knowledge of the state exactly when some admissible frontier word over the designated dominoes has no corridor tiling, with the witnessing history's observations spelling that word.

## Sources

- D. Berwanger and A. B. Mathew, "Infinite games with finite knowledge gaps", *Information and Computation* 254 (2017), pp. 217–237, doi:10.1016/j.ic.2016.10.009; read as arXiv:1411.5820v2, <https://arxiv.org/abs/1411.5820v2>: Proposition 4.3 (the undecidability statement) with its proof, Theorem 2.2 (complexity of corridor tiling problems, cited there), the definitions of game graphs, histories, indistinguishability and common knowledge in Section 2, and Section 4 (common knowledge of the state), in the numbering of that version.

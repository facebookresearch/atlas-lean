# Deciding parity games in polynomial time

Is the problem of deciding, given a finite [parity game](../parity-games/parity-game.md) with the max-parity winning condition, a position $v$ and a player, whether that player wins from $v$, in [P](../../complexity-classes/the-classes-p-np-and-conp/p.md)? The game is given by its finitely many positions, the owner and the priority of each position, with priorities in binary, and its moves. Equivalently, is there an algorithm deciding the winner in time polynomial in the number of positions and moves and in the bit length of the priorities, for an arbitrary number of priorities?

## Depends on

- [Parity game](../parity-games/parity-game.md)
- [Winning region of a parity game](../parity-games/winning-region.md)
- [The class P](../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Related topics

- [Solving parity games is in NP ∩ coNP](solving-parity-games-is-in-np-and-conp.md)
- [Parity games are solvable in quasipolynomial time](parity-games-are-solvable-in-quasipolynomial-time.md)
- [Quasipolynomial lower bound on separating safety automata](quasipolynomial-lower-bound-on-separating-safety-automata.md): strong separating safety automata alone cannot give a polynomial-time algorithm.
- [Solving mean-payoff games and parity games is in UP ∩ coUP](../quantitative-games/mean-payoff-and-parity-games-are-in-up-and-coup.md)
- [Parity, mean-payoff, discounted and simple stochastic games, and the ARRIVAL switch-graph problem, lie in UEOPL](../../complexity-classes/tfnp-hierarchies-and-avoidance/unique-end-of-potential-line/games-and-arrival-in-ueopl.md)

## What would settle it

An algorithm deciding the winner in polynomial time for arbitrary numbers of priorities, or a proof that none exists under a standard complexity assumption.

## Status

The cited sources pose the question as open; this page does not certify its present status.

## Remarks

The source's claims beyond the statement above. Chapter 16 of Fijalkow (ed.), by G. Avni and T. A. Henzinger, poses the question: "Deciding the winner in a turn-based parity game is a long-standing open problem, which is known to be in NP and coNP but not known to be in P." (Chapter 16, Remark 16.8). Its bibliographic references for Chapter 2 add: "Another related motivation comes from the works of Emerson, Jutla, and Sistla [149], who showed that solving parity games is linear-time equivalent to the model-checking problem for modal $\mu$-calculus." (Section 2.6).

## Sources

- N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, doi:10.1017/9781009500678 (numbering of the version arXiv:2305.10546v2, 2025), Chapter 2 (J. Fearnley and N. Fijalkow, "Parity games"): Theorem 2.1 (NP ∩ coNP) and the bibliographic references of Section 2.6; Chapter 16 (G. Avni and T. A. Henzinger, "Bidding games"), Remark 16.8 (the open question).
- W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut für Informatik und Praktische Mathematik, Universität Kiel, May 1996, the discussion after Theorem 6.16 (NP ∩ coNP, the open question and its equivalence with $\mu$-calculus model checking).
- W. Czerwiński, L. Daviaud, N. Fijalkow, M. Jurdziński, R. Lazić and P. Parys, "Universal trees grow inside separating automata: quasi-polynomial lower bounds for parity games", *Proceedings of the 30th ACM-SIAM SODA*, 2019, arXiv:1807.10546v2: Section 1 and the abstract (the lower bound as a barrier).

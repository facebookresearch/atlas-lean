# Reactive synthesis

- [GR(1) synthesis](gr-1-synthesis.md)
- [The GR(1) winning region as a nested fixpoint](the-gr-1-winning-region-as-a-nested-fixpoint.md)
- [Realizability of specifications over infinite words](realizability-of-specifications-over-infinite.md)
- [Careful cooperative rational synthesis with common resources](careful-cooperative-rational-synthesis-with-comm.md)
- [Undecidability of careful synthesis with two players and two resources](two-resource-careful-synthesis-undecidable.md)
- [Church games with register-automaton specifications over the naturals are undecidable](church-games-with-register-automaton.md)
- [Distributed control of asynchronous automata with causal memory is undecidable](distributed-control-with-causal-memory-is-undec.md)
- [Isomorphic realizability in token rings is undecidable](isomorphic-realizability-in-token-rings-is-undec.md)
- [Parameterized realizability in token rings is undecidable](parameterized-realizability-in-token-rings-is-un.md)
- [Parameterized synthesis over data words](parameterized-synthesis-over-data-words/README.md)
- [Register transducer synthesis from data-word specifications](register-transducer-synthesis-from-data-word.md)
- [Register transducer synthesis from nondeterministic register automata is undecidable](synthesis-from-nondeterministic-register-automata.md)
- [Register transducer synthesis from universal register automata is undecidable](synthesis-from-universal-register-automata.md)
- [Symmetric synthesis for a two-process pipeline is undecidable](symmetric-synthesis-for-a-two-process-pipeline.md)
- [Synthesis for six-player Petri games with local safety is undecidable](synthesis-for-six-player-petri-games-is-undecid.md)
- [Token rings and isomorphic and parameterized realizability](token-rings-and-isomorphic-and-parameterized-rea.md)
- [Lock-sharing systems](lock-sharing-systems/README.md)

## The two-resource reduction

- [Zero-to-zero reachability in a guarded two-counter automaton](guarded-two-counter-reachability.md)
- [From two-counter machine halting to guarded reachability](machine-halting-to-guarded-reachability.md)
- [Zero-to-zero reachability in guarded two-counter automata is undecidable](guarded-two-counter-reachability-undecidable.md)
- [The two-resource game of a guarded counter automaton](two-resource-guard-game.md)
- [Infinite outcomes for deviations in the guarded reachability reduction](infinite-outcomes-for-guard-game-deviations.md)
- [Guarded reachability is equivalent to a careful synthesis solution](two-resource-reduction-correctness.md)

The two resources in the undecidability theorem have no upper capacity. With only one common resource, careful synthesis with parity objectives can be decided in polynomial space. With a finite storage capacity for each resource, excess production is discarded; for LTL objectives the bounded problem is 2EXPTIME-complete, no harder than ordinary LTL reactive synthesis. These are different restrictions, not steps in the two-resource reduction. See R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, “Careful Autonomous Agents in Environments With Multiple Common Resources,” *EPTCS* 362 (AREA 2022), pp. 3–14, [doi:10.4204/EPTCS.362.3](https://doi.org/10.4204/EPTCS.362.3); [arXiv:2207.09707v1](https://arxiv.org/abs/2207.09707v1), §1, pp. 4–5 (one resource, citing Condurache, Dima, Oualhadj and Troquard, AAMAS 2021), and §4, pp. 11–12 (bounded resources, Theorem 7).

## Deterministic parity specifications (Church's problem)

- [Deterministic parity specifications](det-parity-spec.md)
- [Run of a deterministic parity specification](run.md)
- [Realizing a parity specification by a transducer](realizes.md)
- [The synthesis parity game of a specification](synthesis-game.md)

## Realizability of specifications over infinite words

- [Witness for realizability](of-strategy.md)
- [Witness for finite-state realizability](of-mealy.md)
- [Shared first output with earlier inputs only](exists-initial-output.md)
- [Finite-state realizability implies realizability](omega-realizable-2.md)
- [Earlier-input realizability implies realizability](omega-realizable-3.md)

## GR(1) games

- [Game structure](game-structure.md)
- [GR(1) condition on a sequence of states](gr1-holds.md)
- [Controllable predecessor of a game structure](cpre.md)
- [Strategy of the system](strategy.md)
- [Infinite play compliant with a strategy](is-infinite-play.md)
- [Finite play compliant with a strategy](is-finite-play.md)
- [Winning strategy of the system in a GR(1) game](wins-from.md)
- [Winning region of the system in a GR(1) game](winning-region.md)
- [GR(1) nested fixpoint](gr1-fixpoint.md)

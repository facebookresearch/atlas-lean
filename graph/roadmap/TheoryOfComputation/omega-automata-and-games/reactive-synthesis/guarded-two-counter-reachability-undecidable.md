# Zero-to-zero reachability in guarded two-counter automata is undecidable

No algorithm decides the following problem on all inputs: given a guarded two-counter automaton $\Gamma$ with initial location $l_0$ and a target location $t$, is there a finite run from $(l_0,(0,0))$ to $(t,(0,0))$? The automaton and target are both part of the input.

## Depends on

- [Zero-to-zero reachability in a guarded two-counter automaton](guarded-two-counter-reachability.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of zero-start halting for two-counter machines](../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [From two-counter machine halting to guarded reachability](machine-halting-to-guarded-reachability.md)

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, “Careful Autonomous Agents in Environments With Multiple Common Resources,” *EPTCS* 362 (AREA 2022), pp. 3–14, [doi:10.4204/EPTCS.362.3](https://doi.org/10.4204/EPTCS.362.3); [arXiv:2207.09707v1](https://arxiv.org/abs/2207.09707v1), §3.1, p. 8, Lemma 3 and the reduction cited immediately before it.

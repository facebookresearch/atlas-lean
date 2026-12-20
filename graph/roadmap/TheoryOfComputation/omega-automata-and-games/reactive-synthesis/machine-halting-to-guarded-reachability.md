# From two-counter machine halting to guarded reachability

Condurache et al. cite a reduction from two-counter machines for their reachability lemma. The source problem is halting from two initially zero counters; the target problem asks for a finite run to a designated location with both counters zero. An expansion should specify the effective translation of a machine to a guarded automaton and target, and verify that the machine halts if and only if the target configuration is reachable.

## Depends on

- [Two-counter machines and the zero-start halting problem](../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Zero-to-zero reachability in a guarded two-counter automaton](guarded-two-counter-reachability.md)

## Proof depends on

None.

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, “Careful Autonomous Agents in Environments With Multiple Common Resources,” *EPTCS* 362 (AREA 2022), pp. 3–14, [doi:10.4204/EPTCS.362.3](https://doi.org/10.4204/EPTCS.362.3); [arXiv:2207.09707v1](https://arxiv.org/abs/2207.09707v1), §3.1, p. 8, sentence preceding Lemma 3, citing M. L. Minsky, “Recursive Unsolvability of Post's Problem of ‘Tag’ and Other Topics in Theory of Turing Machines,” *Annals of Mathematics* 74 (1961), pp. 437–455, [doi:10.2307/1970290](https://doi.org/10.2307/1970290).

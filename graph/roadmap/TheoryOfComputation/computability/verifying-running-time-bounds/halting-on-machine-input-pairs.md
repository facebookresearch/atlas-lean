# The machine–input halting problem used in the empty-input reduction

Gajser starts with $\mathrm{HALT}$: its instances are pairs $(H,w)$ consisting of a deterministic one-tape Turing machine and an input word for that machine. The yes-instances are the pairs for which $H$ halts on $w$.

The proof obligation is the undecidability of this problem for canonically encoded pairs and a multi-tape decider. A breakdown should specify the pair encoding and connect the halting argument to these machine conventions.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- David Gajser, [*Verifying time complexity of Turing machines*](https://doi.org/10.1016/j.tcs.2015.07.028), **Theoretical Computer Science** 600 (2015), 86–97. See [arXiv:1307.3648v2](https://arxiv.org/abs/1307.3648v2), §2, “Decidability,” immediately before Lemma 2.5.

# Halting on the empty input is undecidable for one-tape machines

For the [deterministic one-tape Turing-machine model used for the fixed-bound verification problems](turing-machines-running-within-a-time-bound.md), let

$$\mathrm{HALT}^1_{\varepsilon} = \{M : M\text{ halts on the empty input }\varepsilon\}.$$

Thus $M$ has one both-way infinite read-write tape which initially contains its input, each transition writes a tape symbol and moves the head left or right, and the machine has accepting and rejecting halting states. The problem $\mathrm{HALT}^1_{\varepsilon}$, whose instances are encodings of such machines and whose deciders are multi-tape Turing machines, is undecidable.

## Proof sketch

Suppose that a multi-tape machine decided $\mathrm{HALT}^1_{\varepsilon}$. Given a one-tape machine $H$ and one of its inputs $h$, construct a one-tape machine $\widetilde H$ which, on the empty input, first writes $h$ and then simulates $H$ on $h$. The assumed decider accepts $\widetilde H$ exactly when $H$ halts on $h$, deciding the ordinary halting problem.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

The formal dependency above uses Mathlib's `TM0` model, in which a transition either writes or moves but never both, and states that one fixed machine has a halting set on varying inputs that no multi-stack machine decides. To derive the statement here from it, the graph still needs both of the following bridges:

- a computable halting-preserving translation from a `TM0` machine together with an input word to a machine in the model above which halts on the empty input exactly when the `TM0` machine halts on that word; the translation may write the word before simulating and need not preserve step counts;
- a computable simulation which turns a multi-tape decider for the translated encodings into a multi-stack decider for the original encodings.

These bridges account respectively for the machine-model and problem-shape differences, and for the decider-model difference. Only halting is transported, so no step-preservation result is required.

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering and printed page of the fixed version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Lemma 2.5 and its write-then-simulate reduction (p. 4).

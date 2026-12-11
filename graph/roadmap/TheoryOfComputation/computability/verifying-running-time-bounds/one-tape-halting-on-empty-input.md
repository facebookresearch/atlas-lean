# Halting on the empty input is undecidable for one-tape machines

Let $\epsilon$ denote the empty word. Given the canonical encoding of a deterministic one-tape Turing machine $H$, it is undecidable whether $H$ halts on $\epsilon$. The input to this decision problem is the machine, not a word for a fixed machine.

To reduce halting on a pair $(H,w)$ to this problem, Gajser constructs a one-tape machine that, on empty input, writes $w$ on its tape and then simulates $H$ on $w$.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

- [The machine–input halting problem used in the empty-input reduction](halting-on-machine-input-pairs.md)

## Sources

- David Gajser, [*Verifying time complexity of Turing machines*](https://doi.org/10.1016/j.tcs.2015.07.028), **Theoretical Computer Science** 600 (2015), 86–97. See [arXiv:1307.3648v2](https://arxiv.org/abs/1307.3648v2), §2, Lemma 2.5 and its proof.

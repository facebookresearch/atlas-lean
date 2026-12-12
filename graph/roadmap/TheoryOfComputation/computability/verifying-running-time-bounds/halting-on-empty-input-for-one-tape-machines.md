# Halting on the empty input is undecidable for one-tape machines

The empty-input restriction of the halting problem remains undecidable.

**Lemma.** Let $\mathrm{HALT}^1_{\varepsilon}$ be the set of canonical encodings of deterministic one-tape Turing machines that halt on the empty input $\varepsilon$. The problem $\mathrm{HALT}^1_{\varepsilon}$ is undecidable: no deterministic multi-tape Turing machine halts on every machine encoding and accepts exactly the encodings in $\mathrm{HALT}^1_{\varepsilon}$.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)
- [Halting of a single-tape machine](../halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Decidability by multi-stack machines](../decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Section 2, "Decidability", Lemma 2.5 and its proof.

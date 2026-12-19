# Halting on the empty input is undecidable for one-tape machines

The empty-input restriction of the halting problem remains undecidable.

**Lemma.** Let $\mathrm{HALT}^1_{\varepsilon}$ be the set of canonical encodings, in the source's deterministic one-tape model, of machines that halt on the empty input $\varepsilon$. The problem $\mathrm{HALT}^1_{\varepsilon}$ is undecidable in the source's multi-tape model: no such multi-tape Turing machine halts on every machine encoding and accepts exactly the encodings in $\mathrm{HALT}^1_{\varepsilon}$.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Expansion

Keep the reduction inside the source's models and encodings. First add a page for undecidability of the general one-tape halting problem on encoded pairs $(H,h)$. Then add the effective transformation that maps $(H,h)$ to a one-tape machine which, on $\varepsilon$, writes $h$ on its tape and simulates $H$ on $h$. A decider for empty-input halting would then decide the general halting problem. No equivalence with a different formal machine model should be used without an explicit encoding-and-decider bridge.

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Section 2, "Decidability", Lemma 2.5 and its proof.

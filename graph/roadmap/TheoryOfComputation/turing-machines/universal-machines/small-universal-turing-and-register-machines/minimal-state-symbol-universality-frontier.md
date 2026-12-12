# Frontier between decidability and universality in small Turing machines

Open frontier: closing the remaining state-symbol band between the known decidable classes $(2, 2), (3, 2)$ and the smallest known strong universal curve $(15, 2), (9, 3), (6, 4), (5, 5), (4, 6), (3, 9), (2, 18)$ and weak universal curve $(6, 2), (3, 3), (2, 4)$.

This frontier umbrella records the unresolved classification of tiny deterministic single-tape Turing machines between the decidability lower boundary and the smallest known universal constructions:

1. **Unclassified strong-universality band:** For standard blank-background machines with a halting transition, universality is open for $(m, 2)$ with $4 \le m \le 14$, $(m, 3)$ with $3 \le m \le 8$, $(m, 4)$ with $3 \le m \le 5$, $(m, 5)$ with $3 \le m \le 4$, $(3, n)$ with $6 \le n \le 8$, and $(2, n)$ with $4 \le n \le 17$ (together with completing a published proof of Pavlotskaya's claim for standard $(2, 3)$ with a halt transition).
2. **Weak universality at $(2, 3)$ and non-standard encodings:** Under weak/non-standard input-output conventions without an explicit halting transition, candidate $(2, 3)$ machines (Wolfram's $(2, 3)$ machine) have attracted extensive study regarding whether complex (non-finite / non-polynomial) input encodings count as genuine universality.
3. **Minimal universal register machines:** Determining the exact minimum instruction count $s$ for strongly universal register machines (currently $s \le 22$ via Korec's $U_{22}$) and for $2$-register universal machines remains open.

## Expansion

Expand this frontier umbrella as settled results narrow the state-symbol gap:

1. Formal verification of the $(2, 3)$ standard-halting decidability claim (Pavlotskaya 1973; Margenstern 2000, *TCS* 231).
2. Exact complexity-theoretic criteria distinguishing genuine universality from encoding-assisted universality in weakly universal machines (Woods–Neary 2009, *TCS* 410, Section 3.2; Davis 1957).
3. Improved lower bounds on minimal state-symbol products $m \cdot n$ and minimal instruction counts for universal register machines (Korec 1996; Alhazov–Freund 2015).

## Depends on

- [Neary–Woods small polynomial-time universal Turing machines](neary-woods-small-universal-turing-machines.md)
- [Weakly and semi-weakly universal Turing machines via Rule 110 and cyclic tag systems](weakly-universal-turing-machines-cook-and-neary-woods.md)
- [Non-universality and decidability of the smallest Turing machine classes](decidability-of-tiny-turing-machine-classes.md)
- [Korec's small universal register machines U_22 and U_20](korec-small-universal-register-machines.md)

## Proof depends on

- [Neary–Woods small polynomial-time universal Turing machines](neary-woods-small-universal-turing-machines.md)
- [Non-universality and decidability of the smallest Turing machine classes](decidability-of-tiny-turing-machine-classes.md)

## Sources

- D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey", *Theoretical Computer Science* 410(4–5):443–450, 2009, [doi:10.1016/j.tcs.2008.09.051](https://doi.org/10.1016/j.tcs.2008.09.051) (Sections 3–4: open state-symbol frontier and encoding criteria).
- M. Margenstern, "Frontier between decidability and undecidability: a survey", *Theoretical Computer Science* 231(2):217–251, 2000, [doi:10.1016/S0304-3975(99)00102-4](https://doi.org/10.1016/S0304-3975(99)00102-4) (Sections 2–4: the remaining decidability-universality gap).

# Single-sided future games with system labels simulate two-register Minsky programs

A single-sided game of repeating values with future equality obligations can be built from a two-register Minsky program so that the system wins exactly when the program reaches its final label; the system uses three data variables and Boolean labels, and the environment a single Boolean variable.

Consider [the logic of repeating values and its games](logic-of-repeating-values-and-its-games.md), played over an infinite data domain, and a [deterministic two-register Minsky program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) $P$ with two labels $s_{\mathrm{init}}$ and $s_{\mathrm{fin}}$, such that $P$ contains the increment $s_{\mathrm{fin}}\to\langle s_{\mathrm{fin}},1,0\rangle$. Under standard effective encodings of programs and formulas, there is a computable map sending $P$, $s_{\mathrm{init}}$ and $s_{\mathrm{fin}}$ to a formula $\varphi$ of the fragment $\mathrm{LRV}[\top,\approx,\rightarrow]$ with the following variables:

- three data variables $x$, $y$, $z$ and finitely many Boolean variables, all belonging to the system;
- one Boolean variable $b$, belonging to the environment.

In particular $\varphi$ is single-sided. Moreover $P:\langle s_{\mathrm{init}},0,0\rangle\to\langle s_{\mathrm{fin}},m,n\rangle$ for some $m,n\in\mathbb N$ exactly when the system has a strategy under which every resulting play satisfies $\varphi$.

In the game, the environment moves first in each round and the system sees that move before it answers, as on the linked page.

## Depends on

- [The logic of repeating values and its games](logic-of-repeating-values-and-its-games.md)
- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- D. Figueira, A. Majumdar and M. Praveen, *Playing with Repetitions in Data Words Using Energy Games*, Logical Methods in Computer Science 16(3), 2020, paper 1, [doi:10.23638/LMCS-16(3:1)2020](https://doi.org/10.23638/LMCS-16(3:1)2020); read as [arXiv:1802.07435v7](https://arxiv.org/abs/1802.07435v7): Section 6, pp. 1:24–1:29, before its last step that removes the Boolean labels. The encoding of runs and the rules for the counter instructions are on pp. 1:24–1:25, the treatment of illegal zero tests and decrements on pp. 1:26–1:27, and the formulas with the correctness argument in the proof of Theorem 6.1, pp. 1:27–1:29. Environment-first order: p. 1:29 (see also p. 1:25). Counter machines, their reachability problem and the final increment loop are in Section 2, pp. 1:6–1:7.

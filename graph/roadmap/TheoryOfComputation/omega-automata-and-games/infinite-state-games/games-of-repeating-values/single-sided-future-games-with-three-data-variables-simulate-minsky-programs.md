# Single-sided future games with three data variables simulate two-register Minsky programs

The Boolean labels of the system can be removed from the reduction of two-register Minsky programs to single-sided games with future obligations, leaving three data variables of the system and one Boolean variable of the environment.

Consider [the logic of repeating values and its games](logic-of-repeating-values-and-its-games.md), played over an infinite data domain with the environment moving first in each round, and a [deterministic two-register Minsky program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) $P$ with two labels $s_{\mathrm{init}}$ and $s_{\mathrm{fin}}$, such that $P$ contains the increment $s_{\mathrm{fin}}\to\langle s_{\mathrm{fin}},1,0\rangle$. Under standard effective encodings of programs and formulas, there is a computable map sending $P$, $s_{\mathrm{init}}$ and $s_{\mathrm{fin}}$ to a formula $\varphi$ of the fragment $\mathrm{LRV}[\top,\approx,\rightarrow]$ whose only variables are three data variables belonging to the system and one Boolean variable belonging to the environment, such that $P:\langle s_{\mathrm{init}},0,0\rangle\to\langle s_{\mathrm{fin}},m,n\rangle$ for some $m,n\in\mathbb N$ exactly when the system has a strategy under which every resulting play satisfies $\varphi$.

## Depends on

- [The logic of repeating values and its games](logic-of-repeating-values-and-its-games.md)
- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Single-sided future games with system labels simulate two-register Minsky programs](single-sided-future-games-with-labels-simulate-minsky-programs.md), for the reduction with Boolean labels of the system
- [Removing the system's Boolean variables from single-sided future games](removing-system-booleans-from-single-sided-future-games.md), for the step that removes the labels

## Expansion

The two pages above give the statement: the composition of the two computable maps is the map that is asked for. The second page uses an encoding of its own. It remains to compare it with the block encoding of Section 4.2 (pp. 1:11–1:12), to which the last step of the source refers (Section 6, pp. 1:25 and 1:27).

## Sources

- D. Figueira, A. Majumdar and M. Praveen, *Playing with Repetitions in Data Words Using Energy Games*, Logical Methods in Computer Science 16(3), 2020, paper 1, [doi:10.23638/LMCS-16(3:1)2020](https://doi.org/10.23638/LMCS-16(3:1)2020); read as [arXiv:1802.07435v7](https://arxiv.org/abs/1802.07435v7): the last step of the reduction for Theorem 6.1, p. 1:27, which refers to the block encoding of Section 4.2, pp. 1:11–1:12; Theorem 6.1, p. 1:24, for the resulting bound on the variables.

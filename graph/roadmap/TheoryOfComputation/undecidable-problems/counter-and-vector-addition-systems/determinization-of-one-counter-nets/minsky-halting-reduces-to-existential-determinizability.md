# Halting of two-register Minsky programs reduces to ∃-determinizability of one-counter nets

From a two-register Minsky program one can compute a one-counter net that has an equivalent deterministic net for some initial counter exactly when the program, started with both registers $0$, halts.

**Lemma (Almagor and Yeshurun).** The halting problem for deterministic [two-register Minsky programs](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) started with both registers at $0$ is [many-one reducible](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to $\exists$-determinizability of [one-counter nets](determinization-notions-for-one-counter-nets.md): under standard effective encodings, there is a computable map sending a program $P$ with an initial label $s_0$ to a one-counter net $\mathcal{A}$ that is $\exists$-determinizable if and only if the run of $P$ from $\langle s_0, 0, 0 \rangle$ is finite, that is, reaches a label that has no instruction.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

A good expansion adds a page for each of the following.

- A one-counter net $\mathcal{B}$ over an alphabet $\Sigma \cup \{\#\}$, computed from the program, that accepts every word from some initial counter if the program halts, and otherwise has, for every initial counter $c$, a word after which no run from $c$ accepts a word in $\#^\ast$ (Theorem 9, p. 8, which the source takes from S. Almagor, U. Boker, P. Hofman and P. Totzke, *Parametrized universality problems for one-counter nets*, CONCUR 2020 (not read; unverified)).
- A gadget net $\mathcal{G}$ (Figure 3, p. 8) that has no equivalent deterministic net for any initial counter, by the argument for the net of Figure 1(a) (Lemma 2, p. 4; Appendix A.1.1, pp. 14–15).

The net $\mathcal{A}$ places $\mathcal{B}$, with two new letters that act like $\#$, beside $\mathcal{G}$ (proof of Theorem 10, p. 8).

## Sources

- S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in its refereed version and in arXiv:2112.13716v1 (both CC BY 4.0): Theorems 9 and 10 with the proof of Theorem 10 and Figure 3 (Section 4.3, p. 8), and Lemma 2 with Figure 1 (pp. 4–5) and Appendix A.1.1 (pp. 14–15), with the numbering and page numbers of the arXiv version.
- S. Almagor, U. Boker, P. Hofman and P. Totzke, *Parametrized universality problems for one-counter nets*, in *31st International Conference on Concurrency Theory (CONCUR 2020)*, 2020 (not read; unverified); Almagor and Yeshurun list it as the first entry of their bibliography (p. 14 of arXiv:2112.13716v1) and take their Theorem 9 (p. 8) from it.

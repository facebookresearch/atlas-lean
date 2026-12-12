# Reduction from 0-halting two-counter machines to comparison of discounted-sum automata

A *two-counter machine* $M$ is a sequence $(l_1, \dots, l_n)$ of commands, each of the form $\mathrm{inc}(c)$, $\mathrm{dec}(c)$, $\mathrm{goto}\ l_k$, $\mathrm{if}\ c = 0\ \mathrm{goto}\ l_k\ \mathrm{else}\ \mathrm{goto}\ l_{k'}$ or $\mathrm{halt}$, for counters $c \in \{x, y\}$ and $1 \le k, k' \le n$, where every $\mathrm{dec}(c)$ is guarded by a zero test of $c$, so that no counter is decremented below $0$. Its run starts at $l_1$ with both counters $0$ and executes the commands in turn; $M$ *0-halts* if its run reaches a $\mathrm{halt}$ command with both counters equal to $0$.

**Lemma (Boker and Hefetz).** Given a two-counter machine $M$ with $n$ commands, one can compute an integral deterministic [discounted-sum automaton with multiple discount factors](discounted-sum-automata-with-multiple-discount.md) (DMDA) $\mathcal A$ and an integral nondeterministic one (NMDA) $\mathcal B$ over an alphabet $\Sigma$ of $5n + 5$ letters, standing for the elements of a command trace of $M$, such that:

1. on finite words, $M$ 0-halts if and only if $\mathcal B(w) \ge \mathcal A(w)$ for some $w \in \Sigma^+$, if and only if $\mathcal B(w) > \mathcal A(w)$ for some $w \in \Sigma^+$;
2. on infinite words, read by the same automata, if $M$ 0-halts then $\mathcal B(w) > \mathcal A(w)$ for some $w \in \Sigma^\omega$, and otherwise $\mathcal B(w) \le \mathcal A(w)$ for all $w \in \Sigma^\omega$.

Both values depend only on the prefix of $w$ up to its first halt letter. The two-state automaton $\mathcal A$ has value $1 - 1/D$ on that prefix, $D$ being the product of the discount factors read; $\mathcal B$ guesses a violation of a correct description of a 0-halting run, using pairs of discount factor $\lambda$ and weight $(\lambda - 1)/\lambda$, whose effect on the accumulated value does not depend on where they occur. On an infinite word with no halt letter both values converge to $1$.

## Depends on

- [Discounted-sum automata with multiple discount factors](discounted-sum-automata-with-multiple-discount.md)

## Sources

- Udi Boker and Guy Hefetz, "On the Comparison of Discounted-Sum Automata with Multiple Discount Factors", in *Foundations of Software Science and Computation Structures (FoSSaCS 2023)*, Lecture Notes in Computer Science 13992, Springer, 2023, pp. 371–391, doi:[10.1007/978-3-031-30829-1_18](https://doi.org/10.1007/978-3-031-30829-1_18); numbering of arXiv:2301.04086v2 ([arXiv](https://arxiv.org/abs/2301.04086v2)): Section 2 (two-counter machines, runs and 0-halting), Lemma 1, Section 3.1 (the construction of $\mathcal A$ and $\mathcal B$), Lemma 2 (item 1), and the proof of Theorem 2 (item 2: "The automata A and B in the reduction given in Section 3.1 can operate as is on infinite words, ignoring the Halt-Checker gadget of B which is only relevant to finite words.").

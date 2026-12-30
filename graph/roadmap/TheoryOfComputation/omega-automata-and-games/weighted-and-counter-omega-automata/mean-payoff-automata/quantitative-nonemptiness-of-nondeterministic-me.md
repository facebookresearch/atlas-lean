# Quantitative nonemptiness of nondeterministic mean-payoff automata is decidable

For each automaton as in [Automaton](weighted-automaton-with-rational-weights.md), choose either $\mathrm{LimInfAvg}$
or $\mathrm{LimSupAvg}$ as in [Eval](mean-payoff-value-of-a-real-sequence.md). Write $L_A$ for the resulting
[Language](quantitative-language-of-a-mean-payoff-automaton.md) of $A$.
The transition table need not be deterministic. Transition weights and thresholds are rational numbers, given as
pairs of integers written in binary.

**Theorem.** For nondeterministic mean-payoff automata the following problem is decidable: some algorithm answers
every instance. Given $A$ and $\nu\in\mathbb Q$, does some infinite word $w$ satisfy $\nu\le L_A(w)$
([Threshold Nonempty At Least](quantitative-nonemptiness-at-a-threshold.md))?

For an empty alphabet there is no infinite word, so the answer is no.

## Depends on

- [Automaton](weighted-automaton-with-rational-weights.md)
- [Eval](mean-payoff-value-of-a-real-sequence.md)
- [Language](quantitative-language-of-a-mean-payoff-automaton.md)
- [Threshold Nonempty At Least](quantitative-nonemptiness-at-a-threshold.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-Payoff Automaton Expressions*, CONCUR 2010, LNCS 6269, pp. 269–283, doi:10.1007/978-3-642-15375-4_19 (not read; unverified). Read in the [authors’ conference copy](https://lsv.ens-paris-saclay.fr/~doyen/papers/Mean-Payoff_Automaton_Expressions.pdf) and [arXiv:1006.1492v1](https://arxiv.org/abs/1006.1492v1), §1, Table 1 (nondeterministic row, emptiness column), and §2, decision problems and distance. The input convention for rationals is the one of §2.
- K. Chatterjee, L. Doyen and T. A. Henzinger, *Quantitative Languages*, CSL 2008, LNCS 5213, pp. 385–400 (not read; unverified). Read in the [authors’ conference copy](https://lsv.ens-paris-saclay.fr/~doyen/papers/Quantitative_Languages.pdf), §2, PDF pp. 5–7 (threshold question and both limit conventions), and §3, Theorem 3 (emptiness for limit averages).

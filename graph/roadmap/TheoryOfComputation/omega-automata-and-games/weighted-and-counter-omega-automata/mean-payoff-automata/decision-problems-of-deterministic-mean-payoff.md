# Quantitative decision problems of deterministic mean-payoff automata are decidable

For each automaton as in [Automaton](weighted-automaton-with-rational-weights.md), choose either $\mathrm{LimInfAvg}$
or $\mathrm{LimSupAvg}$ as in [Eval](mean-payoff-value-of-a-real-sequence.md). Write $L_A$ for the resulting
[Language](quantitative-language-of-a-mean-payoff-automaton.md) of $A$.
The automata are deterministic: each state and letter have exactly one successor. In comparisons the automata have
the same alphabet but may use different modes. Transition weights and thresholds are rational numbers, given as pairs
of integers written in binary.

**Theorem.** For deterministic mean-payoff automata each of the following four problems is decidable: some
algorithm answers every instance.

- Nonemptiness: given $A$ and $\nu\in\mathbb Q$, does some infinite word $w$ satisfy $\nu\le L_A(w)$
  ([Threshold Nonempty At Least](quantitative-nonemptiness-at-a-threshold.md))?
- Universality: given $A$ and $\nu\in\mathbb Q$, does every infinite word $w$ satisfy $\nu\le L_A(w)$
  ([Universal At](quantitative-universality-at-a-threshold.md))?
- Inclusion: given $A_1,A_2$, does every infinite word $w$ satisfy $L_{A_1}(w)\le L_{A_2}(w)$?
- Equivalence: given $A_1,A_2$, does every infinite word $w$ satisfy $L_{A_1}(w)=L_{A_2}(w)$?

For an empty alphabet there is no infinite word, so the first answer is no and the other three are yes.

## Depends on

- [Automaton](weighted-automaton-with-rational-weights.md)
- [Eval](mean-payoff-value-of-a-real-sequence.md)
- [Language](quantitative-language-of-a-mean-payoff-automaton.md)
- [Threshold Nonempty At Least](quantitative-nonemptiness-at-a-threshold.md)
- [Universal At](quantitative-universality-at-a-threshold.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-Payoff Automaton Expressions*, CONCUR 2010, LNCS 6269, pp. 269–283, doi:10.1007/978-3-642-15375-4_19 (not read; unverified). Read in the [authors’ conference copy](https://lsv.ens-paris-saclay.fr/~doyen/papers/Mean-Payoff_Automaton_Expressions.pdf) and [arXiv:1006.1492v1](https://arxiv.org/abs/1006.1492v1), §1, Table 1 (deterministic row); §2, decision problems and the grammar of expressions; §3, change of sign for upper limits; §5, Theorem 4 and the inclusion test for two expressions. Each deterministic automaton with either mode is itself an expression. The input convention for rationals is the one of §2.
- K. Chatterjee, L. Doyen and T. A. Henzinger, *Quantitative Languages*, CSL 2008, LNCS 5213, pp. 385–400 (not read; unverified). Read in the [authors’ conference copy](https://lsv.ens-paris-saclay.fr/~doyen/papers/Quantitative_Languages.pdf), §2, PDF pp. 6–7 (both limit conventions), and §3, Theorems 3 and 5 (nonemptiness and inclusion with deterministic right side for a common convention).

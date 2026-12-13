# Universality at one half is undecidable for simple probabilistic automata

No algorithm decides, given a [simple probabilistic automaton](simple-probabilistic-automata-based-on-an-nfa.md) $\mathcal{P}$ over a finite alphabet $\Sigma$, whether $L(\mathcal{P}_{\ge 1/2}) = \Sigma^*$, that is, whether $\mathcal{P}$ accepts every word with probability at least $\tfrac{1}{2}$.

## Depends on

- [Simple probabilistic automata and the NFA they are based on](simple-probabilistic-automata-based-on-an-nfa.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Strict emptiness at one half is undecidable for simple probabilistic automata](strict-emptiness-for-simple-probabilistic-automata.md)

## Proof outline

Take $\mathcal{P} = (\Sigma, Q, q_0, \Delta, F, \Theta)$ complete, with its sink among the states. Its complement $\mathcal{P}^{\mathrm{comp}}$ has the same data except that its set of accepting states is $Q \setminus F$; it is simple when $\mathcal{P}$ is, and $\mathcal{P}(w) + \mathcal{P}^{\mathrm{comp}}(w) = 1$ for every word $w$. Hence $\mathcal{P}(w) \ge \tfrac{1}{2}$ for every $w$ exactly when no word has $\mathcal{P}^{\mathrm{comp}}(w) > \tfrac{1}{2}$, that is, when the [strict emptiness problem at one half](strict-emptiness-for-simple-probabilistic-automata.md) has a negative answer for $\mathcal{P}^{\mathrm{comp}}$.

## Sources

- S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, "Resolving Nondeterminism by Chance", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics (LIPIcs) 348, 2025, paper 32, doi:10.4230/LIPIcs.CONCUR.2025.32, in the numbering of the published version: Section 3, the paragraph after Theorem 2 and its footnote 2: "[19] proves the (strict) emptiness problem for simple PFA is undecidable. Since a PFA is universal if and only if its complement is empty, the universality problem is also undecidable." Here [19] is Gimbert and Oualhadj (ICALP 2010), and [37] is Paz.
- the extended version, arXiv:2504.10234v2, <https://arxiv.org/abs/2504.10234v2>, an unrefereed preprint: Section 3, the paragraph before Lemma 3.3 (the complement automaton, with $\mathcal{P}(w) + \mathcal{P}^{\mathrm{comp}}(w) = 1$) and Lemma 3.3.

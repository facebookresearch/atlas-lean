# Fixed-cut-point emptiness for probabilistic automata is undecidable

Fix a real number $0<\lambda<1$. Given a finite [probabilistic automaton](probabilistic-automata-and-cut-point-languages.md) $\mathcal A$ over an alphabet $\Sigma$, with a start state, a set of accepting states and rational transition probabilities given as fractions of integers, neither of the following questions is decidable:

- **Strict cut-point:** Is there a finite word $w\in\Sigma^*$ with $P_{\mathcal A}(w)>\lambda$?
- **Non-strict cut-point:** Is there a finite word $w\in\Sigma^*$ with $P_{\mathcal A}(w)\ge\lambda$?

Here $P_{\mathcal A}(w)$ is the probability of being in an accepting state after reading $w$; for the empty word this is one or zero according as the start state is accepting or not. Each question asks whether its cut-point language is nonempty, so deciding emptiness would decide it as well. The threshold is fixed before the automaton is given and may be irrational.

To see why no irrational transition is needed, fix a rational $b$ with $0<b<\lambda$. Reduce binary Post correspondence to strict nonemptiness at $1/7$, then amplify with input threshold $1/7$ and output bound $b$. In a no-instance every word has probability at most $b$, strictly below $\lambda$. In a yes-instance some word has probability strictly above $\lambda$, since probabilities come arbitrarily close to one. Thus the same construction separates the two cases for either comparison.

## Depends on

- [Probabilistic automata and cut-point languages](probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable over the binary alphabet](../../../undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [Post correspondence reduces to cut-point nonemptiness](post-correspondence-reduction-to-cut-point-nonemptiness.md)
- [Gap amplification for probabilistic automata](gap-amplification-for-probabilistic-automata.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Günter Rote, [“Probabilistic Finite Automaton Emptiness Is Undecidable for a Fixed Automaton”](https://doi.org/10.4230/LIPIcs.MFCS.2025.86), *MFCS 2025*, LIPIcs 345, article 86: §1.1, Eq. (1) and the paragraph after it (both comparisons, rational input and arbitrary fixed interior cut-point); §1.4 (Post correspondence); §5.1, Theorem 7 (amplification). Section 1.2 and footnote 1 credit the first PCP proof to Nasu and Honda (1969), also credited by Paz, a second PCP proof to Claus, and the independent two-counter-machine proof to Condon and Lipton.

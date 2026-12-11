# Fixed-cut-point emptiness for probabilistic automata is undecidable

Fix a real number $0<\lambda<1$. The input is a finite [probabilistic automaton](probabilistic-automata-and-cut-point-languages.md) in the following convention: there are $d$ states, one rational row-stochastic $d\times d$ matrix $M_a$ for each letter $a$ of a finite alphabet $\Sigma$, a rational initial row distribution $\pi$, and a column vector $f\in\{0,1\}^d$ indicating the accepting states. Rational entries are given as fractions of integers. For a finite word $w=a_1\cdots a_m$, the acceptance probability is

$$
P(w)=\pi M_{a_1}\cdots M_{a_m} f.
$$

The empty word is allowed: its matrix product is the identity, so $P(\varepsilon)=\pi f$, the initial probability of the accepting states.

Neither of the following questions is decidable:

- **Strict cut-point:** Is there a word $w\in\Sigma^*$ with $P(w)>\lambda$?
- **Non-strict cut-point:** Is there a word $w\in\Sigma^*$ with $P(w)\ge\lambda$?

Each question asks whether its cut-point language is nonempty; deciding emptiness would decide it as well. The cut-point is fixed before the input is given and may be irrational.

## Depends on

- [Probabilistic automata and cut-point languages](probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable for five pairs of words](../../../undecidable-problems/post-correspondence-problem/the-post-correspondence-problem-is-undecidable-f.md)
- [Cut-point nonemptiness encodes Neary's five-pair instances](post-correspondence-reduction-to-cut-point-nonemptiness.md)
- [Undecidability at cut-point $1/7$ for four positive doubly stochastic seven-state matrices (Theorem 1(a))](probabilistic-automata/probabilistic-automaton-emptiness-is-undecidable.md)
- [Gap amplification for probabilistic automata](gap-amplification-for-probabilistic-automata.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Günter Rote, [“Probabilistic Finite Automaton Emptiness Is Undecidable for a Fixed Automaton”](https://doi.org/10.4230/LIPIcs.MFCS.2025.86), *MFCS 2025*, LIPIcs 345, article 86: §1.1, Eq. (1) and the paragraph following it (input model, fixed rational or irrational cut-point, and the two comparisons); §§1.4 and 2.8–2.9 (Post correspondence and the five-pair construction); §5.1, Theorem 7 (amplification). Section 1.2 and footnote 1 credit the first PCP proof to Nasu and Honda, as acknowledged by Paz, a second PCP proof to Claus, and the independent two-counter-machine proof to Condon and Lipton.

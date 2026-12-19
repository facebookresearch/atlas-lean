# Quantitative emptiness of almost-sure liminf automata is undecidable

Let $A$ be a finite probabilistic weighted automaton over a finite alphabet $\Sigma$, given by rational initial and transition distributions and rational transition weights. For a word $w\in\Sigma^\omega$, let $\mathbb P_w$ be its run measure and $V(r)$ the liminf of the weights along run $r$. The almost-sure word value is

$$
L_A(w)=\sup\{t\in\mathbb R:\mathbb P_w(\{r:V(r)\ge t\})=1\}.
$$

No algorithm decides, given $A$ and a rational threshold $\nu$, whether **some** infinite word $w$ has $L_A(w)\ge\nu$. Here “some” quantifies over words; the probability-one condition refers to runs on the chosen word.

## Proof idea

At threshold $1$, the Boolean liminf special case asks for a word on which runs eventually stay in the good states with probability one. This is nonemptiness under almost-sure co-Büchi acceptance.

## Depends on

- [Limsup and liminf word values](probabilistic-limsup-and-liminf-values.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Büchi and co-Büchi acceptance as binary weights](buchi-and-co-buchi-as-binary-weights.md)
- [Emptiness of almost-sure probabilistic co-Büchi automata is undecidable](almost-sure-co-buchi-emptiness.md)

## Sources

- K. Chatterjee, L. Doyen and T. A. Henzinger, [“Probabilistic Weighted Automata”](https://doi.org/10.1007/978-3-642-04081-8_17), CONCUR 2009, §2 (Boolean special cases) and §5, Theorem 9 (almost-sure liminf emptiness); [arXiv:0909.1647v1](https://arxiv.org/abs/0909.1647v1), Theorem 10, first clause.

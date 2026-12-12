# Quantitative emptiness of positive limsup automata is undecidable

Let $A$ be a finite probabilistic weighted automaton over a finite alphabet $\Sigma$, given by rational initial and transition distributions and rational transition weights. On a fixed word $w\in\Sigma^\omega$, let $V(r)$ be the limsup of the weights along run $r$. Its positive word value is

$$
L_A(w)=\sup\{t\in\mathbb R:\mathbb P_w(\{r:V(r)\ge t\})>0\},
$$

where $\mathbb P_w$ is the run measure on $w$. No algorithm decides, given $A$ and a rational threshold $\nu$, whether **some** infinite word $w$ satisfies $L_A(w)\ge\nu$. This is the existential question called quantitative emptiness.

## Proof idea

Chatterjee, Doyen and Henzinger use the Boolean special case: at threshold $1$, a positive limsup automaton with Büchi indicator weights tests nonemptiness of the positive Büchi language.

## Depends on

- [Limsup and liminf word values](probabilistic-limsup-and-liminf-values.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Büchi and co-Büchi acceptance as binary weights](buchi-and-co-buchi-as-binary-weights.md)
- [Emptiness of positive probabilistic Büchi automata is undecidable](positive-buchi-emptiness.md)

## Sources

- K. Chatterjee, L. Doyen and T. A. Henzinger, [“Probabilistic Weighted Automata”](https://doi.org/10.1007/978-3-642-04081-8_17), CONCUR 2009, §2 (Boolean special cases) and §5, Theorem 9 (positive limsup emptiness); [arXiv:0909.1647v1](https://arxiv.org/abs/0909.1647v1), Theorem 7, first clause.

# Quantitative universality of positive limsup automata is undecidable

Let $A$ be a finite probabilistic weighted automaton over a finite alphabet $\Sigma$, given by rational initial and transition distributions and rational transition weights. On a fixed word $w\in\Sigma^\omega$, let $V(r)$ be the limsup of the weights along run $r$, and $\mathbb P_w$ the measure on runs. The positive word value is

$$
L_A(w)=\sup\{t\in\mathbb R:\mathbb P_w(\{r:V(r)\ge t\})>0\}.
$$

No algorithm decides, given $A$ and a rational threshold $\nu$, whether **every** infinite word $w$ satisfies $L_A(w)\ge\nu$.

## Proof idea

The Boolean special case uses weights $0$ and $1$ and threshold $1$. The universal comparison then asks whether every word belongs to the positive Büchi language, not whether every run is accepting.

## Depends on

- [Limsup and liminf word values](probabilistic-limsup-and-liminf-values.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Büchi and co-Büchi acceptance as binary weights](buchi-and-co-buchi-as-binary-weights.md)
- [Universality of positive probabilistic Büchi automata is undecidable](positive-buchi-universality.md)

## Sources

- K. Chatterjee, L. Doyen and T. A. Henzinger, [“Probabilistic Weighted Automata”](https://doi.org/10.1007/978-3-642-04081-8_17), CONCUR 2009, §2 (Boolean special cases) and §5, Theorem 9 (positive limsup universality); [arXiv:0909.1647v1](https://arxiv.org/abs/0909.1647v1), Theorem 10, second clause.
- C. Baier, N. Bertrand and M. Größer, [“On Decision Problems for Probabilistic Büchi Automata”](https://doi.org/10.1007/978-3-540-78499-9_21), FoSSaCS 2008, Corollary 1 (Boolean universality).

# Quantitative universality of almost-sure liminf automata is undecidable

Let $A$ be a finite probabilistic weighted automaton over a finite alphabet $\Sigma$, given by rational initial and transition distributions and rational transition weights. For a word $w\in\Sigma^\omega$, write $\mathbb P_w$ for its run measure and $V(r)$ for the liminf of the weights along run $r$. The almost-sure word value is

$$
L_A(w)=\sup\{t\in\mathbb R:\mathbb P_w(\{r:V(r)\ge t\})=1\}.
$$

No algorithm decides, given $A$ and a rational threshold $\nu$, whether **every** infinite word $w$ satisfies $L_A(w)\ge\nu$.

## Proof idea

The Boolean case is almost-sure co-Büchi universality. On a total automaton, the complement of the almost-sure co-Büchi language is the positive Büchi language for the complementary state set. Thus the Boolean universality test asks whether that positive Büchi language is empty.

## Depends on

- [Limsup and liminf word values](probabilistic-limsup-and-liminf-values.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Büchi and co-Büchi acceptance as binary weights](buchi-and-co-buchi-as-binary-weights.md)
- [Positive Büchi and almost-sure co-Büchi are dual on a total automaton](buchi-co-buchi-probability-duality.md)
- [Emptiness of positive probabilistic Büchi automata is undecidable](positive-buchi-emptiness.md)

## Sources

- K. Chatterjee, L. Doyen and T. A. Henzinger, [“Probabilistic Weighted Automata”](https://doi.org/10.1007/978-3-642-04081-8_17), CONCUR 2009, §2 (Boolean special cases) and §5, Theorem 9 (almost-sure liminf universality).
- C. Baier, M. Größer and N. Bertrand, [“Probabilistic ω-Automata”](https://doi.org/10.1145/2108242.2108243), *J. ACM* 59(1), 2012, Theorem 7.2 (positive Büchi emptiness) and proof of Corollary 8.2 (word-by-word duality on total automata).

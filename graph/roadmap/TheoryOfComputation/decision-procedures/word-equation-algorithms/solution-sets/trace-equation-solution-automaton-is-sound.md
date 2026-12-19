# The trace-equation solution automaton is sound

Following one transition backwards through its label sends every solution of the target extended equation to a solution of the source extended equation.

Let

$$
V=(W,B,\mathcal X,\rho,\theta,\mu)
\mathrel{\xrightarrow{h}}
V'=(W',B',\mathcal X',\rho',\theta',\mu')
$$

be a transition of the [trace-equation solution automaton](trace-equation-solution-automaton.md). If $V'$ has a $B'$-solution $\sigma'$, then $V$ has the $B$-solution $\sigma=h\sigma'$. Consequently, induction along an accepting path labelled $h_1,\ldots,h_m$, starting from the identity solution at its final state, produces a solution of the initial equation; its $i$-th recorded coordinate is the projection of $h_1\cdots h_m(c_i)$.

## Depends on

- [The trace-equation solution automaton](trace-equation-solution-automaton.md)

## Proof depends on

None.

## Sources

- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Lemma 2 in Section 4.2 ("Soundness")

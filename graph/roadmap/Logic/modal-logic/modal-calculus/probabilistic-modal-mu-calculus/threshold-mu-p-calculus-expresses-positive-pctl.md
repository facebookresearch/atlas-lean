# The threshold μp-calculus expresses positive-form PCTL

Every [positive-form PCTL state formula](positive-form-pctl-with-weak-until.md) translates to a closed qualitative formula of the [threshold μp-calculus](threshold-mu-p-calculus.md). Keep literals and commute with both Boolean connectives, using their qualitative constructors for state formulas. Use a fresh variable $X$ in each until clause, and put

$$\begin{aligned}
t(\mathbb P_J(\psi))&=[t(\psi)]_J,\\
t(\bigcirc\phi)&=\bigcirc t(\phi),\\
t(\phi_1\,\mathsf U\,\phi_2)&=\mu X.\bigl(t(\phi_2)\vee(t(\phi_1)\wedge\bigcirc X)\bigr),\\
t(\phi_1\,\mathsf W\,\phi_2)&=\nu X.\bigl(t(\phi_2)\vee(t(\phi_1)\wedge\bigcirc X)\bigr).
\end{aligned}$$

On every labeled countable, finitely branching [discrete-time Markov chain](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md) $M$, a state $s$ satisfies $\phi$ if and only if $\llbracket t(\phi)\rrbracket^M(s)=1$. The two until clauses use the same least- and greatest-fixed-point unfoldings as the encoding of CTL in the ordinary μ-calculus.

## Depends on

- [Discrete-time Markov chains](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md)
- [Positive-form PCTL with weak until on Markov chains](positive-form-pctl-with-weak-until.md)
- [The threshold μp-calculus](threshold-mu-p-calculus.md)

## Proof depends on

- [Qualitative μp-formulas have Boolean values](qualitative-mu-p-formulas-have-boolean-values.md)
- [Next-step probability on a discrete-time Markov chain](next-step-probability.md)
- [The until probability operator](until-probability-operator.md)
- [Until probability is the least fixed point](until-probability-is-the-least-fixed-point.md)
- [Invariance probability is the greatest fixed point](invariance-probability-is-the-greatest-fixed-point.md)
- [Cylinder probabilities](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/path-measure-cylinder.md)
- [Finite additivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)
- [Continuity of measures from below and from above](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)

## Sources

- P. Castro, C. Kilmurray and N. Piterman, “Tractable probabilistic μ-calculus that expresses probabilistic temporal logics”, *STACS 2015*, LIPIcs 30, pp. 211–223, [doi:10.4230/LIPIcs.STACS.2015.211](https://doi.org/10.4230/LIPIcs.STACS.2015.211), §2, pp. 212–213 (chain and PCTL conventions), §3, pp. 213–214 (μp-calculus), and §3.2, Lemma 3, p. 215 (translation and semantic preservation). The printed conjunction clause repeats $t(\phi_2)$; the translation here uses the homomorphic clause $t(\phi_1)\wedge t(\phi_2)$, consistent with the authors’ proof by induction, which takes the Boolean connectives directly ([authors’ extended copy](https://www.cse.chalmers.se/~piterman/publications/2015/CKP15.pdf), Appendix A, p. 14).

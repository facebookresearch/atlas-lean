# The Boolean modal μ-calculus embeds in the threshold μp-calculus

Let $M$ be a labeled countable, finitely branching [discrete-time Markov chain](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md) on $S$ and $K$ its underlying [Kripke model](../../kripke-semantics/kripke-model.md): $sRt$ if $P(s,t)>0$, and the valuation comes from the labels. Take a [modal μ-calculus formula](../mu-formula.md) $\varphi$ in the fragment without the primitive constants $\bot$ and $\top$, as in Castro, Kilmurray and Piterman. Write its de Bruijn binders and indices as named binders and corresponding variables when defining the translation, using distinct names for bound variables and for free indices.

Translate to the [threshold μp-calculus](threshold-mu-p-calculus.md) by retaining atoms, negated atoms and variables, commuting with $\vee$, $\wedge$, $\mu$ and $\nu$, and putting

$$p(\Diamond\psi)=[\bigcirc p(\psi)]_{>0},\qquad p(\Box\psi)=[\bigcirc p(\psi)]_{\ge1}.$$

For any environment $\rho$ assigning sets of states to the free variables, use their indicators $\chi_\rho(X)=\chi_{\rho(X)}$ as the quantitative environment on the corresponding variables. Then at every state $s$,

$$\llbracket p(\varphi)\rrbracket^{M}_{\chi_\rho}(s)=\chi_{\llbracket\varphi\rrbracket^K_\rho}(s),$$

where $\llbracket\varphi\rrbracket^K_\rho$ is the set of states [satisfying the Boolean formula](../sat.md). The translation can have the quantitative sort even when the input is closed: for example, it retains $\nu X.(p_1\wedge X)$ with its quantitative variable occurrence.

## Depends on

- [Discrete-time Markov chains](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Satisfaction in the modal μ-calculus](../sat.md)
- [The threshold μp-calculus](threshold-mu-p-calculus.md)

## Proof depends on

- [The μ formula denotes the least fixed point](../sat-mu-eq-lfp.md)
- [The ν formula denotes the greatest fixed point](../sat-nu-eq-gfp.md)
- [The least fixed point is the least pre-fixed point](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp-le.md)
- [Greatest fixed point of a monotone map, defined by post-fixed points](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)

## Sources

- P. Castro, C. Kilmurray and N. Piterman, “Tractable probabilistic μ-calculus that expresses probabilistic temporal logics”, *STACS 2015*, LIPIcs 30, pp. 211–223, [doi:10.4230/LIPIcs.STACS.2015.211](https://doi.org/10.4230/LIPIcs.STACS.2015.211), §2, pp. 212–213 (chains and their Kripke models, named syntax without $\bot$ and $\top$, and Boolean environments); §3.1, pp. 214–215 (recursive translation $p$ and Lemma 2). The [authors’ extended copy](https://www.cse.chalmers.se/~piterman/publications/2015/CKP15.pdf), Appendix A, p. 14, treats this by induction on the Boolean formula.

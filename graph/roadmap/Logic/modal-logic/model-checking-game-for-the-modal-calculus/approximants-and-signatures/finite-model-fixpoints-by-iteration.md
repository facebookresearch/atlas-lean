# On a Kripke model with $n$ worlds, fixpoint formulas are given by the iterates of their operator up to $n$

Let $M$ be a [Kripke model](../../kripke-semantics/kripke-model.md) whose set of worlds $W$ is finite, with $n$ elements, let $\rho$ be an environment assigning a set of worlds to each variable index, and let $\varphi$ be a [μ-calculus formula](../../modal-calculus/mu-formula.md). Write $F$ for the [fixed-point operator](../../modal-calculus/mu-op.md) of $\varphi$ under $\rho$, which sends a set of worlds $S$ to the set $[\![\varphi]\!]_{\rho[0 \mapsto S]}$ of worlds that [satisfy](../../modal-calculus/sat.md) $\varphi$ under the [extension](../../modal-calculus/extend-env.md) $\rho[0 \mapsto S]$ of $\rho$ by $S$, and write $F^k$ for the $k$-fold iterate of $F$, with $F^0$ the identity. Then

$$[\![\mu\varphi]\!]_\rho = \bigcup_{k=0}^{n} F^{k}(\emptyset), \qquad [\![\nu\varphi]\!]_\rho = \bigcap_{k=0}^{n} F^{k}(W).$$

## Remarks

The source states, in the notation of its logic, that the least fixpoint $\mu Z.\varphi(Z)$ is the disjunction of the iterates $\varphi^{\alpha}(\bot)$ over the ordinals $\alpha < \kappa$, and $\nu Z.\varphi(Z)$ the conjunction of the iterates $\varphi^{\alpha}(\top)$, where $\kappa$ is at worst $|S| + 1$ for a finite set $S$ of states (Bradfield and Stirling, §3.2, p. 7, paraphrased). It gives this bound as the case of a finite set of its bound for monotone maps on a powerset, stated on [the page on transfinite iteration](fixed-points-by-transfinite-iteration.md) (§3.2, pp. 6–7).

The page adds the restriction to Kripke models, which have one accessibility relation, and to the formulas of the [modal μ-calculus](../../modal-calculus/mu-formula.md) as defined here, whose variables are de Bruijn indices; the source works with labelled transition systems and named variables (§3.3–3.4, pp. 7–8).

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Formulas of the modal μ-calculus](../../modal-calculus/mu-formula.md)
- [Satisfaction in the modal μ-calculus](../../modal-calculus/sat.md)
- [Extending an environment under a binder](../../modal-calculus/extend-env.md)
- [The fixed-point operator of a formula](../../modal-calculus/mu-op.md)

## Proof depends on

- [The μ formula denotes the least fixed point](../../modal-calculus/sat-mu-eq-lfp.md)
- [The ν formula denotes the greatest fixed point](../../modal-calculus/sat-nu-eq-gfp.md)
- [Finite iteration computes the least fixed point](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/mem-lfp-fin-iff-lfp.md)
- [Finite iteration computes the greatest fixed point](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/mem-gfp-fin-iff-gfp.md)
- [Finset and predicate iterations from the bottom agree](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/mem-finset-iterate-iff.md)
- [Finset and predicate iterations from the top agree](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/mem-finset-iterate-univ-iff.md)
- [The least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)

## Sources

- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, Chapter 12, pp. 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the [authors' preprint](https://www.julianbradfield.org/Research/MLH-bradstir.pdf) of 15 November 2005, whose page numbers are used here: §3.2, pp. 6–7.

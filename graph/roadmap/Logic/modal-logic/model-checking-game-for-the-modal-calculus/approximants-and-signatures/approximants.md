# Approximants of the fixpoint formulas of the modal μ-calculus

Let $M$ be a [Kripke model](../../kripke-semantics/kripke-model.md) with set of worlds $W$, let $\rho$ be an environment assigning a set of worlds to each variable index, and let $\varphi$ be a [μ-calculus formula](../../modal-calculus/mu-formula.md), so that $\mu\varphi$ and $\nu\varphi$ bind the variable $0$ of $\varphi$. Write $F$ for the [fixed-point operator](../../modal-calculus/mu-op.md) of $\varphi$ under $\rho$: it sends a set of worlds $S$ to the set $[\![\varphi]\!]_{\rho[0 \mapsto S]}$ of worlds that [satisfy](../../modal-calculus/sat.md) $\varphi$ under the [extension](../../modal-calculus/extend-env.md) $\rho[0 \mapsto S]$ of $\rho$ by $S$. The approximants of $\mu\varphi$ under $\rho$ are the sets of worlds $\mu^{\alpha}\varphi$ and $\mu^{< \alpha}\varphi$, one of each for every ordinal $\alpha$, defined by simultaneous recursion on $\alpha$:

$$\mu^{< \alpha}\varphi = \bigcup_{\beta < \alpha} \mu^{\beta}\varphi, \qquad \mu^{\alpha}\varphi = F\bigl(\mu^{< \alpha}\varphi\bigr).$$

The approximants of $\nu\varphi$ under $\rho$ are defined dually:

$$\nu^{< \alpha}\varphi = \bigcap_{\beta < \alpha} \nu^{\beta}\varphi, \qquad \nu^{\alpha}\varphi = F\bigl(\nu^{< \alpha}\varphi\bigr),$$

where the intersection of no sets is $W$. In particular $\mu^{< 0}\varphi = \emptyset$ and $\nu^{< 0}\varphi = W$.

## Remarks

For each formula $\mu Z.\varphi$ of its calculus and each ordinal $\alpha$, the source introduces two new formulas, $\mu Z^{\alpha}.\varphi$ and $\mu Z^{< \alpha}.\varphi$, and defines their meaning through the equations above, by a recursion on $\alpha$ that treats both at once. It handles the approximants of a $\nu$-formula in the dual way, and it observes that $\mu Z^{< 0}.\varphi$ amounts to $\bot$ and $\nu Z^{< 0}.\varphi$ to $\top$ (Bradfield and Stirling, §3.4, p. 9, paraphrased).

The source's claims beyond the statement above. The source points out that most other work on the μ-calculus indexes the approximants differently, starting from $\bot$ at index $0$, so that the approximant of index $\alpha$ there is the source's $\mu Z^{< \alpha}.\varphi$ (§3.4, p. 9, paraphrased).

The page adds the restriction to Kripke models, which have one accessibility relation, and to the formulas of the [modal μ-calculus](../../modal-calculus/mu-formula.md) as defined here, whose variables are de Bruijn indices; the source works with labelled transition systems and named variables (§3.3–3.4, pp. 7–8).

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Formulas of the modal μ-calculus](../../modal-calculus/mu-formula.md)
- [Satisfaction in the modal μ-calculus](../../modal-calculus/sat.md)
- [Extending an environment under a binder](../../modal-calculus/extend-env.md)
- [The fixed-point operator of a formula](../../modal-calculus/mu-op.md)

## Proof depends on

None.

## Sources

- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, Chapter 12, pp. 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the [authors' preprint](https://www.julianbradfield.org/Research/MLH-bradstir.pdf) of 15 November 2005, whose page numbers are used here: §3.4, p. 9 (the approximants and the remark on the usual indexing), with the syntax of §3.3 and the semantics of §3.4, pp. 7–8.

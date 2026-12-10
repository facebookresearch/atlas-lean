# Right ends of supports in the convex order

In the notation of the page on [convex order for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md), let $\mu \preceq_C \nu$ with $\mu \ne 0$, and let $a = \sup \operatorname{spt}(\mu) \in\, ]-\infty, +\infty]$. Then $a \le \sup \operatorname{spt}(\nu)$, so exactly one of the following holds: $a = \sup \operatorname{spt}(\nu) = +\infty$; $a < \sup \operatorname{spt}(\nu)$, with $a$ finite and $\nu(]a, +\infty[) > 0$; or $a = \sup \operatorname{spt}(\nu) < +\infty$, that is, $\nu(]a, +\infty[) = 0$. In the last case $\nu(\{a\}) \ge \mu(\{a\})$. The corresponding statements hold for the left ends of the supports.

## Depends on

- [Convex order and martingale transport plans for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md)

## Proof depends on

- [Convex order and martingale transport plans for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md)

## Proof

If $a' < a$, then $\mu$ charges $]a', +\infty[$, so $0 < \int (x - a')^+\,d\mu \le \int (x - a')^+\,d\nu$ and $\nu$ charges $]a', +\infty[$; hence $a \le \sup \operatorname{spt}(\nu)$, which gives the three cases. In the last case both measures are concentrated on $]-\infty, a]$, and for $\varepsilon > 0$ the convex function $(x - a + \varepsilon)^+$ gives

$$\varepsilon\, \mu(\{a\}) \le \int (x - a + \varepsilon)^+\,d\mu \le \int (x - a + \varepsilon)^+\,d\nu \le \varepsilon\, \nu(]a - \varepsilon, a]),$$

so $\mu(\{a\}) \le \nu(]a - \varepsilon, a])$, and letting $\varepsilon \downarrow 0$ gives $\mu(\{a\}) \le \nu(\{a\})$. The left ends follow by applying this to the images under $x \mapsto -x$.

The source derives the inequality between the atoms from the existence of a martingale transport plan; this page uses the convex functions $(x - a + \varepsilon)^+$ directly.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 5, Lemma 5.1 and its proof.

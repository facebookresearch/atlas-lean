# Is the irrationality exponent of pi two?

Among positive real numbers $\nu$, consider those for which infinitely many rationals $r$, in
reduced form with positive denominator $\operatorname{den}(r)\ge2$, satisfy

$$
0\lt |\pi-r|\lt \operatorname{den}(r)^{-\nu}.
$$

This is the statement that the supremum of these $\nu$ is $2$. There is no assertion that an exponent exactly $2$ is excluded,
and this is not a convergence claim about the Flint–Hills series.

Zeilberger and Zudilin define the irrationality measure of a number $x$ as "the smallest number $\mu$ such that $\left| x - \frac{p}{q} \right| \gt \frac{1}{q^{\mu+\epsilon}}$ holds for any $\epsilon \gt 0$ and all integers $p$ and $q$ with sufficiently large $q$", write that "the exact irrationality measure of $\pi$ is unknown", and prove that it "is at most 7.103205334137..." (Introduction and abstract). Waldschmidt poses the question: "One expects that for any $\epsilon \gt 0$ there are constants $C(\epsilon) \gt 0$ and $C'(\epsilon) \gt 0$ such that $\left|\log 2 - \frac{p}{q}\right| \gt \frac{C(\epsilon)}{q^{2+\epsilon}}$ and $\left|\pi - \frac{p}{q}\right| \gt \frac{C'(\epsilon)}{q^{2+\epsilon}}$ hold for any $p/q \in \mathbb{Q}$" (Section 2.3, p. 265). A 2026 preprint claims a proof of the statement: OpenAI, "The irrationality exponent of π is 2", writes "We prove the conjecture that the irrationality exponent of π is 2" (abstract) and states as its Theorem 1.1 "The irrationality exponent of π is 2" (Section 1).

## Proof depends on

- [Eventual lower bound](pi-rational-approximation-eventual-lower-bound.md)

## Expansion

A plan for a statement that no refereed source proves.

Use the integer-denominator upper-exponent bound to rule out an infinite set of reduced approximants for any $\nu>2$: handle bounded denominators and finitely many numerators at each such denominator. For the other direction use the infinitely-many-approximants theorem for irrational numbers and irrationality of $\pi$.

## Sources

- M. Waldschmidt, "Open Diophantine problems", *Moscow Mathematical Journal* 4(1) (2004), 245–305, <https://doi.org/10.17323/1609-4514-2004-4-1-245-305>, Section 2.3, p. 265.
- D. Zeilberger and W. Zudilin, "The irrationality measure of $\pi$ is at most 7.103205334137...", *Moscow Journal of Combinatorics and Number Theory* 9(4) (2020), <https://doi.org/10.2140/moscow.2020.9.407>, abstract and Introduction. Preprint version: arXiv:1912.06345.
- OpenAI, "The irrationality exponent of π is 2", preprint, September 24, 2026, abstract and Theorem 1.1 (Section 1), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf>.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.

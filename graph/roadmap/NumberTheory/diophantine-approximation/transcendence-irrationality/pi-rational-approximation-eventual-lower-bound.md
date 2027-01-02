# Do rational approximations to pi have eventual lower bounds for every exponent above two?

This is the statement that for each real $\nu\gt 2$ there exists an integer $Q\ge2$ such that for every pair of integers $p,q$
with $q\ge Q$,

$$
|\pi-p/q|\ge q^{-\nu}.
$$

Here $q$ is positive and the fraction need not be reduced. The cutoff may depend on $\nu$ but not
on the numerator.

Zeilberger and Zudilin define the irrationality measure of a number $x$ as "the smallest number $\mu$ such that $\left| x - \frac{p}{q} \right| \gt \frac{1}{q^{\mu+\epsilon}}$ holds for any $\epsilon \gt 0$ and all integers $p$ and $q$ with sufficiently large $q$", write that "the exact irrationality measure of $\pi$ is unknown", and prove that it "is at most 7.103205334137..." (Introduction and abstract). Waldschmidt poses the question: "One expects that for any $\epsilon \gt 0$ there are constants $C(\epsilon) \gt 0$ and $C'(\epsilon) \gt 0$ such that $\left|\log 2 - \frac{p}{q}\right| \gt \frac{C(\epsilon)}{q^{2+\epsilon}}$ and $\left|\pi - \frac{p}{q}\right| \gt \frac{C'(\epsilon)}{q^{2+\epsilon}}$ hold for any $p/q \in \mathbb{Q}$" (Section 2.3, p. 265). A 2026 preprint claims a proof of the statement: OpenAI, "The irrationality exponent of π is 2", states as its Theorem 1.1 "The irrationality exponent of π is 2. More precisely, for every real $\nu \gt 2$, there is an integer $Q(\nu)$ such that $\left|\pi - \frac{p}{q}\right| \ge q^{-\nu}$ ($p \in \mathbb{Z}$, $q \in \mathbb{Z}$, $q \ge Q(\nu)$)" (Section 1).

## Expansion

This outline follows the argument of a 2026 preprint, which is unrefereed.

Decompose the admissible interpolation matrix estimates and their nondegeneracy, then turn them into the eventual integer-denominator lower bound. Preserve the order of the exponent and cutoff quantifiers.

## Sources

- M. Waldschmidt, "Open Diophantine problems", *Moscow Mathematical Journal* 4(1) (2004), 245–305, <https://doi.org/10.17323/1609-4514-2004-4-1-245-305>, Section 2.3, p. 265.
- D. Zeilberger and W. Zudilin, "The irrationality measure of $\pi$ is at most 7.103205334137...", *Moscow Journal of Combinatorics and Number Theory* 9(4) (2020), <https://doi.org/10.2140/moscow.2020.9.407>, abstract and Introduction. Preprint version: arXiv:1912.06345.
- OpenAI, "The irrationality exponent of π is 2", preprint, September 24, 2026, Theorem 1.1 (Section 1), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf>.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.

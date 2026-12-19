# Length bound for the graded pieces of a parameter ideal

**Lemma (Stacks Project, proof of Proposition 10.60.9; proof of Lemma 10.60.8 in dimension one).** Let $(R,\mathfrak m)$ be a Noetherian local ring of dimension $d\geq 1$. Let $x_1,\ldots,x_d$ be a system of parameters and put $I=(x_1,\ldots,x_d)$. For every integer $n\geq 0$,

$$
\operatorname{length}_R(I^n/I^{n+1})\leq \binom{n+d-1}{d-1}\operatorname{length}_R(R/I).
$$

## Depends on

- [System of parameters of a Noetherian local ring](system-of-parameters.md)
- [Length of a module](module-length.md)

## Remarks

- In the proof of Proposition 10.60.9, each degree-$n$ monomial in the parameters gives a map from $R/I$ to $I^n/I^{n+1}$ by multiplication. Together these maps are surjective, so the length of the target is at most the number of monomials times the length of $R/I$. In dimension one the single monomial is $x_1^n$, as in the proof of Lemma 10.60.8.
- Since $I$ is an ideal of definition, $R/I$ has finite length by the observation immediately following Definition 10.59.1.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.60 (Dimension), proofs of Lemma 10.60.8 and Proposition 10.60.9, <https://stacks.math.columbia.edu/tag/00KD>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.59 (Noetherian local rings), paragraph immediately following Definition 10.59.1, <https://stacks.math.columbia.edu/tag/00K4>.

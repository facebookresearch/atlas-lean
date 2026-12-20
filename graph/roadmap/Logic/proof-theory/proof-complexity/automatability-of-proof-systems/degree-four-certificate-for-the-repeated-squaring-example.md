# A small degree-four certificate for O’Donnell’s non-Boolean example

**Theorem (degree-four upper bound).** For O’Donnell’s [system (K) with box constraints](sos-bit-complexity.md), there exists a degree-at-most-four sum-of-squares certificate of $p_n=\sum_i x_i-2y_1\ge0$ of polynomial bit complexity in $n$. Raghavendra and Weitz state this for the earlier, non-Boolean instance. The bound is existential; it does not apply to all certificates or to every explicitly bounded input.

## Depends on

- [Sum-of-squares certificate and total degree](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md) and O’Donnell’s system (K).
- [Exponential bit length for degree-two certificates in the repeated-squaring example](sos-bit-complexity.md): defines O’Donnell’s system (K) with box constraints and the polynomial $p_n=\sum_{i=1}^n x_i-2y_1$.

## Proof depends on

- The cited passage states existence but supplies no polynomial identity there. The expansion gives an independent witness using only the equality constraints.

## Expansion

**Derived here.** In the equality-multiplier convention, let $e_i=x_i^2-x_i$ and $f_i=2x_i y_i-y_i$. The identity $(2x-1)(2xy-y)-4y(x^2-x)=y$ gives

$$p_n=\sum_i x_i^2-\sum_i e_i-2(2x_1-1)f_1+8y_1 e_1.$$

The first sum is a sum of squares, and the remaining summands are equality multiples. Each has total degree at most three; neither a Boolean axiom for $y_i$ nor a box multiplier is needed. Listing the terms and multiplier coefficients sparsely uses $O(n)$ terms with bounded integer coefficients and $O(\log(n+1))$ bits per variable index. Thus this witness has polynomial bit length and improves the degree bound to three in this convention. The explicit identity and the improvement are not statements of Raghavendra and Weitz.

## Sources

- P. Raghavendra and B. Weitz, [“On the bit complexity of sum-of-squares proofs”](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, §1.1 p. 80:3 and the opening of §5 pp. 80:9–10, for the small degree-four certificate in the earlier example. The degree-four observation is stated there.
- R. O’Donnell, [“SOS is not obviously automatizable, even approximately”](https://doi.org/10.4230/LIPIcs.ITCS.2017.59), ITCS 2017, §2, system (K) and the objective $p_n$.

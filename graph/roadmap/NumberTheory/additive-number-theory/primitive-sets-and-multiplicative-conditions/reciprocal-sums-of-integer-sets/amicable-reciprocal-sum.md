# Reciprocal sum of amicable numbers

Let $\mathcal A$ be the set of positive integers that belong to an amicable pair. Then the series of real reciprocals indexed by $\mathcal A$ converges and satisfies

$$
\sum_{n\in\mathcal A}\frac1n<215.
$$

Each member contributes once, so both members of each pair contribute. Perfect numbers are excluded because the members of an amicable pair must be distinct. No infinitude assumption is needed.

## Depends on

- [Amicable pairs and their members](amicable-pair-data.md).

## Proof depends on

- [Reciprocal bound for the earlier amicable cases](amicable-prior-cases-bound.md).
- [Reciprocal bound for the final amicable congruence class](amicable-final-congruence-class.md).

The source's bounds for the sets of members behind these two estimates have their own pages:

- [Reciprocal sum of the amicable numbers in $\mathcal A_0$](amicable-reciprocal-sum-proof/a0-reciprocal-sum.md)
- [Amicable pairs with a member in $\mathcal A_1$](amicable-reciprocal-sum-proof/a1-pairs-reciprocal-sum.md)
- [Amicable pairs with a member in $\mathcal A_2$](amicable-reciprocal-sum-proof/a2-pairs-reciprocal-sum.md)
- [Amicable pairs in $\mathcal A_3$](amicable-reciprocal-sum-proof/a3-pairs-reciprocal-sum.md)
- [Even amicable numbers of moderate size](amicable-reciprocal-sum-proof/even-amicables-of-moderate-size.md)
- [Amicable pairs with a member in $\mathcal A_4$](amicable-reciprocal-sum-proof/a4-pairs-reciprocal-sum.md)
- [Amicable pairs with a member in $\mathcal A_5$](amicable-reciprocal-sum-proof/a5-pairs-reciprocal-sum.md)
- [Amicable pairs with a member in $\mathcal A_6$](amicable-reciprocal-sum-proof/a6-pairs-reciprocal-sum.md)
- [Amicable pairs with a member in $\mathcal A_7$](amicable-reciprocal-sum-proof/a7-pairs-reciprocal-sum.md)

Every amicable number has a unique partner. Regrouping the nonnegative terms by unordered pair therefore preserves the sum. The earlier-case and final-class bounds together give a total less than $204.267+9.879=214.146<215$. The same estimates bound every finite subsum and hence also establish convergence.

## Remarks

Qualitative convergence also follows from Pomerance's counting estimate. If $A(x)$ counts the members of $\mathcal A$ not exceeding the real number $x$, then for some $C>0$ and all sufficiently large $x$,

$$
A(x)\le Cx\exp\bigl(-(\log x)^{1/3}\bigr).
$$

Partial summation reduces the tail to a boundary term tending to zero and an integral bounded by a constant times $\int_1^\infty \exp(- (\log t)^{1/3})\,dt/t$. The substitution $v=(\log t)^{1/3}$ makes this integral finite. This argument does not give the numerical bound $215$.

For odd amicable numbers of moderate size with odd partners, expand Proposition 3.5 of
Nguyen and Pomerance for integers $K \ge 50$, including the numerical evaluation of the
Euler product (3.11) at $j=18$ and $j=44$. The proof gives $0.023773(K+1.28)$. Since
$0.023773\cdot1.28=0.03042944$, this yields the upper bound $0.023773K+0.031$,
not the smaller allowance $0.030$ in the printed statement.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of Computation 88 (2019), 1503–1526, Theorem 1.1 (p. 1503) and §5 (pp. 1523–1525): <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
- Jonathan Bayless and Dominic Klyve, *On the Sum of Reciprocals of Amicable Numbers*, INTEGERS 11A (2011), Article 5, §1.1, equations (1)–(2) (p. 2), reproducing Pomerance's counting bound and its convergence consequence: <https://math.colgate.edu/~integers/a3.5int2009/a3.5int2009.pdf>.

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

Every amicable number has a unique partner. Regrouping the nonnegative terms by unordered pair therefore preserves the sum. The earlier-case and final-class bounds together give a total less than $204.267+9.879=214.146<215$. The same estimates bound every finite subsum and hence also establish convergence.

## Remarks

Qualitative convergence also follows from Pomerance's counting estimate. If $A(x)$ counts the members of $\mathcal A$ not exceeding the real number $x$, then for some $C>0$ and all sufficiently large $x$,

$$
A(x)\le Cx\exp\bigl(-(\log x)^{1/3}\bigr).
$$

Partial summation reduces the tail to a boundary term tending to zero and an integral bounded by a constant times $\int_1^\infty \exp(- (\log t)^{1/3})\,dt/t$. The substitution $v=(\log t)^{1/3}$ makes this integral finite. This argument does not give the numerical bound $215$.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of Computation 88 (2019), 1503–1526, Theorem 1.1 (p. 1503) and §5 (pp. 1523–1525): <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
- Jonathan Bayless and Dominic Klyve, *On the Sum of Reciprocals of Amicable Numbers*, INTEGERS 11A (2011), Article 5, §1.1, equations (1)–(2) (p. 2), reproducing Pomerance's counting bound and its convergence consequence: <https://math.colgate.edu/~integers/a3.5int2009/a3.5int2009.pdf>.

# Finite unseen-count law

For all $n$, $t$ and $m$,
$\Pr(M=m)=\sum_{j=0}^{n}\binom nj\bigl(\tfrac{n-j}{n}\bigr)^t\binom jm(-1)^{j-m}$, where $\Pr(M=m)$
is `missed n t m`: for $n\ge1$, the probability that $t$ independent uniform requests among $n$
labels leave exactly $m$ labels unrequested. The quotient $(n-j)/n$ is read with division by zero
equal to zero, so at $n=0$ that quotient is $0$.

## Sources

- derived here by inclusion–exclusion over sets of unrequested labels. Levin–Peres–Wilmer §§2.2, 6.5 give the coupon interpretation, not this formalization.

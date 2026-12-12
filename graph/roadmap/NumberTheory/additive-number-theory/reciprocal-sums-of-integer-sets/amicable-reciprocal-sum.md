# Reciprocal sum of amicable numbers

Write $s(n)=\sum_{d\mid n,\ d<n}d$ for the sum of the positive proper
divisors of $n$. Let $\mathcal A$ consist of the positive integers $n$
for which there is a positive integer $m\ne n$ with $s(n)=m$ and $s(m)=n$.
Then

$$
\sum_{n\in\mathcal A}\frac1n
$$

converges, and its sum is less than $215$. Both members of each amicable
pair contribute, each once. Perfect numbers are not included: the partner
must be distinct. No infinitude assumption about amicable pairs is needed.

## Depends on

- [Amicable numbers](../../arithmetic-functions/perfect-numbers/amicable-numbers.md)

## Proof depends on

- [Reciprocal sum of the amicable numbers in $\mathcal A_0$](amicable-reciprocal-sum-proof/a0-reciprocal-sum.md)
- [Amicable pairs with a member in $\mathcal A_1$](amicable-reciprocal-sum-proof/a1-pairs-reciprocal-sum.md)
- [Amicable pairs with a member in $\mathcal A_2$](amicable-reciprocal-sum-proof/a2-pairs-reciprocal-sum.md)
- [Amicable pairs in $\mathcal A_3$](amicable-reciprocal-sum-proof/a3-pairs-reciprocal-sum.md)
- [Even amicable numbers of moderate size](amicable-reciprocal-sum-proof/even-amicables-of-moderate-size.md)
- [Amicable pairs with a member in $\mathcal A_4$](amicable-reciprocal-sum-proof/a4-pairs-reciprocal-sum.md)
- [Amicable pairs with a member in $\mathcal A_5$](amicable-reciprocal-sum-proof/a5-pairs-reciprocal-sum.md)
- [Amicable pairs with a member in $\mathcal A_6$](amicable-reciprocal-sum-proof/a6-pairs-reciprocal-sum.md)
- [Amicable pairs with a member in $\mathcal A_7$](amicable-reciprocal-sum-proof/a7-pairs-reciprocal-sum.md)
- [The remaining large amicable numbers](amicable-reciprocal-sum-proof/remaining-large-amicables.md)

Nguyen and Pomerance prove the bound by adding contributions (§§3–5, ending on p. 1525). The linked
bounds add to less than $178.297$. The remaining contribution is that of the odd amicable numbers below
$e^{1500}$, together with the odd amicable numbers $n$ in $(e^{1500}, e^{5000})$ for which
$h(n) > 2.5$ or $h(n') > 2.5$, where $h(n) = \sigma(n)/n$ and $n'$ is the partner of $n$. Their
Proposition 3.5, taken at $K = 1500$ in its first inequality and at $K = 5000$ in its second, bounds
these two sums by $0.023773 \cdot 1500 + 0.030 = 35.6895$ and
$3.777 \cdot 10^{-5} \cdot 5000 + 5 \cdot 10^{-5} = 0.1889$, together $35.8784$; Nguyen and Pomerance
print $35.849$ for this step, at (3.12). The sum is therefore less than
$178.297 + 35.8784 = 214.1754 < 215$.

The odd-amicable step is specified under Expansion.

## Expansion

This node is still to be broken down. The odd amicable numbers of moderate size rest on Proposition 3.5
of Nguyen and Pomerance, for every integer $K \ge 50$, whose proof evaluates the Euler product (3.11)
numerically (at $j = 18$ and $j = 44$). A good expansion states Proposition 3.5 as its own page, with
that computation, checking its first constant (the proof as printed gives $0.023773(K + 1.28)$, the
statement $0.023773K + 0.030$), and then the step above with the recomputed value at $K = 1500$ and
$K = 5000$ in place of the printed $35.849$.
For qualitative convergence, expand Pomerance's counting bound and its
partial-summation consequence.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable
  numbers*, Mathematics of Computation 88 (2019), 1503–1526, Theorem 1.1;
  the introduction also attributes qualitative convergence to Pomerance
  (1981): <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
- Jonathan Bayless and Dominic Klyve, *On the Sum of Reciprocals of Amicable
  Numbers*, INTEGERS 11A (2011), Article 5, §1 (definition and convergence):
  <https://math.colgate.edu/~integers/a3.5int2009/a3.5int2009.pdf>.

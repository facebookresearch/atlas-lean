# Reciprocal sums of multiples coprime to a modulus in a block (Nguyen–Pomerance, Lemma 2.3)

Let $u$ be a positive integer, let $\mathcal S$ be a set of positive integers each coprime to $u$, and let
$z > 0$ be a real number. Write $\varphi$ for Euler's function and $\omega(u)$ for the number of
distinct prime divisors of $u$. Then

$$
\sum_{\substack{z < n \le ez \\ s \mid n \text{ for some } s \in \mathcal S \\ \gcd(n, u) = 1}} \frac{1}{n}
< \frac{\varphi(u)}{u} \sum_{\substack{s \in \mathcal S \\ s \le ez}} \frac{1}{s}
+ \frac{2^{\omega(u)} (1 + 1/e)}{z} \, \#\{s \in \mathcal S : s \le ez\},
$$

where $e$ is the base of the natural logarithm.

## Depends on

All terminology is defined in the statement.

## Proof depends on

Nguyen and Pomerance bound the sum on $m$ in the display (2.1) of their proof of Lemma 2.2 with their
Corollary 2.1, which follows from their Lemma 2.1, the bound $\lvert \sum_{n \le x} 1/n - \log x - \gamma \rvert < 1/x$ for $x > 0$
(Nguyen and Pomerance, Lemma 2.1 and Corollary 2.1, p. 1504; Lemma 2.2 and (2.1), pp. 1504–1505).

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Lemma 2.3 and its
  proof, p. 1505, with Lemma 2.1 and Corollary 2.1, p. 1504, and Lemma 2.2 and (2.1), pp. 1504–1505.
  Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.

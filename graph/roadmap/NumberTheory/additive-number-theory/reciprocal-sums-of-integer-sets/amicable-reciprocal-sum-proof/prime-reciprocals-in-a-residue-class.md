# Reciprocal sum of the primes in a residue class

Let $a$ and $m$ be coprime integers with $m > 0$, let $\varphi$ be Euler's totient function, and let
$A$ and $B$ be real numbers with $m < A < B$. Then

$$
\sum_{\substack{A < p \le B \\ p \equiv a \ (\mathrm{mod}\ m)}} \frac{1}{p}
< \frac{2}{\varphi(m) \log(B/m)} + \frac{2}{\varphi(m)} \bigl( \log\log(B/m) - \log\log(A/m) \bigr),
$$

where $p$ runs over the primes and $\log$ is the natural logarithm.

## Depends on

All terminology is defined in the statement.

## Proof depends on

The upper bound for primes in arithmetic progressions is specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance derive the bound by partial summation from
the inequality $\pi(x; m, a) < 2x/(\varphi(m) \log(x/m))$ for $x > m$, where $\pi(x; m, a)$ counts the
primes $p \le x$ with $p \equiv a \pmod m$: the Brun–Titchmarsh inequality in the form of Montgomery
and Vaughan, their reference [14], which they cite without proof. A good expansion states that
inequality as a cited input and carries out the partial summation.

## Remarks

[The Brun–Titchmarsh inequality](../../../distribution-of-primes/primes-in-progressions/brun-titchmarsh-theorem/brun-titchmarsh.md)
states the non-strict bound $\pi(X; q, a) \le 2X/(\varphi(q)\log(X/q))$ for natural numbers $X$ with
$1 \le q < X$; the input here is the strict bound for real $x > m$.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Lemma 2.8 (its
  second assertion) and its proof, p. 1507. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.

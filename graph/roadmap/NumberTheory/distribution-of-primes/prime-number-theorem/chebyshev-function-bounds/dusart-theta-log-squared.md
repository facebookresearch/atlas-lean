# Dusart's inverse-square logarithmic bounds for Chebyshev's theta function

Let $\vartheta(x)=\sum_{p\le x}\ln p$, where $p$ ranges over primes and $\ln$
is the natural logarithm. For each pair $(\eta,x_k)$ in the following table
with $k=2$, the proof target is that every real $x\ge x_k$ satisfies

$$
|\vartheta(x)-x| < \frac{\eta x}{(\ln x)^2}.
$$

$$
\begin{array}{r|r}
\eta & x_k \\ \hline
3.965 & 2 \\
0.2 & 3\,594\,641 \\
0.05 & 122\,568\,683 \\
0.01 & 7\,713\,133\,853
\end{array}
$$

## Depends on

- [Prime number](../../../primes-primality/prime-number.md)

## Proof depends on

- [Verification of the Riemann hypothesis to height $3\,000\,175\,332\,800$](../../../zeta-l-functions/riemann-zeta/zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/platt-trudgian-rh-to-height.md)
- [A zero-free region for the Riemann zeta function with constant $5.69693$](../../../zeta-l-functions/riemann-zeta/zeros-and-the-riemann-hypothesis/zero-free-regions-for-the-riemann-zeta-function/kadiri-zero-free-region-refined.md)
- [A bound for $\vartheta$ and $\psi$ from a zero-free region](../error-term-in-the-prime-number-theorem/dusart2016-tail-theorem.md)

## Expansion

- Give the $\psi$ column of Dusart's Table 6.3 a page: for each listed $b$ and
  corresponding $\varepsilon_b$, the target is $|\psi(x)-x|<\varepsilon_b x$
  for $x\ge e^b$, where $\psi(x)=\sum_{p^m\le x}\ln p$ sums over primes $p$
  and integers $m\ge 1$. Record the explicit zero-free region and the verification
  of the Riemann hypothesis for the first $10^{13}$ nontrivial zeros as inputs.
  Distinguish this zero count from the height in the linked verification.
- Add pages for the bounds on $\psi-\vartheta$ and $\vartheta$ in Dusart's
  Propositions 3.1 and 3.2, Lemma 3.3 and Proposition 5.1. Include their inputs
  from Rosser and Schoenfeld (1962), Theorems 13, 19 and 24 (not read; unverified),
  and Schoenfeld (1976), pp. 358 and 360 (not read; unverified).

## Sources

- P. Dusart, [*Estimates of Some Functions Over Primes without R.H.*][dusart2010estimates],
  preprint, arXiv:1002.0442v1 (2010), Theorem 5.2, first table, $k=2$, p. 4;
  proof, p. 5; §1, pp. 1–2; §3 and Proposition 5.1,
  pp. 3–4; Table 6.3, p. 15.
- J. B. Rosser and L. Schoenfeld, [*Approximate formulas for some functions of prime numbers*][rosser1962approximate],
  *Illinois Journal of Mathematics* 6 (1962), Theorems 13, 19 and 24 (not read; unverified).
- L. Schoenfeld, [*Sharper bounds for the Chebyshev functions $\theta(x)$ and $\psi(x)$. II*][schoenfeld1976sharper],
  *Mathematics of Computation* 30 (1976), table on p. 358 and bound on p. 360 (not read; unverified).

[dusart2010estimates]: https://arxiv.org/abs/1002.0442v1
[rosser1962approximate]: https://projecteuclid.org/euclid.ijm/1255631807
[schoenfeld1976sharper]: https://www.ams.org/journals/mcom/1976-30-134/S0025-5718-1976-0457374-X/

# Santha–Vazirani: quasi-random sequences from semi-random sources

Santha and Vazirani introduced semi-random sources and proved that no deterministic function extracts an unbiased bit from them, although such sources suffice to simulate randomized algorithms.

**Theorem (Santha–Vazirani, 1986).** For $0 < \delta \le 1/2$, a sequence of random bits $X_1, X_2, \dots, X_n$ is a $\delta$-semi-random source if $\delta \le \Pr[X_i = 1 \mid X_1, \dots, X_{i-1}] \le 1 - \delta$ for all $i$ and all prefixes. For every $\delta < 1/2$, $n$ and every function $f : \{0,1\}^n \to \{0,1\}$ there is a $\delta$-semi-random source $X$ with $\Pr[f(X) = 1] \le \delta$ or $\Pr[f(X) = 1] \ge 1 - \delta$. On the other hand, $\mathrm{BPP}$ algorithms can be simulated in polynomial time with access to $O(\log n)$ independent $\delta$-semi-random sources for every constant $\delta > 0$.

## Expansion

The impossibility is shown by an adversary that, bit by bit, biases each bit towards the value that increases the probability of the majority outcome of $f$, keeping the conditional probabilities within $[\delta, 1 - \delta]$; an inductive bound on the resulting bias gives the claim. The positive result XORs bits from several independent semi-random sources: the parity of bits from $k$ independent $\delta$-semi-random sources is $(1/2 - (1 - 2\delta)^k/2)$-semi-random, which approaches unbiased exponentially fast in $k$.

Key unstated prerequisites needed before this node is ready for formalization:

- The Santha–Vazirani (semi-random) source model.
- Bias of the XOR of independent biased bits.

## Depends on

None.

## Proof depends on

- [Leftover hash lemma as a strong extractor](../derandomization/leftover-hash-lemma-as-a-strong-extractor.md)

## Sources

- M. Santha and U. V. Vazirani, "Generating quasi-random sequences from semi-random sources", Journal of Computer and System Sciences 33(1) (1986), 75–87, [doi:10.1016/0022-0000(86)90044-9](https://doi.org/10.1016/0022-0000%2886%2990044-9) (main theorem, stated in the abstract and Section 1).

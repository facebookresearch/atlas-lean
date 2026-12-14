# Next-bit unpredictability against circuits implies pseudorandomness

If no small circuit predicts any bit of a random string from the bits before it with advantage more than $\varepsilon$, then no circuit of the same size distinguishes the string from uniform with advantage more than $m\varepsilon$, where $m$ is its length. This is the nonuniform, size-preserving form of [Yao's next-bit theorem](../../../ComputerScience/cryptography/security-games/computational-indistinguishability-of-ensembles/yao-next-bit-theorem.md).

Circuits are Boolean circuits with AND and OR gates of fan-in two, with negations, and with the constants 0 and 1 available as inputs; the *size* of a circuit is its number of AND and OR gates, so inputs, negations and constants are free. A *probabilistic* circuit also reads independent uniformly random bits besides its inputs.

**Theorem.** Let $m \ge 1$ and $t$ be integers, let $\varepsilon \in [0, 1]$, and let $X = (X_1, \dots, X_m)$ be a random variable on $\{0,1\}^m$. Suppose that $X$ is *$(t, \varepsilon)$ next-bit unpredictable*: for every $i \in \{1, \dots, m\}$ and every probabilistic circuit $P$ of size at most $t$ with $i - 1$ inputs,

$$
\Pr[P(X_1 \cdots X_{i-1}) = X_i] \le \tfrac12 + \varepsilon,
$$

the probability being over $X$ and the random bits of $P$. Then every circuit $T$ of size at most $t$ with $m$ inputs satisfies

$$
\bigl|\Pr[T(X) = 1] - \Pr[T(U_m) = 1]\bigr| \le m \varepsilon,
$$

where $U_m$ is uniform on $\{0,1\}^m$.

## Depends on

None.

## Proof depends on

- [Next-bit predictors and distinguishers: exact transfer and the positional sum bound](../../../ComputerScience/cryptography/security-games/computational-indistinguishability-of-ensembles/predictor-distinguisher-correspondence.md)

## Proof outline

For a test $T$ with advantage more than $m\varepsilon$, which may be taken positive after negating $T$, the hybrids $H_i = X_1 \cdots X_i U_{i+1} \cdots U_m$ give an $i$ with $\Pr[T(H_i) = 1] - \Pr[T(H_{i-1}) = 1] > \varepsilon$. The predictor that completes $x_1 \cdots x_{i-1}$ with random bits $u_i, \dots, u_m$ and outputs $u_i$ if $T$ accepts and its complement otherwise then succeeds with probability more than $\frac12 + \varepsilon$. Fixing its random bits keeps that advantage, and what remains is $T$ with some inputs fixed and possibly a negated output, so its size is at most that of $T$.

## Expansion

This page becomes ready once:

- Boolean circuits with fan-in-two AND and OR gates, free negations and the free constants 0 and 1, their size as the number of AND and OR gates, and probabilistic circuits that read random bits (statement prerequisite; not yet stated)

The nearby pages [Circuit complexity of a Boolean function and truth tables](../../circuit-complexity/minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md) and the [Boolean circuits](../../circuit-complexity/boolean-circuits/README.md) folder use a different size measure, which counts every gate, NOT gates included, so they do not supply this model.

## Sources

- S. P. Vadhan, *Pseudorandomness*, *Foundations and Trends in Theoretical Computer Science* 7(1–3):1–336 (volume dated 2011, published 2012), doi:[10.1561/0400000010](https://doi.org/10.1561/0400000010); [published version](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf): the measure of circuit size after Definition 7.1 (p. 214), fan-in two for the gates of usual Boolean circuits and the constants 0 and 1 among the input gates in Definition 7.26 (p. 236), Definition 7.15 (p. 227), and the second implication of Proposition 7.16 with its proof (pp. 227–229).

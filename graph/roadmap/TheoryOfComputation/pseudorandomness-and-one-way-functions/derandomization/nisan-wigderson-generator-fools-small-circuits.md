# The Nisan–Wigderson generator fools small circuits

If no small circuit computes $f$ noticeably better than a coin flip, the Nisan–Wigderson generator based on $f$ and a design fools all slightly smaller circuits.

Circuits are Boolean circuits with AND and OR gates of fan-in two and with negations; the *size* of a circuit is its number of AND and OR gates, so inputs and negations are free. A *probabilistic* circuit also reads independent uniformly random bits besides its inputs. $U_k$ denotes a uniformly random element of $\{0,1\}^k$.

**Theorem.** Let $\ell, n, m$ be positive integers, $a \ge 0$ and $s$ integers, and $\varepsilon \in [0, 1]$. Let $S_1, \dots, S_m \subseteq \{1, \dots, \ell\}$ be an $(\ell, n, a)$-design: $|S_i| = n$ for every $i$ and $|S_i \cap S_j| \le a$ for $i \ne j$. Let $f : \{0,1\}^n \to \{0,1\}$ be such that every probabilistic circuit $A$ of size at most $s$ with $n$ inputs satisfies

$$
\Pr[A(U_n) = f(U_n)] \le \tfrac12 + \tfrac{\varepsilon}{m},
$$

the probability being over $U_n$ and the random bits of $A$. Let $\mathrm{NW}^f : \{0,1\}^\ell \to \{0,1\}^m$ be the [Nisan–Wigderson generator](nisan-wigderson-generator-construction.md) based on $f$ and $S_1, \dots, S_m$, and let $t = s - m \cdot a \cdot 2^a$. Then every circuit $T$ of size at most $t$ with $m$ inputs satisfies

$$
\bigl|\Pr[T(\mathrm{NW}^f(U_\ell)) = 1] - \Pr[T(U_m) = 1]\bigr| \le \varepsilon .
$$

## Depends on

- [Nisan–Wigderson generator](nisan-wigderson-generator-construction.md)
- [Combinatorial design](is-design.md)

## Proof depends on

- [Next-bit unpredictability against circuits implies pseudorandomness](next-bit-unpredictability-implies-pseudorandomness.md)

## Expansion

This page becomes ready once:

- Boolean circuits with fan-in-two AND and OR gates and free negations, their size as the number of AND and OR gates, and probabilistic circuits that read random bits (statement prerequisite; not yet stated)
- Every function of $a$ bits is computed by a circuit of size at most $a \cdot 2^a$ in this model (proof prerequisite; not yet stated)

The nearby pages [Circuit complexity of a Boolean function and truth tables](../../circuit-complexity/minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md) and the [Boolean circuits](../../circuit-complexity/boolean-circuits/README.md) folder use a different size measure, which counts every gate, NOT gates included, so they do not supply this model.

If a circuit of size at most $t$ distinguishes with advantage more than $\varepsilon$, then by [next-bit unpredictability](next-bit-unpredictability-implies-pseudorandomness.md) some probabilistic circuit $P$ of size at most $t$ predicts output bit $i$ from bits $1, \dots, i-1$ with probability more than $\frac12 + \frac{\varepsilon}{m}$. Fix the seed bits outside $S_i$ so that this probability is kept; each earlier output bit $f(z|_{S_j})$ then depends on at most $|S_i \cap S_j| \le a$ of the remaining bits $y = z|_{S_i}$, so it is computed by a circuit of size at most $a \cdot 2^a$. Feeding these $i - 1 < m$ circuits into $P$ gives a probabilistic circuit of size at most $t + m \cdot a \cdot 2^a = s$ that computes $f(y)$ with probability more than $\frac12 + \frac{\varepsilon}{m}$, contradicting the hardness of $f$.

## Remarks

The source's claims beyond the statement above. Nisan and Wigderson state the original form, in which $f$ has $m$ input bits and the generator has $l$ seed bits and $n$ output bits: "Let m,n,l be integers; let f a boolean function, f:{0,1}^m→{0,1}, such that H_f(m)≥n^2; and let A be a boolean n×l matrix which is a (log n,m) design. Then G:l→n given by G(x)=f_A(x) is a pseudorandom generator." (Lemma 2.4, Section 2.3). There, "The Hardness of f at m, H_f(m) is defined to be the maximum integer h_m such that f_m is (1/h_m,h_m)-hard" (Section 2.2); pseudorandom generators are defined in Section 2.1. Section and lemma numbers are those of the [authors' version](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/NOAM/HARDNESS/final.pdf).

## Sources

- S. P. Vadhan, *Pseudorandomness*, *Foundations and Trends in Theoretical Computer Science* 7(1–3):1–336 (volume dated 2011, published 2012), doi:[10.1561/0400000010](https://doi.org/10.1561/0400000010); [published version](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf): Theorem 7.24 with its proof (pp. 234–235), for the generator of Construction 7.23 and an $(\ell, a)$-design in the sense of Definition 7.21, where $f$ has $\ell$ input bits and the seed has $d$ bits; average-case hardness in Definition 7.17 (p. 231), with $f$ "$(s, 1/2 - \varepsilon/m)$ average-case hard"; and the measure of circuit size after Definition 7.1 (p. 214), with fan-in two for usual Boolean circuits in Definition 7.26 (p. 236).
- N. Nisan and A. Wigderson, "Hardness vs randomness", *Journal of Computer and System Sciences* 49(2):149–167, 1994, doi:[10.1016/S0022-0000(05)80043-1](https://doi.org/10.1016/S0022-0000(05)80043-1): the original construction and its proof (Lemma 2.4, Section 2.3, in the [authors' version](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/NOAM/HARDNESS/final.pdf)).

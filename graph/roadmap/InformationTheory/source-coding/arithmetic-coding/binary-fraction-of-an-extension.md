# Extending a bit list keeps its binary fraction in a dyadic interval

If a list of $j$ bits is a prefix of another list of bits, the binary fraction of the longer list lies in the half-open interval of length $2^{-j}$ that starts at the binary fraction of the shorter one.

Let $u$ and $w$ be finite lists of bits such that $u$ is a prefix of $w$, that is, $w$ is $u$ followed by a finite list of bits, possibly empty, and let $j$ be the length of $u$. Then their [binary fractions](binary-fraction-of-a-bit-list.md) satisfy

$$
0.u \le 0.w < 0.u + 2^{-j}
$$

in $\mathbb{Q}$. For $u$ empty, this reads $0 \le 0.w < 1$; for $w = u$, it reads $0.u \le 0.u < 0.u + 2^{-j}$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); locators follow the authors' prepublication copy dated 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>: Section 10.3, p. 208, proof of Theorem 10.9, for the non-strict form of the upper bound: two numbers whose binary expansions agree in their first $l_i$ bits differ by at most $2^{-l_i}$.

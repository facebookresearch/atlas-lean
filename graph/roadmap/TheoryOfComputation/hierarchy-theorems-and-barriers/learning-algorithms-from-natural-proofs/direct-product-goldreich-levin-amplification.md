# Direct-product Goldreich-Levin amplification $(f^k)^{GL}$

For a Boolean function $f : \{0,1\}^n \to \{0,1\}$ and $k \ge 0$, the amplification $\mathrm{Amp}(f) = (f^k)^{GL} : \{0,1\}^{kn + k} \to \{0,1\}$ reads its input as $k$ consecutive blocks $x_1, \ldots, x_k \in \{0,1\}^n$, the first $kn$ bits, followed by a mask $r \in \{0,1\}^k$, the last $k$ bits (block $x_i$ is bits $(i-1)n+1, \ldots, in$ and $r_i$ is bit $kn + i$), and outputs $\bigoplus_{i=1}^k r_i f(x_i)$, the inner product over GF(2) of the direct product $(f(x_1),\ldots,f(x_k))$ with $r$; for $k = 0$ this is the empty sum, $0$.

## Remarks

In the source (Carmosino, Impagliazzo, Kabanets and Kolokolova, Section 4, pp. 10:13 and 10:15, with $p = 2$), $k \ge 1$, and $\mathrm{Amp}(f) = (f^k)^{GL}$ applies the Goldreich-Levin construction $g^{GL}(x, r) = \sum_i r_i\, g(x)_i$ over GF(2) to the direct product $g = f^k : \{0,1\}^{nk} \to \{0,1\}^k$.

Each value of $\mathrm{Amp}(f)$ is computed from $k$ membership queries to $f$, since it reads $f$ only at $x_1, \ldots, x_k$.

## Sources

- Marco L. Carmosino, Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "Learning Algorithms from Natural Proofs", 31st Conference on Computational Complexity (CCC 2016), LIPIcs 50, 2016.
- Russell Impagliazzo, Ragesh Jaiswal, Valentine Kabanets and Avi Wigderson, "Uniform Direct Product Theorems: Simplified, Optimized, and Derandomized", SIAM Journal on Computing, 2010.
- Oded Goldreich and Leonid A. Levin, "A Hard-Core Predicate for All One-Way Functions", Proceedings of the 21st Annual ACM Symposium on Theory of Computing, 1989.

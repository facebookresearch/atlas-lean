# Sign $0$ means $p$ ramifies

Let $K$ be a number field with $[K : \mathbb{Q}] = 2$ and
ring of integers $\mathcal{O}_K$, and let $p$ be a prime number. Then
`NumberField.quadraticSplittingSign K p = 0` if and only if the prime factorization of
$p\mathcal{O}_K$ (`UniqueFactorizationMonoid.normalizedFactors`) is
$\{\mathfrak{p}, \mathfrak{p}\}$, i.e. $p\mathcal{O}_K = \mathfrak{p}^2$ for a prime
$\mathfrak{p}$.

# Symmetry of information for Kolmogorov complexity

Let $K$ be [Kolmogorov complexity](../../../computability/kolmogorov-complexity/k.md), defined by the universal description method, and for binary strings $x$ and $y$ write $K(x,y)=K(\langle x,y\rangle)$, where $\langle x,y\rangle=1^{|x|}0xy$ is the [pair description](../../../computability/kolmogorov-complexity/pair-describe.md) of $x$ and $y$. A *conditional decompressor* is a computable partial function $D(p,y)$ of two binary strings, and $K_D(x\mid y)=\min\{|p| : D(p,y)=x\}$, with $\min\emptyset=+\infty$, is the complexity of $x$ given $y$ with respect to $D$. A conditional decompressor $V$ is *optimal* if for every conditional decompressor $D$ there is a constant $c_D$ such that $K_V(x\mid y)\le K_D(x\mid y)+c_D$ for all binary strings $x$ and $y$. Optimal conditional decompressors exist.

Fix an optimal conditional decompressor $V$ and write $K(x\mid y)=K_V(x\mid y)$. Then there is a constant $c$ such that for all binary strings $x$ and $y$,

$$
\bigl|\,K(x,y)-K(x\mid y)-K(y)\,\bigr|\le c\,\log_2\bigl(K(x)+K(y)+2\bigr).
$$

The source writes the error term as $O(\log K(x)+\log K(y))$, for complexity with respect to any fixed optimal decompressor, any fixed optimal conditional decompressor and any fixed computable injective encoding of pairs; the universal description method is an optimal decompressor by the [invariance theorem](../../../computability/kolmogorov-complexity/exists-k-le-of-partrec.md).

## Depends on

- [Kolmogorov complexity](../../../computability/kolmogorov-complexity/k.md)
- [Pair description](../../../computability/kolmogorov-complexity/pair-describe.md)

## Proof depends on

- [Optimality (the invariance theorem)](../../../computability/kolmogorov-complexity/exists-k-le-of-partrec.md)
- [The universal description method is partial recursive](../../../computability/kolmogorov-complexity/partrec-u.md)
- [Kolmogorov complexity is upper semicomputable](../../../computability/kolmogorov-complexity/upper-semicomputability-of-kolmogorov-complexity/re-pred-k-le.md)

## Sources

- Alexander Shen, "Around Kolmogorov complexity: basic notions and results", arXiv:1504.04955v1, 2015, https://arxiv.org/abs/1504.04955v1 (Sections 2 and 3 with Theorem 1, for decompressors and optimal decompressors; Section 11, for the complexity of a pair through a computable injective pairing; Section 12 with Theorem 9, for conditional complexity and optimal conditional decompressors; Section 13, Theorem 11, for the symmetry of information and its proof).

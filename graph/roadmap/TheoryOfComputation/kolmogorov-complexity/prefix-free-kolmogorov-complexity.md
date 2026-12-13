# Prefix-free Kolmogorov complexity $K$

A partial computable function $M : \{0, 1\}^* \rightharpoonup \{0, 1\}^*$ is a *prefix-free machine* if its halting domain $\mathrm{dom}(M)$ is prefix-free (no string in $\mathrm{dom}(M)$ is a proper prefix of another). A prefix-free machine $U$ is *optimal* (universal) if for every prefix-free machine $M$ there exists a constant $c_M \in \mathbb{N}$ such that for all $x \in \{0, 1\}^*$, whenever $M(p) = x$ there exists $q$ with $U(q) = x$ and $|q| \le |p| + c_M$.

Fixing an optimal prefix-free machine $U$, the *prefix-free Kolmogorov complexity* of a finite binary string $x \in \{0, 1\}^*$ is

$$
K(x) = \min\{|p| : U(p) = x\},
$$

well-defined up to an additive constant independent of $x$. Unlike plain Kolmogorov complexity $C(x)$, prefix-free complexity satisfies Kraft's inequality $\sum_{x \in \{0,1\}^*} 2^{-K(x)} \le 1$ and the upper bound $K(x) \le |x| + 2\log_2 |x| + O(1)$ (not $|x| + O(1)$).

## Depends on

Partial computable functions over finite binary strings are a statement prerequisite still to be supplied, as listed below.

## Proof depends on

None.

## Informally uses

- [Kolmogorov complexity](k.md)

## Expansion

Define prefix-free partial computable machines over $\{0, 1\}^*$, prove the existence of an optimal prefix-free universal machine $U$ via self-delimiting machine-index encoding, define $K(x) = \min\{|p| : U(p) = x\}$, and prove Kraft's inequality $\sum_x 2^{-K(x)} \le 1$ (Downey and Hirschfeldt, 2010, Chapter 3).

## Sources

- R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Springer, 2010, Chapter 3.
- M. Li and P. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*, 3rd ed., Springer, 2008, Chapter 3.

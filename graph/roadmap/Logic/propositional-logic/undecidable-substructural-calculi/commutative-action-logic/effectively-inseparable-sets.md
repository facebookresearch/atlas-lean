# Effectively inseparable sets

Two disjoint sets of natural numbers are effectively inseparable when a computable function produces, from codes of any two disjoint recursively enumerable supersets, a number outside both.

Fix a coding $\mathcal{M} \mapsto \ulcorner \mathcal{M} \urcorner$ of [deterministic 3-counter machines](deterministic-three-counter-machines.md) by natural numbers and the pairing

$$
[x, y] = \frac{(x + y)(x + y + 1)}{2} + x \qquad (x, y \in \mathbb{N}).
$$

For $u \in \mathbb{N}$ let $W_u = \{ x \mid \mathcal{M} \text{ halts on } x \}$ if $u = \ulcorner \mathcal{M} \urcorner$ for some machine $\mathcal{M}$, and $W_u = \varnothing$ if $u$ codes no machine.

Two disjoint sets $A, B \subseteq \mathbb{N}$ are *effectively inseparable* when there is a partial computable function $f : \mathbb{N} \times \mathbb{N} \rightharpoonup \mathbb{N}$ such that for all $u, v \in \mathbb{N}$: if $W_u \supseteq A$, $W_v \supseteq B$ and $W_u \cap W_v = \varnothing$, then $f(u, v)$ is defined and $f(u, v) \notin W_u \cup W_v$.

The page assumes that the coding $\mathcal{M} \mapsto \ulcorner \mathcal{M} \urcorner$ is injective and computable.

## Depends on

- [Deterministic 3-counter machines](deterministic-three-counter-machines.md)

## Proof depends on

None.

## Remarks

The source leaves the coding of machines unspecified and supposes, tacitly, that it is injective and computable (Section 4.2, p. 19); the page states that assumption.

The source's claims beyond the statement above. The source takes the pairing above to be a computable bijection (Section 4.2, p. 19), and it describes $W_u$ informally as the $u$-th recursively enumerable set (p. 20).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 4.2, pp. 19–20, Definition of effective inseparability, p. 20.

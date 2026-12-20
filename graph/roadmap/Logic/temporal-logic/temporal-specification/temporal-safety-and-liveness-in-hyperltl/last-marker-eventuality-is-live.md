# A last-marker eventuality is an LTL liveness property

Let $A$ be a finite set of atomic propositions and let $\theta$ be an LTL formula mentioning only atoms in $A$ that is satisfied at position $0$ by some infinite word over $2^A$. For an integer $k\ge 1$, let $d_1,\ldots,d_k$ be pairwise distinct atomic propositions outside $A$. Write $F$, $X$, and $G$ for eventually (including the current position), next, and always (including the current position), respectively. Then every finite word over $2^{A\cup\{d_1,\ldots,d_k\}}$ is a prefix of an infinite word satisfying, at position $0$,

$$
F\left(\theta\land\bigwedge_{i=1}^{k}(d_i\land XG\neg d_i)\right).
$$

## Depends on

- [Temporal liveness HyperLTL formulas](temporal-liveness-hyperltl-formulas.md)

## Proof depends on

None.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding Hyperproperties Combined with Functional Specifications", LICS 2022 (ACM, 2022), doi:10.1145/3531130.3533369, arXiv:2205.15138v1, Section 4.2, proof of Theorem 4.3 (liveness of the two transformed bodies).

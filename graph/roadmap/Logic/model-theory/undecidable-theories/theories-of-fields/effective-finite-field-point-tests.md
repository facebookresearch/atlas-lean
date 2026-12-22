# Effective finite-field point tests by extension degree

There is a single algorithm that takes as input a prime $p$, a positive integer $r$, a monic irreducible polynomial $h\in\mathbb F_p[u]$ of degree $r$, and a positive integer $n$. Write $q=p^r$ and present the field of order $q$ as $\mathbb F_q=\mathbb F_p[u]/(h)$. The algorithm outputs a nonnegative integer $N$ and a finite list of homogeneous polynomials over this field cutting out a smooth geometrically integral closed subscheme $V$ of $\mathbb P^N_{\mathbb F_q}$. For each positive integer $m$, write $\mathbb F_{q^m}$ for the degree-$m$ extension of $\mathbb F_q$. If $m$ divides $n$, then $V(\mathbb F_{q^m})$ is empty. If the least common multiple of $m$ and $n$ is at least $4n$, then $V(\mathbb F_{q^m})$ is nonempty. Here $V(k)$ denotes the projective solutions over $k$, and smoothness and geometric integrality mean that $V$ becomes regular and integral, respectively, over an algebraic closure of $\mathbb F_q$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Every finite field admits a curve with no base-field points but with points over every finite extension of degree at least four](pointless-curves-over-finite-fields.md)

## Sources

- Philip Dittmann, "Two examples concerning existential undecidability in fields", The Journal of Symbolic Logic 90(2):552–563 (2025), doi:10.1017/jsl.2023.87, arXiv:2211.01775v1, Section 2, Proposition 2.1 and Remark 2.4; Section 3, proof of Theorem 3.6 for the prime-indexed application.

# Writhe invariance of reduced alternating diagrams (Second Tait Conjecture)

Any two reduced alternating diagrams of the same oriented link have equal writhe, and consequently any reduced alternating diagram of an amphichiral knot has writhe zero and even crossing number.

**Theorem (Murasugi 1987; Thistlethwaite 1988).** Let $D_1$ and $D_2$ be reduced alternating diagrams of the same oriented link $L$ in $\mathbb{R}^3$. Then:

1. $w(D_1) = w(D_2)$, and therefore $n_+(D_1) = n_+(D_2)$ and $n_-(D_1) = n_-(D_2)$.
2. If $K$ is an amphichiral alternating knot (ambient isotopic as an oriented knot to its mirror image $\overline{K}$), then every reduced alternating diagram $D$ of $K$ satisfies $w(D) = 0$ and has even crossing number $c(K) = c(D) = 2 n_+(D)$.

## Depends on

- [Oriented link diagram, crossing sign, and writhe](oriented-link-diagram-and-crossing-sign.md)
- [Reduced alternating diagrams and adequate link diagrams](reduced-alternating-diagram-and-adequate-states.md)
- [Kauffman-Murasugi-Thistlethwaite crossing-number theorem (First Tait Conjecture)](kauffman-murasugi-thistlethwaite-crossing-number-theorem.md)
- [Chiral knot](../knots-links-and-ambient-isotopy/chiral.md)

## Proof depends on

- [Kauffman-Murasugi-Thistlethwaite crossing-number theorem (First Tait Conjecture)](kauffman-murasugi-thistlethwaite-crossing-number-theorem.md)
- [Jones skein relation, uniqueness, and basic symmetries](jones-skein-relation-and-uniqueness.md)

## Expansion

Expand using the two-variable Kauffman polynomial $F_L(a, z)$ (or the HOMFLY-PT polynomial together with Thistlethwaite's $a$-degree bounds on the Kauffman polynomial of adequate diagrams): (1) define the Kauffman two-variable regular-isotopy polynomial $\Lambda_D(a, z)$ and normalized $F_L(a, z) = a^{-w(D)} \Lambda_D(a, z)$; (2) establish Thistlethwaite's extremal $a$-degree bounds for $\Lambda_D(a, z)$ on reduced alternating diagrams; (3) combine the $a$-span of $F_L(a, z)$ with the maximal and minimal $t$-degrees of $V_L(t)$ to express $w(D)$ solely in terms of ambient-isotopy invariants of $L$.

## Sources

- K. Murasugi, *Jones polynomials and classical conjectures in knot theory. II*, Math. Proc. Cambridge Philos. Soc. 102 (1987), no. 2, 317-318, [doi:10.1017/S0305004100067335](https://doi.org/10.1017/S0305004100067335).
- M. B. Thistlethwaite, *Kauffman's polynomial and alternating links*, Topology 27 (1988), no. 3, 311-318, Theorem 1 and Corollary, [doi:10.1016/0040-9383(88)90012-2](https://doi.org/10.1016/0040-9383(88)90012-2).
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer (1997), Chapter 15, Theorem 15.10, [doi:10.1007/978-1-4612-0691-0](https://doi.org/10.1007/978-1-4612-0691-0).

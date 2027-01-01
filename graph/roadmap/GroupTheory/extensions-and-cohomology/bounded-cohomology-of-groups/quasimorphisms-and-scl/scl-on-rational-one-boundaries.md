# Stable commutator length on rational group one-boundaries

Let $F$ be a free group. In the free rational vector space with basis symbols $[g]$ for $g\in F$, let $B_1(F;\mathbb Q)$ be the span of $[g]+[h]-[gh]$ for $g,h\in F$. Set $\mathrm{scl}_F(0)=0$. For a nonzero $C=\sum_{i=1}^r q_i[g_i]$ in this span, take the $g_i$ distinct and the $q_i$ nonzero, and choose a positive integer $d$ such that $dq_i\in\mathbb Z$ for every $i$. Define

$$
\mathrm{scl}_F(C)=\frac1d\lim_{n\to\infty}\frac1n\min_{h_1,\ldots,h_r\in F}\mathrm{cl}_F\!\left(\prod_{i=1}^r h_i g_i^{ndq_i}h_i^{-1}\right),
$$

where $n$ runs through the positive integers and the factors are taken in increasing order of $i$. Each product lies in the commutator subgroup: the chain maps to zero in the rationalized abelianization, and the abelianization of a free group is torsion-free. The definition is independent of the choice of $d$.

## Depends on

- [Free group](../../../free-groups/free-group.md)
- [Stable commutator length of an element in the derived subgroup](commutator-length-and-stable-commutator-length.md)

## Proof depends on

None.

## Sources

- Danny Calegari, Stable commutator length is rational in free groups, J. Amer. Math. Soc. 22 (2009), 941–961, doi:10.1090/S0894-0347-09-00634-1; arXiv:0802.1352v3, Section 2.4, Definition 2.13 and the discussion after Lemma 2.15.

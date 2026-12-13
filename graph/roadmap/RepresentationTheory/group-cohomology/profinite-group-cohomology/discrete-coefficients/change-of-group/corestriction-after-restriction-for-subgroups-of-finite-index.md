# Corestriction after restriction for subgroups of finite index

Let $k$ be a commutative ring, $G$ a group, $H$ a subgroup of finite index $(G : H)$ and $A$ a $k$-linear
representation of $G$, and assume the right-coset equivalence relation of $H$ is decidable. Then for every nonnegative
integer $n$, the [corestriction](corestriction-for-subgroups-of-finite-index.md) after restriction along $H\hookrightarrow G$
is multiplication by the index. The restriction maps $H^n(G,A)$ to $H^n(H,\operatorname{Res}_H A)$, and the corestriction
goes back:

$$
\operatorname{cor}^H_G \circ \operatorname{res}^G_H = (G : H) \cdot \mathrm{id} \colon H^n(G, A) \longrightarrow H^n(G, A).
$$


## Related topics

- [Card smul eq zero](../../../group-homology-and-cohomology/card-smul-eq-zero.md): for a finite group $G$, multiplication by $|G|$ is zero on $H^{n+1}(G, A)$.

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Chapter II, Proposition 1.30 with its proof and Corollary 1.31, p. 70.
- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter I, §5, Corollary (1.5.7), first formula,
  p. 51.

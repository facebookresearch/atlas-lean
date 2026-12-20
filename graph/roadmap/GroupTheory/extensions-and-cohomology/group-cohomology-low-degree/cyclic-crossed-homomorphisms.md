# Recovering a cyclic crossed homomorphism from its generator

Let $G$ be cyclic of order $n\ge 1$ with chosen generator $s$, acting by automorphisms on an abelian group $A$. Write $N(a)=\sum_{j=0}^{n-1}s^j\cdot a$. Evaluation at $s$ gives a bijection from the crossed homomorphisms $G\to A$ to $\ker N$. The crossed homomorphism associated to $a\in\ker N$ has values

$$
d(s^r)=\sum_{j=0}^{r-1}s^j\cdot a\qquad(0\le r<n),
$$

with the empty sum equal to zero. It is principal exactly when $a=s\cdot b-b$ for some $b\in A$.

## Expansion

Statement prerequisites:

- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)
- [Abelian group](../../group-basics/abelian-group.md)
- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [Automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)
- [First cohomology as crossed homomorphisms modulo principal ones](first-cohomology.md)

## Sources

- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020), Chapter II, §1, Example 1.20, p. 66, in particular equation (17) and the converse immediately below it.

# The cancellation quotient of the bounded submonoid

Let $(S,+,0)$ be a commutative monoid and $e\in S$. Write $x\le y$ if $x+z=y$ for some $z\in S$, and put

$$
B=\{x\in S : x\le ne\text{ for some integer }n\ge 1\}.
$$

Then $B$ is a submonoid containing $e$, and $x+y\in B$ if and only if both $x$ and $y$ belong to $B$.

Write $[x]$ for the image of $x\in B$ in the Grothendieck group of $B$. On the cancellation quotient $\{[x]:x\in B\}$, use the preorder given on representatives by $[x]\preceq[y]$ when $x+c\le y+c$ for some $c\in B$.

For $x,y\in B$, both equality and comparison can be tested with translates by positive multiples of $e$:

$$
\begin{aligned}
{}[x]=[y] &\iff x+ke=y+ke \text{ for some integer } k\ge 1,\\
{}[x]\preceq[y] &\iff x+ke\le y+ke \text{ for some integer } k\ge 1.
\end{aligned}
$$

## Depends on

- [The group completion by formal fractions](../../../../GroupTheory/semigroups-and-monoids/monoid-localization-and-group-completion/the-grothendieck-group-of-a-commutative-monoid/the-group-completion-by-formal-fractions.md)
- [The image submonoid under a homomorphism](../../../../GroupTheory/semigroups-and-monoids/submonoids-and-subsemigroups/direct-images-of-submonoids/the-image-submonoid-under-a-homomorphism.md)

## Proof depends on

- [Equality of generators](../../../../Algebra/categories-of-algebraic-structures/groups-and-monoids/calculations-in-grothendieck-additive-groups/of-eq-of-iff.md)

## Sources

- Alfred Tarski, *Algebraische Fassung des Maßproblems*, Fund. Math. 31 (1938), [DOI 10.4064/fm-31-1-207-223](https://doi.org/10.4064/fm-31-1-207-223), §1, Definitions 1.1 and 1.5 and Corollaries 1.6–1.8 (ICM scan, printed p. 49, read 24 December 2026), for boundedness and the two common-translate tests.

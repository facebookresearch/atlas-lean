# Quadrant tilings and models of the domino sentence

Let $D=(D_1,\ldots,D_n)$ be a finite enumeration of distinct domino types as in the definition of $\Theta_D$. A quadrant tiling by $D$ is a map $C:\mathbb N^2\to\{D_1,\ldots,D_n\}$ such that for every $a,b\in\mathbb N$, if $C(a,b)=D_i$, $C(a+1,b)=D_j$, and $C(a,b+1)=D_k$, then $R_i=L_j$ and $T_i=B_k$. It is periodic if there is an integer $m\ge 1$ with $C(a+m,b)=C(a,b)=C(a,b+m)$ for every $a,b\in\mathbb N$.

The sentence $\Theta_D$ has a model if and only if there is a quadrant tiling by $D$. It has a finite model if and only if there is a periodic quadrant tiling by $D$.

## Depends on

- [The universal sentence associated with a domino set](domino-tiling-sentence.md)

## Proof depends on

None.

## Sources

- Y. Gurevich, "The decision problem for standard classes", The Journal of Symbolic Logic 41(2):460–464 (1976), doi:10.2307/2272244, Section 3, Lemmas 3.1–3.2, pp. 462–463.

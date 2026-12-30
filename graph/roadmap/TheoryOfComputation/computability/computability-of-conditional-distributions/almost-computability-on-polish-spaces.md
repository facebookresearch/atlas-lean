# Almost computability on Polish spaces

Use $\mathbb N=\{0,1,\ldots\}$. A *computable Polish space* is a complete separable metric space $(S,d)$ with an indexed dense sequence $(s_i)_{i\in\mathbb N}$ of ideal points such that $d(s_i,s_j)$ is computable uniformly in $i,j$: one algorithm, given $i,j,k\in\mathbb N$, approximates the distance within $2^{-k}$. A *name* for a point $x\in S$ is a sequence $(i_k)_{k\in\mathbb N}$ with $d(s_{i_k},x)<2^{-k}$ for every $k$. A point is computable if it has a computable name. The basic open balls have ideal centers and positive rational radii. A *computably enumerable open set* is the union of an algorithmically enumerated collection of basic open balls.

Let $S,T$ be computable Polish spaces, $D\subseteq S$, and $f:S\to T$. The map is *computable on $D$* when, uniformly from each basic open ball $B$ of $T$, an algorithm enumerates an open set $U_B$ of $S$ with

$$
f^{-1}(B)\cap D=U_B\cap D.
$$

For a Borel probability measure $\mu$ on $S$ and a Borel map $f:S\to T$, the map is *$\mu$-almost computable* if it is computable on a measurable $D\subseteq S$ with $\mu(D)=1$. It is *$\mu$-almost continuous* if it is continuous on some such $D$, with the subspace topology on $D$. Neither full-measure domain is required to be given to the algorithm.

For a computable Polish space $T$, a Borel random variable $\mathsf Z:\{0,1\}^{\mathbb N}\to T$ is *$\Pr$-almost computable* if it is almost computable for the fair-coin product measure $\Pr$ on the Borel sets of Cantor space. Use the usual Cantor metric, with distance $2^{-j}$ for distinct sequences first differing at index $j\in\mathbb N$, and the eventually zero sequences as ideal points. An input bit sequence itself can serve as the oracle for sampling $\mathsf Z$.

For measure-valued maps, equip the set $\mathcal M_1(T)$ of Borel probability measures on $T$ with the Prokhorov metric. If $d_T$ is the metric of $T$, $A\subseteq T$ is Borel, and $\varepsilon>0$, let $A^\varepsilon=\{t\in T:\exists a\in A,\ d_T(t,a)<\varepsilon\}$. The distance of $\nu,\eta\in\mathcal M_1(T)$ is the infimum of the $\varepsilon>0$ such that $\nu(A)\le\eta(A^\varepsilon)+\varepsilon$ for every Borel $A\subseteq T$. The ideal measures are finite rational convex combinations of Dirac masses at ideal points of $T$. This metric induces the weak topology, and computability of a map into $\mathcal M_1(T)$ uses this presentation.

## Remarks

The source's claims beyond the statement above.

- If one oracle algorithm transforms every name of every $x\in D$ into a name of $f(x)$, then $f$ is computable on $D$ (Ackerman, Freer and Roy, arXiv:1005.3014v4, Remark 2.7).

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Sources

- N. L. Ackerman, C. E. Freer, and D. M. Roy, “On the Computability of Conditional Probability,” *Journal of the ACM* 66(3), Article 23 (2019), <https://doi.org/10.1145/3321699>. In arXiv v4, <https://arxiv.org/html/1005.3014v4#S2>: Definitions 2.1, 2.3, 2.5, 2.6, 2.8, and 2.12; Example 2.2 and Remark 2.7; Section 2.5, equations (2)–(3), for the presentation of probability measures.

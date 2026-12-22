# The free basis associated to a Schreier transversal

Let $F$ be free on $X$, let $H\le F$, and choose a Schreier transversal $T$ for the right cosets of $H$. Write $\overline{u}$ for the representative of $Hu$. Then a free basis of $H$ is the following set of elements of $F$:

$$
\{\,t x (\overline{t x})^{-1}:t\in T,\ x\in X\,\}\setminus\{1\}.
$$

## Depends on

- [Free group](../../free-group.md)
- [Schreier transversal for a subgroup of a free group](schreier-transversal.md)
- [Schreier Rep](../../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-rep.md)
- [Schreier Factor](../../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-factor.md)

## Proof depends on

- [Universal property of the free group on a set](../../reduced-words-and-normal-forms/universal-property-of-free-groups.md)
- [The standard wreath-product embedding](standard-wreath-product-embedding.md)
- [Coset projections of the standard embedding](coset-projections-of-the-standard-embedding.md)

## Expansion

- Define the permutational wreath product $A\wr K=A^\Sigma\rtimes K$ for groups $A$, $K$ and an arbitrary right $K$-set $\Sigma$ (Ribes–Steinberg, §2.2).
- Prove that for groups $A,B,K$, a right $K$-set $\Sigma$ and a group homomorphism $\alpha:A\to B$, the map $\alpha\wr K:A\wr K\to B\wr K$ given by $(f,k)\mapsto(\alpha\circ f,k)$ is a group homomorphism (stated without proof in Ribes–Steinberg, arXiv:0812.0027v2, §2.2, Proposition 2.2.1(b), p. 4).
- Prove that $\operatorname{id}_A\wr K=\operatorname{id}_{A\wr K}$ for groups $A,K$ and a right $K$-set $\Sigma$ (stated without proof in Ribes–Steinberg, arXiv:0812.0027v2, §2.2, Proposition 2.2.1(b1), p. 4).
- Prove that $(\beta\circ\alpha)\wr K=(\beta\wr K)\circ(\alpha\wr K)$ for groups $A,B,C,K$, group homomorphisms $\alpha:A\to B$, $\beta:B\to C$ and a right $K$-set $\Sigma$ (stated without proof in Ribes–Steinberg, arXiv:0812.0027v2, §2.2, Proposition 2.2.1(b2), p. 4).
- Prove that, for groups $H\le G$ and $K$, $\Sigma=H\backslash G$, $\rho(g)(Hx)=Hxg$ and a group homomorphism $\psi:G\to K\wr\rho(G)$ with $\psi(g)=(\widetilde f_g,\rho(g))$, the first coordinate of $\psi(g_1\cdots g_n)$ is the product of $\widetilde f_{g_1}$ followed, in increasing order of $j$, by the coordinates $\widetilde f_{g_j}$ acted on by $\rho(g_1\cdots g_{j-1})$ for $2\le j\le n$, for every positive integer $n$ and $g_1,\ldots,g_n\in G$, where $({}^{\rho(g)}f)(Hx)=f(Hxg)$ (stated without proof in Ribes–Steinberg, arXiv:0812.0027v2, §2.3, Lemma 2.3.2(a), p. 5).
- Prove that, for groups $H\le G$ and $K$, $\Sigma=H\backslash G$, $\rho(g)(Hx)=Hxg$ and a group homomorphism $\psi:G\to K\wr\rho(G)$ with $\psi(g)=(\widetilde f_g,\rho(g))$, one has $\widetilde f_{g^{-1}}=({}^{\rho(g^{-1})}\widetilde f_g)^{-1}={}^{\rho(g^{-1})}(\widetilde f_g^{-1})$ for every $g\in G$, where $({}^{\rho(g)}f)(Hx)=f(Hxg)$ (stated without proof in Ribes–Steinberg, arXiv:0812.0027v2, §2.3, Lemma 2.3.2(b), p. 5).

## Sources

Source: L. Ribes and B. Steinberg, [*A Wreath Product Approach to Classical Subgroup Theorems*](https://arxiv.org/pdf/0812.0027v2), *L’Enseignement Mathématique* 56 (2010), 49–72; arXiv:0812.0027v2, §3.2, Theorem 3.2.1 and (3.1), pp. 7–8. See also the [journal version](https://ems.press/content/serial-article-files/44207), p. 57 for the theorem and (3.1); for the results cited in the Expansion, Proposition 2.2.1(b), p. 52, Theorem 2.3.1, p. 53, Lemma 2.3.2, p. 54, and Lemma 2.3.4(a)–(b), p. 55.

# Independence of equation classes in the fixed-source extension construction

**Lemma (Čadek et al., Lemma 5.3).** Let $k\ge2$ and $r,s\ge1$. Let $T$ be a wedge of $r$ copies of $S^k$ and $s$ copies of $S^{2k-1}$. Denote the classes of their inclusions by $\nu_i\in\pi_k(T)$ and $\mu_q\in\pi_{2k-1}(T)$, respectively. Given integers $a_{ij}^{(q)}$ for $1\le i<j\le r$ and $1\le q\le s$, form $Y$ by attaching one $2k$-cell along a representative of each of the following classes, where brackets denote Whitehead products:

$$
[\nu_i,\nu_j]-\sum_{q=1}^s a_{ij}^{(q)}\mu_q\quad(i<j),\qquad [\nu_i,\nu_i]\quad(1\le i\le r).
$$

Write $\nu'_i$ and $\mu'_q$ for the images of the respective classes under inclusion into $Y$. Then the $\mu'_q$ are integrally independent in $\pi_{2k-1}(Y)$, meaning that $\sum_{q=1}^s c_q\mu'_q=0$ with integers $c_1,\ldots,c_s$ implies $c_1=\cdots=c_s=0$. Moreover,

$$
[\nu'_i,\nu'_j]=\sum_{q=1}^s a_{ij}^{(q)}\mu'_q\quad(i<j),\qquad [\nu'_i,\nu'_i]=0\quad(1\le i\le r).
$$

Proposition 4.3 identifies the new homotopy group in degree $2k-1$ with the quotient by the attaching classes, giving the displayed relations. In the direct sum of Theorem 4.5, every mixed product $[\nu_i,\nu_j]$ with $i<j$ generates its own infinite cyclic summand. Thus an integer combination of attaching classes that lies entirely in the summands of the $\mu_q$ must use each mixed-product attaching class with coefficient zero. The remaining attaching classes are self-products in the summands belonging to the individual $k$-spheres. They cannot impose any relation on the $\mu'_q$.

## Depends on

- [Continuous map between topological spaces](../../topological-spaces/continuous-map.md)

## Sources

- Martin Čadek, Marek Krčál, Jiří Matoušek, Lukáš Vokřínek and Uli Wagner, *Extendability of continuous maps is undecidable*, Discrete Comput. Geom. 51 (2014), no. 1, 24–66, https://doi.org/10.1007/s00454-013-9551-8. [arXiv:1302.2370v1](https://arxiv.org/pdf/1302.2370v1), Proposition 4.3 (p. 18), Theorem 4.5 and Corollary 4.6 (pp. 19–20), and §5.2, equation (14) and Lemma 5.3 (p. 23).

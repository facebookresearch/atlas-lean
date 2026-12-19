# Extension to a wedge of two odd-dimensional spheres realizes skew quadratic systems

**Proposition (Čadek et al., Proposition 5.2).** Let $k\ge 3$ be odd, let $r,s\ge 1$, and choose integers $a_{ij}^{(q)}$ and $b_q$ for $1\le i<j\le r$ and $1\le q\le s$. Let $A$ be a wedge of $s$ copies of $S^{2k-1}$, let $W$ be a wedge of $r$ copies of $S^k$, and put $Y=S^k\vee S^k$. Write $\mu_q$, $\nu_i$, and $\iota_1,\iota_2$ for the homotopy classes of the corresponding sphere inclusions into $A$, $W$, and $Y$. With brackets denoting Whitehead products and stars denoting postcomposition, choose $g:A\to W$ and $f:A\to Y$ with restriction classes

$$
g_*\mu_q=2\sum_{i<j}a_{ij}^{(q)}[\nu_i,\nu_j],\qquad f_*\mu_q=2b_q[\iota_1,\iota_2].
$$

Let $X$ be the mapping cylinder of $g$, with $A$ included at the free end. Then $f$ extends continuously to $X$ if and only if there are integers $x_1,\ldots,x_r,y_1,\ldots,y_r$ satisfying

$$
\sum_{i<j}a_{ij}^{(q)}(x_i y_j-x_j y_i)=b_q\qquad(1\le q\le s).
$$

By the mapping-cylinder argument in §5, one seeks $h:W\to Y$ for which $h\circ g$ is homotopic to $f$. Theorem 4.5 gives $h_*\nu_i=x_i\iota_1+y_i\iota_2$, with the two integers freely chosen for each sphere. Bilinearity and the odd-dimensional sign rule give the difference $x_i y_j-x_j y_i$ as the mixed-product coefficient. The doubled coefficients in $g$ annihilate both self-product terms, since twice each self-product is zero. Corollary 4.6 gives infinite order for $[\iota_1,\iota_2]$, so the remaining comparison is an integer equality in which the common factor of two cancels.

## Depends on

- [Continuous map between topological spaces](../../topological-spaces/continuous-map.md)

## Sources

- Martin Čadek, Marek Krčál, Jiří Matoušek, Lukáš Vokřínek and Uli Wagner, *Extendability of continuous maps is undecidable*, Discrete Comput. Geom. 51 (2014), no. 1, 24–66, https://doi.org/10.1007/s00454-013-9551-8. [arXiv:1302.2370v1](https://arxiv.org/pdf/1302.2370v1), §4.2, Theorem 4.5 and Corollary 4.6 (pp. 19–20), the opening of §5 (pp. 20–21), and §5.1, equations (10), (12)–(13) and Proposition 5.2 (pp. 21–22).

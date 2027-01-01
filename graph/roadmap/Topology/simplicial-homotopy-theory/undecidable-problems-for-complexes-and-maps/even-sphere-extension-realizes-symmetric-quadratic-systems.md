# Extension to an even-dimensional sphere realizes symmetric quadratic systems

**Proposition (Čadek et al., Proposition 5.1).** Let $k\ge 2$ be even, let $r,s\ge 1$, and choose integers $a_{ij}^{(q)}$ and $b_q$ for $1\le i<j\le r$ and $1\le q\le s$. Let $A$ be a wedge of $s$ copies of $S^{2k-1}$ and $W$ a wedge of $r$ copies of $S^k$. Write $\mu_q$ and $\nu_i$ for the homotopy classes of the inclusions into $A$ and $W$, respectively, and let $\iota$ be the identity class of $S^k$. Use $[\alpha,\beta]$ for the Whitehead product and $g_*$ and $f_*$ for postcomposition on homotopy groups. Choose maps $g:A\to W$ and $f:A\to S^k$ by specifying their restriction classes:

$$
g_*\mu_q=\sum_{i<j}a_{ij}^{(q)}[\nu_i,\nu_j],\qquad f_*\mu_q=b_q[\iota,\iota].
$$

Let $X$ be the mapping cylinder of $g$, with $A$ included at the free end. Then $f$ extends continuously to $X$ if and only if there exist integers $x_1,\ldots,x_r$ satisfying

$$
\sum_{i<j}a_{ij}^{(q)}x_ix_j=b_q\qquad(1\le q\le s).
$$

The mapping-cylinder argument at the start of §5 reduces extension to finding $h:W\to S^k$ with $h\circ g$ homotopic to $f$. The degrees $x_i$ of the restrictions of $h$ may be chosen independently. Naturality and bilinearity give $h_*[\nu_i,\nu_j]=x_ix_j[\iota,\iota]$. The Hopf invariant in Theorem 4.4 sends $[\iota,\iota]$ to $\pm2$, so equality of the two restriction classes on each sphere of $A$ is equivalent to equality of their integer coefficients, as in §5.1.

## Depends on

- [Continuous map between topological spaces](../../topological-spaces/continuous-map.md)

## Sources

- Martin Čadek, Marek Krčál, Jiří Matoušek, Lukáš Vokřínek and Uli Wagner, *Extendability of continuous maps is undecidable*, Discrete Comput. Geom. 51 (2014), no. 1, 24–66, https://doi.org/10.1007/s00454-013-9551-8. [arXiv:1302.2370v1](https://arxiv.org/pdf/1302.2370v1), §4.2 and Theorem 4.4 (p. 19), the opening of §5 (pp. 20–21), and §5.1, equations (8)–(11) and Proposition 5.1 (pp. 21–22).

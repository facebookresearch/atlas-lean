# Shimura's double-coset correspondence between modular curves

**Definition (Shimura, §1, p. 525; common-level case).** Fix a positive integer $N$ and take two groups of level $N$ in the sense of Shimura (§0, p. 523): $\Gamma_1(N)\subseteq\Gamma\subseteq\Gamma_0(N)$ and $\Gamma_1(N)\subseteq\Gamma'\subseteq\Gamma_0(N)$. Write $\mathfrak{H}=\{z\in\mathbb{C}:\operatorname{Im}(z)>0\}$ and $\mathfrak{H}^*=\mathfrak{H}\cup\mathbb{Q}\cup\{\infty\}$. For $\Delta\in\{\Gamma,\Gamma'\}$, write $[w]_\Delta$ for the class of $w\in\mathfrak{H}^*$ in $\mathfrak{H}^*/\Delta$.

Let $\alpha=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{GL}_2(\mathbb{Q})$ have positive determinant. Use the fractional linear action $\alpha z=(az+b)/(cz+d)$ on $\mathfrak{H}^*$: a finite point with $cz+d=0$ maps to $\infty$, and $\infty$ maps to $a/c$ if $c\ne 0$ and to $\infty$ otherwise. The set-theoretic correspondence locus $X(\Gamma'\alpha\Gamma)$ in $(\mathfrak{H}^*/\Gamma)\times(\mathfrak{H}^*/\Gamma')$ is

$$
\bigl\{([z]_\Gamma,[\alpha z]_{\Gamma'}): z\in\mathfrak{H}^*\bigr\}.
$$

The locus depends only on the double coset $\Gamma'\alpha\Gamma$. In fact, for $\gamma\in\Gamma$ and $\gamma'\in\Gamma'$, replacing $\alpha$ by $\gamma'\alpha\gamma$ gives the pair $([z]_\Gamma,[\gamma'\alpha\gamma z]_{\Gamma'})=([\gamma z]_\Gamma,[\alpha(\gamma z)]_{\Gamma'})$. Since $\gamma$ permutes $\mathfrak{H}^*$, these pairs give the same locus.

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](congruence-subgroup-gamma0.md)
- [Congruence subgroup $\Gamma_1(N)$](congruence-subgroup-gamma1.md)
- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](modular-curve-of-a-group-of-level-n.md)

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc. Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §0, p. 523 for the level convention and compactified quotient; §1, p. 525 for the defining locus of $X(\Gamma'\alpha\Gamma)$.

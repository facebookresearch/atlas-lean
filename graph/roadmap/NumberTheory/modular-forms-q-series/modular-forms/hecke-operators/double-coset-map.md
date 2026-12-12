# The double coset operator $(\Gamma \alpha \Gamma)_k$, as a map

Let $\Gamma$ be an
arithmetic subgroup of $\mathrm{GL}_2(\mathbb{R})$, $k \in \mathbb{Z}$ and
$\alpha \in \mathrm{GL}_2(\mathbb{Q})$. For a cusp form $f$ of weight $k$ for $\Gamma$,
$f \mid [\Gamma \alpha \Gamma]_k$ is the cusp form of weight $k$ for $\Gamma$

$$f \mid [\Gamma \alpha \Gamma]_k = \sum_{\beta} f \mid_k \alpha \beta,$$

the sum over a set of representatives $\beta$ of the right cosets of
$\Gamma \cap \alpha^{-1} \Gamma \alpha$ in $\Gamma$, where $\mid_k$ is Mathlib's weight-$k$ slash
action, $(f \mid_k g)(\tau) = \det(g)^{k-1} (c\tau + d)^{-k} f(g\tau)$ for
$g = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $\det g > 0$. It is defined as Mathlib's
trace (`CuspForm.trace`) from $\alpha^{-1} \Gamma \alpha$ to $\Gamma$ of the translate
$f \mid_k \alpha$ (`CuspForm.translate`); `coe_doubleCosetMap_eq_sum` expresses it as the sum over
any decomposition of $\Gamma \alpha \Gamma$ into right cosets. For $k = 2$ and $\det \alpha > 0$ the
slash action agrees with Shimura's $[\alpha]_2$,
$(f \mid [\alpha]_2)(z) = \det(\alpha)\,(cz + d)^{-2} f(\alpha z)$, so on a group of level $N$
the map recovers Shimura's double coset operator $[\Gamma \alpha \Gamma]_2$; for other $k$ the
factor $\det(g)^{k-1}$ differs from Shimura's $\det(g)^{k/2}$, and for $\det \alpha < 0$ Mathlib's
slash involves complex conjugation. Milne's (9) for weight $2r$ carries an outer factor
$\det(\alpha)^{r-1}$; in his setting, a group of determinant one and $\det \alpha > 0$, every
representative has determinant $\det \alpha$, so that factor combines with the power $\det^{r}$
of his slash into the power $\det^{2r-1}$ of Mathlib's, and the sum here needs no extra factor.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc. Japan 25 (1973), 523–544, §1, p. 525 ($[\Gamma' \alpha \Gamma]_k$) and §2, p. 527 (the definition of $f \mid [\alpha]_k$, for $\det \alpha > 0$); J. S. Milne, *Modular Functions and Modular Forms*, course notes, version 1.31 (2017), <https://www.jmilne.org/math/CourseNotes/MF.pdf>, Chapter I, §5, p. 83, the action (9) of a double coset as a sum over the right cosets it contains.

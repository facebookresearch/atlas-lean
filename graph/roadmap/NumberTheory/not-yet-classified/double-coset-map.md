# The double coset operator $(\Gamma \alpha \Gamma)_k$ on modular forms

Let $\Gamma$ be an
arithmetic subgroup of $\mathrm{GL}_2(\mathbb{R})$, $k \in \mathbb{Z}$ and
$\alpha \in \mathrm{GL}_2(\mathbb{Q})$. For a modular form $f$ of weight $k$ for $\Gamma$,
$f \mid [\Gamma \alpha \Gamma]_k$ is the modular form of weight $k$ for $\Gamma$

$$f \mid [\Gamma \alpha \Gamma]_k = \sum_{\beta} f \mid_k \alpha \beta,$$

the sum over a set of representatives $\beta$ of the right cosets of
$\Gamma \cap \alpha^{-1} \Gamma \alpha$ in $\Gamma$, where $\mid_k$ is Mathlib's weight-$k$ slash
action, $(f \mid_k g)(\tau) = \det(g)^{k-1} (c\tau + d)^{-k} f(g\tau)$ for
$g = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $\det g > 0$; for $\det g < 0$ Mathlib's
slash also involves complex conjugation. It is defined as Mathlib's trace (`ModularForm.trace`)
from $\alpha^{-1} \Gamma \alpha$ to $\Gamma$ of the translate $f \mid_k \alpha$
(`ModularForm.translate`); `ModularForm.coe_doubleCosetMap_eq_sum` expresses it as the sum over
any decomposition of $\Gamma \alpha \Gamma$ into right cosets. It is the modular-form counterpart
of `CuspForm.doubleCosetMap`.

## Sources

- generalizes J. S. Milne, *Modular Functions and Modular Forms*, course notes, version 1.31 (2017), <https://www.jmilne.org/math/CourseNotes/MF.pdf>, Chapter I, §5, p. 83, the action (9) of a double coset on modular forms, with the outer factor $\det(\alpha)^{r-1}$ in weight $2r$, stated there for $\Gamma(1)$ and $\Gamma(N)$ and $\alpha$ of positive determinant (the Hecke algebra of p. 81). In that setting every representative has determinant $\det \alpha$, so his outer factor and the power $\det^{r}$ of his slash combine into the power $\det^{2r-1}$ of Mathlib's, and the sum here needs no extra factor.

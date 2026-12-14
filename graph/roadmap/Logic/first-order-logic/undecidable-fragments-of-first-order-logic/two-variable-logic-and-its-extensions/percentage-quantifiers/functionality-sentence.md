# The functionality sentence

The functionality sentence $\varphi_{\mathrm{func}}$ is a sentence in two variables, about binary relations $F$, $R$ and $H$, with two local percentage quantifiers "exactly half of the $R$-successors satisfy".

Let $F$, $R$ and $H$ be distinct binary relation symbols. The *functionality sentence* is

$$
\begin{aligned}
\varphi_{\mathrm{func}} := \forall x\, \Big( x = x \to \big[\, & \forall y\, (F(x, y) \to R(x, y)) \\
\wedge\ & \exists^{=50\%}_R y\, (R(x, y) \wedge H(x, y)) \\
\wedge\ & \forall y\, (F(x, y) \to (\neg H(x, y) \vee x = y)) \\
\wedge\ & \exists^{=50\%}_R y\, \big(R(x, y) \wedge ((H(x, y) \wedge x \ne y) \vee F(x, y))\big) \,\big]\Big),
\end{aligned}
$$

where $\exists^{=50\%}_R$ is the [local percentage quantifier](local-percentage-quantifiers.md) along $R$ with $q = 50$. It is a sentence of the [guarded fragment with local percentage quantifiers](guarded-fragment-with-local-percentage-quantifiers.md) in the two variables $x$ and $y$, with the equality $x = x$ as its outer guard and $F(x, y)$ as the guard of its inner universal quantifiers.

## Remarks

The source defines it in the full version: "Let us recall that $\varphi_{func}$ is defined as follows: $\forall x \quad x = x \to$ (2) $(\forall y \quad F(x, y) \to R(x, y)) \quad \wedge$ (3) $\exists^{=50\%}_R y R(x, y) \wedge H(x, y) \quad \wedge$ (4) $(\forall y \quad F(x, y) \to (\neg H(x, y) \vee x = y)) \quad \wedge$ (5) $(\exists^{=50\%}_R y(R(x, y) \wedge ((H(x, y) \wedge x \neq y) \vee F(x, y)))$ (6)" (Appendix B.7, p. 18), and in the published paper as "$\varphi_{func} := \forall x\, x = x \to [(\forall y\, F(x, y) \to R(x, y)) \wedge (\exists^{=50\%}_R y\, H(x, y)) \wedge (\forall y\, F(x, y) \to (\neg H(x, y) \vee x = y)) \wedge (\exists^{=50\%}_R y\, ((H(x, y) \wedge x \neq y) \vee F(x, y)))]$" (p. 36:9), after "Let $H, R$ be fresh binary relational symbols." (p. 36:9). The page follows the full version's display, with the scopes its line breaks show.

## Depends on

- [Local percentage quantifiers](local-percentage-quantifiers.md)
- [Guarded fragment with local percentage quantifiers](guarded-fragment-with-local-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.2, the proof sketch of Theorem 9, p. 36:9.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.7, p. 18.

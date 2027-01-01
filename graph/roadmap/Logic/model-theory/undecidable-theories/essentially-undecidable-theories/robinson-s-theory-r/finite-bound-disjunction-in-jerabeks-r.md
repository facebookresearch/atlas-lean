# The finite bound disjunction in Jeřábek's variant of R

**Lemma (Jeřábek, equation (5)).** In the language of Jeřábek's variant $\mathsf R_{\mathrm J}$, let $\underline i=\operatorname{succ}^{i}(0)$ for $i\in\mathbb N$, and put

$$\alpha(w)\;\equiv\;0<w\;\land\;\forall z<w\,\bigl(\operatorname{succ}(z)=w\lor\operatorname{succ}(z)<w\bigr),$$

where $\forall z<w$ quantifies over the elements $z$ below $w$. For every $r\in\mathbb N$,

$$\mathsf R_{\mathrm J}\vdash \alpha(w)\to\left(\bigvee_{i=1}^{r}w=\underline i\;\lor\;\underline r<w\right).$$

Thus a bound satisfying $\alpha$ either equals one of the first $r$ positive numerals or lies above $\underline r$. For $r=0$ the first disjunction is empty.

## Depends on

- [Jeřábek's primitive-order variant of Robinson's theory R](jerabeks-primitive-order-variant-of-r.md)

## Sources

- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2), Section 2.3, p. 9, proof of Proposition 2.10, the formula $\alpha$ and equation (5).

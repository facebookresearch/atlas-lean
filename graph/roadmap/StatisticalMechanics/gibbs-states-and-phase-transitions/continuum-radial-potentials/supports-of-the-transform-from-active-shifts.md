# An active shift carries supports to the ideal-attraction transform

Let $Q:(0,\infty)\times\mathbb R\to\mathbb R$ be a function and $a>0$, and assume that for every $\beta'>0$ and $h'\in\mathbb R$ the numbers $Q(\beta',h'+\beta'av)-\frac{\beta'a}2v^2$, $v\in\mathbb R$, are bounded above. Then the [ideal-attraction transform](ideal-attraction-transform-and-pressure-supports.md)

$$
(T_aQ)(\beta',h')=\sup_{v\in\mathbb R}\Bigl\{Q(\beta',h'+\beta'av)-\frac{\beta'a}2v^2\Bigr\}
$$

is a real-valued function on $(0,\infty)\times\mathbb R$. A pair $(e,d)\in\mathbb R^2$ *supports* a function $P:(0,\infty)\times\mathbb R\to\mathbb R$ at $(\beta,h)$ if

$$
P(\beta',h')\ge P(\beta,h)+e(\beta'-\beta)+d(h'-h)\qquad\text{for all }\beta'>0,\ h'\in\mathbb R,
$$

and $\partial P(\beta,h)$ denotes the set of these pairs.

If $u$ is an active shift at $(\beta,h)$ and $(e,u)\in\partial Q(\beta,h+\beta au)$, then

$$
\Bigl(e+\frac a2u^2,\;u\Bigr)\in\partial(T_aQ)(\beta,h).
$$

## Depends on

- [Ideal-attraction transform and active shifts](ideal-attraction-transform-and-pressure-supports.md)

## Expansion

A good expansion proves the support inequality for the single branch belonging to $u$ and then compares this branch with the supremum.

## Related results

- [Supports at an active shift have density equal to the shift](density-of-supports-at-an-active-shift.md): every support of $Q$ at $(\beta,h+\beta au)$ has the form $(e,u)$ assumed here.

## Sources

- ATLAS, [Ideal-attraction transform and active shifts](ideal-attraction-transform-and-pressure-supports.md), for the definitions only. The support property is derived here.
- OpenAI, *A radial continuum phase transition with algebraic decay* (24 September 2026), an unrefereed preprint, Section 4, Propositions 4.2 and 4.4 and Lemma 4.3 (not read; unverified), for the statement.
- The only source given for this statement is OpenAI's published material (OpenAI, *A radial continuum phase transition with algebraic decay*, 24 September 2026), which we have not read; we have not checked the statement against a source.

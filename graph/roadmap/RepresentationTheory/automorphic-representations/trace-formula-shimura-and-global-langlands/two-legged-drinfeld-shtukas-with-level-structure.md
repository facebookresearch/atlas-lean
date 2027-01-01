# Two-legged Drinfeld shtukas with level structure

**Definition (Drinfeld, as stated by Lafforgue, §2.4, pp. 391–392).** Let $X$ be a smooth projective geometrically connected curve over $\mathbb F_q$, let $S$ be an $\mathbb F_q$-scheme, and let $r\ge 1$. Write $\operatorname{Frob}_S$ for the $q$-power Frobenius of $S$. A rank-$r$ two-legged shtuka over $S$ consists of morphisms $\infty,0:S\to X$, called the pole and zero, and rank-$r$ vector bundles $E,E'$ on $X\times S$ with injections

$$
E\xrightarrow{j}E'\xleftarrow{t}{}^\tau E,\qquad {}^\tau E=(\operatorname{id}_X\times\operatorname{Frob}_S)^*E.
$$

The cokernels of $j$ and $t$ are supported on the graphs of $\infty$ and $0$, respectively, and are line bundles over $S$ via those graphs.

Let $N\hookrightarrow X$ be a finite closed subscheme disjoint from both legs. Put $E_N=E|_{N\times S}$. Restricting $j$ and $t$ gives an isomorphism ${}^\tau E_N\to E_N$, since both modifications are isomorphisms on $N\times S$. A level-$N$ structure is a trivialization $E_N\simeq\mathcal O_{N\times S}^{\oplus r}$ that identifies this isomorphism with the canonical Frobenius identification of the trivial bundle. The moduli stack of this data is denoted $\mathrm{Cht}_N^r$; omitting the level gives $\mathrm{Cht}^r$.

## Sources

- L. Lafforgue, *Chtoucas de Drinfeld, Formule des Traces d’Arthur-Selberg et Correspondance de Langlands*, ICM 2002, vol. I, pp. 383–400, §2.4, pp. 391–392, Definition (Drinfeld), parts (i)–(ii), and the paragraph immediately following ([PDF](https://arxiv.org/pdf/math/0212399)).

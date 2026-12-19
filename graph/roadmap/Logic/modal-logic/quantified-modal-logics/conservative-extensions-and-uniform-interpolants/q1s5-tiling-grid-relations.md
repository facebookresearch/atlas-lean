# Grid relations in the Q¹S5 tiling reduction

**Definition (Kurucz, Wolter and Zakharyaschev, Section 5, (5.1)–(5.2)).** Let $\mathcal M=(W,D,I)$ be a $\mathsf{Q^1S5}$ model with world set $W$, constant individual domain $D$, and unary predicates $g,x,y,z_{\rightarrow},z_{\uparrow}$. Write $\mathcal M,w,d\models p$ when $p$ holds of individual $d$ at world $w$. The grid points are the pairs in $g^{\mathcal M}=\{(w,d)\in W\times D:\mathcal M,w,d\models g\}$.

For grid points $(w,d)$ and $(w',d')$, the horizontal and vertical successor relations are defined by

$$
\begin{aligned}
(w,d)R_h^{\mathcal M}(w',d') &\iff \mathcal M,w',d\models x\ \text{ and }\ \mathcal M,w,d\models\neg z_{\rightarrow},\\
(w,d)R_v^{\mathcal M}(w',d') &\iff \mathcal M,w,d'\models y\ \text{ and }\ \mathcal M,w,d\models\neg z_{\uparrow}.
\end{aligned}
$$

For a formula $\chi$, the corresponding successor tests are

$$
\begin{aligned}
\Diamond_h\chi &= g\land\neg z_{\rightarrow}\land\Diamond\bigl(x\land\exists(g\land\chi)\bigr),\\
\Diamond_v\chi &= g\land\neg z_{\uparrow}\land\exists\bigl(y\land\Diamond(g\land\chi)\bigr).
\end{aligned}
$$

Here $\Diamond$ varies the world while retaining the individual, and $\exists$ varies the individual while retaining the world. For $i\in\{h,v\}$, write $\Box_i\chi$ for $\neg\Diamond_i\neg\chi$.

## Depends on

- [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md)

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, “Deciding the existence of interpolants and definitions in first-order modal logic”, *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; [arXiv:2303.04598v4](https://arxiv.org/abs/2303.04598v4), Section 5, p. 6:25, equations (5.1)–(5.2) and the modal abbreviations immediately following them.

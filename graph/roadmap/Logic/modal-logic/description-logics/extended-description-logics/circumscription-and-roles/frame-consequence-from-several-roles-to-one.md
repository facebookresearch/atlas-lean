# Frame consequence for several roles reduces to frame consequence for one role

Let $R=\{r_1,\dots,r_m\}$ be a set of $m\ge1$ role names and $r$ a role name. Define $\mathrm{ALC}^{\{r\}}$ concepts without concept names

$$
\delta_j=\forall r^{j+1}.\bot\sqcap\exists r^{j}.\top\quad(0\le j\le m),\qquad
\omega=\exists r.\delta_0\sqcap\exists r.\exists r.\top,\qquad
\tau_i=\exists r.\delta_i\quad(1\le i\le m),
$$

where $\exists r^j$ and $\forall r^j$ stand for $j$ nested restrictions. For $C\in\mathrm{ALC}^R$ let $C^{t}$ arise from $C$ by the replacements

$$
(\exists r_i.D)^t=\exists r.\bigl(\tau_i\sqcap\exists r.(\omega\sqcap D^t)\bigr),\qquad
(\forall r_i.D)^t=\forall r.\bigl(\neg\tau_i\sqcup\forall r.(\neg\omega\sqcup D^t)\bigr),
$$

while concept names, $\top$, $\bot$ and the Boolean operations are kept, and put $C^\sharp=\neg\omega\sqcup C^t$.

Then for all $C_1,\dots,C_n,D\in\mathrm{ALC}^R$, with the [consequence on frames](alc-frame-consequence.md),

$$
C_1\sqcap\dots\sqcap C_n\models_{\mathrm{fr}}D\quad\Longleftrightarrow\quad C_1^\sharp\sqcap\dots\sqcap C_n^\sharp\models_{\mathrm{fr}}D^\sharp .
$$

## Depends on

- [Frame consequence for ALC concepts](alc-frame-consequence.md)
- [Concept](../../../alc-description-logic/concept.md)

## Expansion

Compare the coding with simulations of logics with several modalities by logics with one modality in the literature. The proof turns every $\{r\}$-frame into an $R$-frame on the extension of $\omega$ and shows that every $R$-frame arises in this way.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in Description Logic*, *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §5, Theorem 20, p. 746, attributed there to Thomason (not read; unverified), for the use of frame consequence with one role.
- The coding and the equivalence are derived here.

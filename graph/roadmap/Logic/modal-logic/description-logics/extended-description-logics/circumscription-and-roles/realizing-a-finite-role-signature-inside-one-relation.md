# Realizing a finite role signature inside one relation

Let $R=\{r_1,\dots,r_m\}$ be a set of $m\ge 1$ role names and $r$ a role name. Use the [depth tests, decoding and translation](truth-under-the-one-role-frame-translation.md) for these roles. For $C\in\mathrm{ALC}^R$ put $C^\sharp=\neg\omega\sqcup C^t$.

Every $R$-frame $\mathcal G$ is the decoding of a $\{r\}$-frame $\mathcal F$: the set of $\omega$-points of $\mathcal F$ is exactly the nonempty domain of $\mathcal G$, and for every $1\le i\le m$ the decoded relation is exactly $r_i^{\mathcal G}$.

Consequently, for all $C_1,\dots,C_n,D\in\mathrm{ALC}^R$,

$$
C_1\sqcap\dots\sqcap C_n\models_{\mathrm{fr}}D\quad\Longleftrightarrow\quad
C_1^\sharp\sqcap\dots\sqcap C_n^\sharp\models_{\mathrm{fr}}D^\sharp.
$$

An empty conjunction denotes $\top$. On each side, [frame consequence](alc-frame-consequence.md) means that every frame validating the premise validates the conclusion. Each validity quantifies separately over all interpretations on that frame.

## Depends on

- [Concept](../../../alc-description-logic/concept.md)
- [Frame consequence for ALC concepts](alc-frame-consequence.md)
- [Depth tests, decoding and translation](truth-under-the-one-role-frame-translation.md)

## Proof depends on

- [Truth under the one-role frame translation](truth-under-the-one-role-frame-translation.md)

## Expansion

Compare the coding with simulations of several modalities by one. Separate the construction realizing a given frame from the transfer of validity. The latter must also cover one-role frames without $\omega$-points.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in Description Logic*, *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §5, Theorem 20, p. 746, attributed there to Thomason (not read; unverified), for the use of frame consequence with one role.
- The realization and the equivalence are derived here.

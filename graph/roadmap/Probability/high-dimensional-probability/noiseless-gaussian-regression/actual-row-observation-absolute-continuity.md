# Absolute continuity of the actual-row observation law

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $d,m,r,q$ be natural numbers with $m,r,q\ge1$, $m+r<d-1$ and $r\ge q$. Let $\sigma_d$ be the normalized surface measure on the unit sphere $S^{d-1}\subset\mathbb R^d$, and $\gamma_k$ the law of $k$ independent standard Gaussian rows in $\mathbb R^d$. Let $\mathcal W$ be a countable measurable space whose singletons are measurable. Let $P$ be a probability measure on $(S^{d-1}\times\mathcal W)\times(\mathbb R^d)^m$, the joint law of a signal $S$, a message $W$ and $m$ rows $X$, such that the law of $(S,X)$ is $\nu\otimes\gamma_m$ for a probability measure $\nu$ on the sphere with $\nu\le H\sigma_d$ for some real $H>0$.

Adjoin $r$ rows $Z\sim\gamma_r$ independent of $(S,W,X)$, so that $(S,W,X,Z)$ has law $P\otimes\gamma_r$. Put $G=(X,Z)\in(\mathbb R^d)^{m+r}$ and $Y=GS=(\langle G_i,S\rangle)_{i\le m+r}$. Then:

1. the law of $((G,W),Y)$ is absolutely continuous with respect to $(\gamma_{m+r}\otimes\#_{\mathcal W})\otimes\lambda^{m+r}$, where $\#_{\mathcal W}$ is counting measure on $\mathcal W$ and $\lambda^{m+r}$ is Lebesgue measure on $\mathbb R^{m+r}$;
2. for almost every $(g,w)$ under the law of $(G,W)$, the conditional law of $Y$ given $(G,W)=(g,w)$, taken as the disintegration of the law of $((G,W),Y)$ over its first coordinate, is absolutely continuous with respect to $\lambda^{m+r}$.

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)

## Proof depends on

The prerequisites still to be written are listed under Expansion.

## Expansion

Give pages to the development's ingredients of this proof, and list them under Proof depends on:

- the growth bound $\nu(B(z,t))\le H\,3\cdot4^d\,t^a$ for every closed ball $B(z,t)$ of $\mathbb R^d$, every $t>0$ and every $a\le d-1$, when $\nu\le H\sigma_d$ (`dominatedSphere_growth`);
- for a finite measure on the sphere whose closed balls of radius $t$ have mass at most $Bt^{m+r}$ and at most $Dt^{d-1}$, the absolute continuity of its image under $s\mapsto gs$ for $\gamma_{m+r}$-almost every array $g$ (`ae_labelLaw_ac_of_growth`);
- the transfer of absolute continuity through the map $(g,s)\mapsto(g,gs)$ (`map_fiber_ac_prod`) and to an adjoined countable message (`adjoin_countable_ac`);
- the passage from an absolutely continuous joint law to almost every conditional law (`ae_condKernel_ac_of_joint_ac`).

## Sources

- [Claimed proof of `OAI.CurrentProjection.actualObservation_ac`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L85-L123) (part 1); [claimed proof of `OAI.CurrentProjection.actual_conditional_label_ac`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L180-L193) (part 2).
- [*Replacing Gaussian observations in memory-constrained inference*, Proposition 3.2, p. 12](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf#page=12): proved on p. 13 from Lemma 2.3, p. 7; claimed (preprint, 27 Sep 2026).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.

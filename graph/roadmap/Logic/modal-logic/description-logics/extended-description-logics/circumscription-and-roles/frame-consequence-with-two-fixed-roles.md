# ALC frame consequence on transitive expansions reduces to role-fixing instance checking

Take $C,D\in\mathrm{ALC}^{\{r\}}$ with no common concept name, a fresh concept name $A$, a fresh role name $s$ and an individual name $a$. Let $R=\{r,s\}$. Write $\forall^0 R.E=E$ and define

$$
\forall^{m+1}R.E=\forall^m R.E\sqcap\bigsqcap_{t\in R}\forall t.\forall^m R.E.
$$

Write $\mathrm{rd}(C)$ for the nesting depth of the role restrictions in $C$. Define $\mathrm{trans}_A=\neg\forall s.A\sqcup\forall s.\forall s.A$, $\mathrm{cont}_A=\neg\forall s.A\sqcup\forall r.A$ and $E=\forall^1R.(\mathrm{trans}_A\sqcap\mathrm{cont}_A\sqcap C)$. Let $CP=(\varnothing,M,\{r,s\},V)$, where $M$ consists of $A$ and the concept names in $C$, and $V$ consists of the concept names in $D$. Set

$$
\mathcal A=\left\{\left(\neg E\sqcup\forall^{1+\max\{2,\mathrm{rd}(C)\}}R.\bigsqcap_{B\in M}B\right)(a)\right\}.
$$

The following are equivalent (Lemma 31):

1. For every $R$-frame $\mathcal F$ with $r^{\mathcal F}\subseteq s^{\mathcal F}$ and $s^{\mathcal F}$ transitive, $\mathcal F\models C$ implies $\mathcal F\models D$.
2. For every pointed $R$-frame $(\mathcal F,d)$, $(\mathcal F,d)\models E$ implies $(\mathcal F,d)\models D$.
3. $a$ is an instance of $\neg E\sqcup D$ with respect to $\mathrm{Circ}_{CP}(\varnothing,\mathcal A)$.

## Depends on

- [Frame consequence for ALC concepts](alc-frame-consequence.md)
- [Circumscribed description logic knowledge bases](../circumscribed-description-logic-knowledge-bases.md)
- [ABox](../../../alc-description-logic/abox.md)

## Proof depends on

- [Frame validity of axiom 4 characterizes transitivity](../../../unification-and-admissibility/frame-valid-box-four-atom-iff.md)

## Proof sketch

The appendix uses the correspondence conditions for $\mathrm{trans}_A$ and $\mathrm{cont}_A$ to relate frame validity to the pointed test. To compare valuations in the circumscription argument, it uses the neighbourhood of radius $1+\max\{2,\mathrm{rd}(C)\}$ around $a$. Truth of $E$ depends only on that neighbourhood, and under its truth the ABox makes the minimized predicates cover the whole neighbourhood. The bounded test replaces the universal-role test of Lemma 21; $s$ is an ordinary fixed role name, not a universal-role constructor.

## Expansion

Link the correspondence for role containment, the reduction to rooted generated subframes for the pointed test, and the locality of concept truth at bounded role depth used in the minimization argument.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, Appendix C, pp. 767–769, role-depth neighbourhood notation, the two correspondence conditions and Lemma 31 with its proof.

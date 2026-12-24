# Monadic second-order consequence reduces to role-fixing ALC instance checking

The logical consequence problem for sentences of $\mathrm{MSO}(r)$ over unrestricted structures is effectively reducible to the instance problem for role-fixing ALC cKBs. The reduction works with empty TBox and empty preference relation: given the source sentences, it produces a cKB and a concept assertion that is true in every preferred model exactly when the source consequence holds.

## Depends on

- [Monadic second-order logic with one binary relation](../../../../model-theory/undecidable-theories/monadic-second-order-theories/monadic-second-order-logic-one-binary-relation.md)
- [Circumscribed description logic knowledge bases](../circumscribed-description-logic-knowledge-bases.md)
- [Concept](../../../alc-description-logic/concept.md)
- [TBox](../../../alc-description-logic/tbox.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Thomason’s translation of monadic second-order consequence](thomason-translation.md)
- [ALC frame consequence on transitive expansions reduces to role-fixing instance checking](frame-consequence-with-two-fixed-roles.md)

## Proof sketch

Use Thomason's translation to obtain frame consequence between two concepts over $r$. The appendix renames concept names in the query to make the two sets disjoint, and introduces the auxiliary fixed role $s$ using the reduction of Lemma 31. The original concepts use only $r$, so the test over frames with transitive $s$ containing $r$ tests the original frame consequence. The universal-role construction in Lemma 21 illustrates the mechanism, but the construction in Appendix C uses ordinary ALC only.

## Expansion

- Prove that if $C$ and $D$ are $\mathcal{ALC}^{\{r\}}$-concepts and $D'$ is obtained from $D$ by replacing every concept name of $D$ by a fresh concept name, distinct names by distinct fresh names that do not occur in $C$, then $C$ entails $D$ over frames if and only if $C$ entails $D'$ over frames (stated without proof in Bonatti, Lutz and Wolter, 2009, Appendix C, proof of Theorem 22).
- Prove that for $\mathcal{ALC}^{\{r\}}$-concepts $C$ and $D$, which do not contain the role name $s$, $C$ entails $D$ over $\{r\}$-frames if and only if, for every $\{r,s\}$-frame $F$ with $r^F\subseteq s^F$ and $s^F$ transitive, $F\models C$ implies $F\models D$ (stated without proof in Bonatti, Lutz and Wolter, 2009, Appendix C, proof of Theorem 22).

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §5, Theorems 20 and 22 (pp. 746–747), and Appendix C, proof of Theorem 22 (p. 769). See Definition 19 (p. 745) for role-fixing cKBs.

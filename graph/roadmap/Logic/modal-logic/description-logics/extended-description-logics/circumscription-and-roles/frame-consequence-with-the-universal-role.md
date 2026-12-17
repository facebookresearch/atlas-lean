# ALC frame consequence reduces to role-fixing instance checking with the universal role

Let $C,D\in\mathrm{ALC}^{\{r\}}$ have disjoint concept-name sets and let $A$ be a fresh concept name. Extend the language with a universal role $u$, always interpreted as the full relation on the domain and excluded from circumscription patterns. Take $M$ to consist of $A$ and the concept names in $C$, $F=\{r\}$, and $V$ to consist of the concept names in $D$. Let $CP=(\varnothing,M,F,V)$ and take the singleton ABox

$$
\mathcal A=\left\{\left(\neg\forall u.C\sqcup\forall u.\bigsqcap_{B\in M}B\right)(a)\right\}.
$$

Then $C\models_{\mathrm{fr}}D$ if and only if $a$ is an instance of $(\neg\forall u.C)\sqcup D$ with respect to $\mathrm{Circ}_{CP}(\varnothing,\mathcal A)$ (Lemma 21).

## Depends on

- [Frame consequence for ALC concepts](alc-frame-consequence.md)
- [Normal modal logics with the universal modality](../../../unification-and-admissibility/normal-modal-logics-with-the-universal-modality.md)
- [Circumscribed description logic knowledge bases](../circumscribed-description-logic-knowledge-bases.md)
- [ABox](../../../alc-description-logic/abox.md)

## Proof depends on

- [Interpretation](../../../alc-description-logic/interpretation.md)

## Proof sketch

In a preferred model refuting the queried instance, $C$ holds everywhere, so the ABox makes each minimized concept full. On the same frame an interpretation refuting global $C$ would make some minimized concept smaller and would satisfy the other disjunct of the ABox, contradicting minimality. Conversely, on a frame validating $C$ but not $D$, set all minimized concepts to the full domain and use a countervaluation and point for $D$. Any strict decrease on that frame would falsify the ABox.

## Expansion

- Prove that if $\mathcal I$ is a model of $\mathrm{Circ}_{CP}(\varnothing,\mathcal A)$ with $a^{\mathcal I} \in ((\forall u.C) \sqcap \neg D)^{\mathcal I}$, then $B^{\mathcal I} = \Delta^{\mathcal I}$ for every $B \in M$ (Bonatti, Lutz and Wolter, 2009, proof of Lemma 21).
- Prove that for such $\mathcal I$, every [interpretation](../../../alc-description-logic/interpretation.md) $\mathcal J$ based on the same frame with $B^{\mathcal J} = \Delta^{\mathcal I}$ for all $B \in M$ satisfies $C^{\mathcal J} = \Delta^{\mathcal I}$ (Bonatti, Lutz and Wolter, 2009, proof of Lemma 21).
- Prove that for such $\mathcal I$, every interpretation $\mathcal J$ based on the same frame with $B^{\mathcal J} \ne \Delta^{\mathcal I}$ for some $B \in M$ satisfies $\mathcal J <_{CP} \mathcal I$ (Bonatti, Lutz and Wolter, 2009, proof of Lemma 21).
- Prove that such an interpretation $\mathcal J$ also satisfies $C^{\mathcal J} = \Delta^{\mathcal I}$ (Bonatti, Lutz and Wolter, 2009, proof of Lemma 21).
- Prove that the frame on which such an $\mathcal I$ is based validates $C$ and does not validate $D$ (Bonatti, Lutz and Wolter, 2009, proof of Lemma 21).
- Prove that if a frame $\mathfrak F$ validates $C$ but not $D$, then some interpretation $\mathcal I$ based on $\mathfrak F$ has $a^{\mathcal I} \in (\neg D)^{\mathcal I}$ and $B^{\mathcal I} = \Delta^{\mathcal I}$ for every $B \in M$ (Bonatti, Lutz and Wolter, 2009, proof of Lemma 21).
- Prove that such an interpretation $\mathcal I$ is a model of $\mathcal A$ with $a^{\mathcal I} \in ((\forall u.C) \sqcap \neg D)^{\mathcal I}$ (Bonatti, Lutz and Wolter, 2009, proof of Lemma 21).
- Prove that no interpretation $\mathcal I' <_{CP} \mathcal I$ is a model of $\mathcal A$ (Bonatti, Lutz and Wolter, 2009, proof of Lemma 21).

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §5, pp. 746–747, definition of the universal role, the ABox and pattern before Lemma 21, and Lemma 21 with its proof.

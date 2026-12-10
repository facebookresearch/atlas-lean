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

None.

## Proof sketch

In a preferred model refuting the queried instance, $C$ holds everywhere, so the ABox makes each minimized concept full. On the same frame an interpretation refuting global $C$ would make some minimized concept smaller and would satisfy the other disjunct of the ABox, contradicting minimality. Conversely, on a frame validating $C$ but not $D$, set all minimized concepts to the full domain and use a countervaluation and point for $D$. Any strict decrease on that frame would falsify the ABox.

## Expansion

Isolate the proof step comparing valuations of concept names on the same frame, with disjoint input signatures and the names used only by the query treated as varying as in the construction.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §5, pp. 746–747, definition of the universal role, the ABox and pattern before Lemma 21, and Lemma 21 with its proof.

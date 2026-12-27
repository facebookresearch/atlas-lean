# Truth under the Cartesian plane sentence translation

Let $\theta$ be a first-order sentence in the two-sorted language of points and lines with equality, incidence, and orthogonality. Form the field sentence $\theta^{field}$ using the [Cartesian plane construction](cartesian-incidence-orthogonality-plane.md): replace point variables by pairs of field variables and line variables by triples. Restrict each line quantifier to triples whose first two coordinates are not both zero, using a guard for universal quantifiers and a conjunct for existential quantifiers. Translate point equality by coordinatewise equality and line equality by proportionality by a nonzero scalar. Use the defining polynomial equations for incidence and orthogonality, and preserve the Boolean connectives. Then for every field $F$,

$$
PP^*_{wu}(F)\models\theta \quad\Longleftrightarrow\quad F\models\theta^{field}.
$$

## Depends on

- [The Cartesian incidence–orthogonality plane over a field](cartesian-incidence-orthogonality-plane.md)

## Proof depends on

None.

## Sources

- L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in Dick de Jongh on Intuitionistic and Provability Logics, Outstanding Contributions to Logic, Springer (2024), pp. 353–377, doi:10.1007/978-3-031-47921-2_12; arXiv:2012.03250v2, Section 6, equation (2), p. 18, with the translation convention of Section 3, pp. 9–10.

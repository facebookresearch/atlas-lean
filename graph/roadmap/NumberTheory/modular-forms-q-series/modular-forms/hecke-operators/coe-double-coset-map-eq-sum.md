# The double coset operator does not depend on the representatives

Let $\Gamma$ be an
arithmetic subgroup of $\mathrm{GL}_2(\mathbb{R})$ and $\alpha \in \mathrm{GL}_2(\mathbb{Q})$, and
let
$t$ be a finite set with $\Gamma \alpha \Gamma = \bigcup_{a \in t} \Gamma a$, the right cosets
$\Gamma a$, $a \in t$, being pairwise disjoint. Then for every cusp form $f$ of weight $k$ for
$\Gamma$,

$$f \mid [\Gamma \alpha \Gamma]_k = \sum_{a \in t} f \mid_k a.$$

## Sources

- J. S. Milne, *Modular Functions and Modular Forms*, course notes, version 1.31 (2017), <https://www.jmilne.org/math/CourseNotes/MF.pdf>, Chapter I, §5, Lemma 5.30 and its proof, p. 80, and p. 83, the action (9). In Milne's setting, a group of determinant one and $\det \alpha > 0$, every $a \in t$ has determinant $\det \alpha$, so his outer factor $\det(\alpha)^{r-1}$ for weight $2r$ is absorbed by Mathlib's slash.

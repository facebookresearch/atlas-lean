# One-character relation equations reduce to equality-free three-variable validity

**Lemma (Nakamura, Section 2, equation-to-sentence translation).** Let $a$ be a binary relation symbol, and let $s$ and $t$ be relation terms built from $a$ using only composition, complement, and union. From the equation $s=t$ one can compute a first-order sentence $\varphi_{s,t}$ using only the relation symbol $a$, no equality, and at most three distinct variables. For every structure $M$ with a nonempty domain and an interpretation of $a$, the sentence $\varphi_{s,t}$ is true in $M$ if and only if the binary relations denoted by $s$ and $t$ in $M$ are equal. Consequently the translation preserves and reflects both validity over all such structures and validity over finite such structures.

Apply the term translation $G$ to both sides and set

$$
\varphi_{s,t}=\forall x_1\,\forall x_2\,\bigl(G(s,1,2)\leftrightarrow G(t,1,2)\bigr).
$$

The universal quantifiers close the two free endpoint variables. For each ordered pair of domain elements, the biconditional says that the pair belongs to the relation denoted by $s$ exactly when it belongs to the relation denoted by $t$. This is equality of the two relations in the same structure, so restricting to finite structures leaves the equivalence intact. Neither term contains the identity constant, so neither translated formula contains equality. Universal quantification and the biconditional abbreviate formulas using negation, disjunction, and existential quantification without introducing any variable names.

## Depends on

- [Calculus of relations](calculus-of-relations.md)

## Proof depends on

- [Translating relation terms into three-variable logic](relation-terms-in-three-variable-logic.md)

## Sources

- Y. Nakamura, "The Undecidability of FO3 and the Calculus of Relations with Just One Binary Relation", in *Logic and Its Applications (ICLA 2019)*, Lecture Notes in Computer Science 11600, Springer, 2019, pp. 108–120, <https://doi.org/10.1007/978-3-662-58771-3_11>; corrected long version <https://arxiv.org/abs/2610.35770v1>, Section 2, p. 3 (logical abbreviations and validity), p. 5 (first displayed equivalence after Lemma 4), and Section 3.2, p. 11 (observation immediately before Theorem 18).

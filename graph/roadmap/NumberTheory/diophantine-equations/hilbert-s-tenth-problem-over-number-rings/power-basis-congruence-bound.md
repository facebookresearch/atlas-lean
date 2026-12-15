# A congruence bound forcing an algebraic integer into a subfield

Let $F\subseteq K$ be number fields with [rings of integers](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) $\mathcal{O}_F\subseteq\mathcal{O}_K$. Put $s=[K:F]$. Fix $\alpha\in\mathcal{O}_K$ such that $\{1,\alpha,\ldots,\alpha^{s-1}\}$ is a basis for $K$ over $F$. Let $D\in\mathcal{O}_F$ denote the discriminant of this basis. For an ideal $J$ of $\mathcal{O}_K$, let $N_{K/\mathbb{Q}}(J)\in\mathbb{Z}_{\geq 0}$ denote its norm. For an ideal $J$ of $\mathcal{O}_F$, write $N_{K/\mathbb{Q}}(J)=N_{K/\mathbb{Q}}(J\mathcal{O}_K)$. For $x\in K$, $N_{K/\mathbb{Q}}(x)$ denotes its [field norm](../../../RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/algebra-norm.md).

There exists a constant $c'>0$, depending only on $F$ and $K$, such that the following holds. Let $I$ be a nonzero ideal of $\mathcal{O}_F$. Suppose $\mu\in\mathcal{O}_K$ and $w\in\mathcal{O}_F$. Write

$$
\mu=\sum_{i=0}^{s-1}a_i\alpha^i,
\qquad a_i\in F.
$$

Suppose that, for all $0\leq i\leq s-1$,

$$
N_{K/\mathbb{Q}}(Da_i)<c'N_{K/\mathbb{Q}}(I),
$$

and that

$$
\mu\equiv w\pmod{I\mathcal{O}_K}.
$$

Then $\mu\in\mathcal{O}_F$.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Norm of an element of an algebra](../../../RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/algebra-norm.md)

## Proof depends on

None.

## Expansion

- Prove that there are finitely many nonzero integral ideals $J_1,\ldots,J_h$ of $\mathcal{O}_F$ such that, for every nonzero ideal $I$ of $\mathcal{O}_F$, some fractional ideal $J_jI^{-1}$ is principal (used without proof in Poonen, Section 2.2, proof of the congruence-bound lemma).
- Prove that if $z\in F^\times$ and $z(\mu-w)\in\mathcal{O}_K$, where $\mu=\sum_{i=0}^{s-1}a_i\alpha^i$, $a_i\in F$, and $w\in\mathcal{O}_F$, then $Dza_i\in\mathcal{O}_F$ for every $1\leq i\leq s-1$ (used without proof in Poonen, Section 2.2, proof of the congruence-bound lemma, citing Shlapentokh (2000), Lemma 4.1).

## Sources

- Bjorn Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's tenth problem over rings of algebraic integers*, in *Algorithmic Number Theory* (ANTS-V), Lecture Notes in Computer Science 2369, Springer, 2002, pp. 33–42, https://doi.org/10.1007/3-540-45455-1_4. Section 2.2, Lemma 3; also arXiv:math/0204001v1, the same subsection.

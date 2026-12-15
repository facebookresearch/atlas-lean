# A divisibility bound for coefficients in a power basis

Let $F\subseteq K$ be number fields with [rings of integers](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) $\mathcal{O}_F\subseteq\mathcal{O}_K$. Put $n=[K:\mathbb{Q}]$ and $s=[K:F]$. Fix $\alpha\in\mathcal{O}_K$ such that $\{1,\alpha,\ldots,\alpha^{s-1}\}$ is a basis for $K$ over $F$. Let $D\in\mathcal{O}_F$ denote the discriminant of this basis. For an ideal $J$ of $\mathcal{O}_K$, let $N_{K/\mathbb{Q}}(J)\in\mathbb{Z}_{\geq 0}$ denote its norm. For $x\in K$, $N_{K/\mathbb{Q}}(x)$ denotes its [field norm](../../../RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/algebra-norm.md).

There is a positive integer $c>0$, depending only on $F$, $K$, and $\alpha$, such that the following holds. Let $I\subset\mathcal{O}_K$ be a nonzero nonunit ideal, and let $\mu\in\mathcal{O}_K$. Write

$$
\mu=\sum_{i=0}^{s-1}a_i\alpha^i,
\qquad a_i\in F.
$$

Suppose that

$$
\mu(\mu+1)\cdots(\mu+n)\mid I.
$$

Then, for every $0\leq i\leq s-1$,

$$
N_{K/\mathbb{Q}}(Da_i)\leq N_{K/\mathbb{Q}}(I)^c.
$$

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Norm of an element of an algebra](../../../RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/algebra-norm.md)

## Proof depends on

None.

## Sources

- Bjorn Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's tenth problem over rings of algebraic integers*, in *Algorithmic Number Theory* (ANTS-V), Lecture Notes in Computer Science 2369, Springer, 2002, pp. 33–42, https://doi.org/10.1007/3-540-45455-1_4. Section 2.2, Lemma 4; also arXiv:math/0204001v1, the same subsection.
- Alexandra Shlapentokh, *Hilbert's tenth problem over number fields, a survey*, in *Hilbert's tenth problem: relations with arithmetic and algebraic geometry* (Ghent, 1999), American Mathematical Society, Providence, RI, 2000, pp. 107–137. Section 1.2.

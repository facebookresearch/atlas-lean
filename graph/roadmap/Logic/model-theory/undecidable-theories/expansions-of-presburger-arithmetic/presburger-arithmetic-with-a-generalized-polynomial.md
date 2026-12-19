# Presburger arithmetic with the generalized polynomial ⌊βn⌊αn⌉⌉ is undecidable

Adding to Presburger arithmetic over the integers the function n ↦ ⌊βn⌊αn⌉⌉, built with the nearest-integer operation, yields an undecidable first-order theory whenever 1, α, α² are linearly independent over the rationals and β is nonzero.

**Setting.** For a real number $x$ let $\lfloor x\rceil=\lfloor x+1/2\rfloor$ be the nearest integer to $x$. *Generalized polynomials* are the functions $\mathbb Z\to\mathbb R$ built from real polynomials using the integer part function, addition and multiplication. For $\alpha,\beta\in\mathbb R$ consider

$$
g(n)=\bigl\lfloor\beta n\lfloor\alpha n\rceil\bigr\rceil\qquad(n\in\mathbb Z),
$$

and the first-order theories $\mathrm{Th}(\mathbb Z;<,+,g)$ and $\mathrm{Th}(\mathbb Z;+,1,g)$, with $g$ a unary function symbol.

**Theorem (Konieczny).** Let $\alpha,\beta\in\mathbb R$ with $\beta\neq0$ be such that $1,\alpha,\alpha^2$ are linearly independent over $\mathbb Q$. Then the first-order theory of $(\mathbb Z;<,+,g)$ is undecidable (Theorem A of the source), and so is the first-order theory of $(\mathbb Z;+,1,g)$ (Corollary 1.2).

For an ordinary polynomial $f$ of degree at least $2$, multiplication is definable in $(\mathbb Z;+,f)$, so undecidability is immediate; for generalized polynomials no such definition is available, and the source conjectures that $\mathrm{Th}(\mathbb Z;<,+,g)$ is undecidable for every generalized polynomial $g$ with $\liminf_{n\to\infty}|g(n)|/n^2>0$. The theorem verifies this for one family. The source also proves undecidability of $\mathrm{Th}(\mathbb Z;<,+,g)$ for a bounded generalized polynomial, the quadratic Sturmian-type sequence $g(n)=1$ if the distance $\|\alpha n^2\|_{\mathbb R/\mathbb Z}$ from $\alpha n^2$ to the nearest integer is less than $\rho$ and $g(n)=0$ otherwise, whenever $0<\rho<1/4$ and $\alpha$ is not a rational linear combination of $1$ and $\rho$ (Theorem B).

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

- Prove that if $Q \subseteq \mathbb{Z}^4$ consists solely of tuples $(m, km, lm, klm)$ with $m \in \mathbb{Z} \setminus \{0\}$ and $k, l \in \mathbb{Z}$, and for every finite $F \subseteq \mathbb{Z}^2$ there exists $m \in \mathbb{Z} \setminus \{0\}$ with $(m, km, lm, klm) \in Q$ for all $(k, l) \in F$, then the first-order theory of $(\mathbb{Z}; +, 1, Q)$ is undecidable (Konieczny 2025, arXiv:2402.09647v4, Section 2, Proposition 2.1, p. 1:6).
- Prove that whenever $1, \alpha, \alpha^2$ are linearly independent over $\mathbb{Q}$ and $\beta \ne 0$, there exists a subset $Q \subseteq \mathbb{Z}^4$ first-order definable in $(\mathbb{Z}; <, +, g)$ that consists solely of tuples $(m, km, lm, klm)$ with $m \in \mathbb{Z} \setminus \{0\}$ and $k, l \in \mathbb{Z}$, and contains, for every finite $F \subseteq \mathbb{Z}^2$, all $(m, km, lm, klm)$ with $(k, l) \in F$ for some $m \in \mathbb{Z} \setminus \{0\}$ (Konieczny 2025, arXiv:2402.09647v4, Section 3, pp. 1:8–1:14).
- Prove that the constant $1$ is first-order definable in $(\mathbb{Z}; <, +)$ as the least positive element (stated without proof in Konieczny 2025, arXiv:2402.09647v4, Section 3, p. 1:14).
- Prove that for every irrational $\alpha > 0$, there exists $s \ge 1$ such that every sufficiently large integer $m$ is a sum $m = n_1 \lfloor \alpha n_1 \rceil + \cdots + n_s \lfloor \alpha n_s \rceil$ for integers $n_1, \ldots, n_s \in \mathbb{Z}$ (used without proof in Konieczny 2025, arXiv:2402.09647v4, Section 1.2, p. 1:3, citing Neale 2011).
- Prove that whenever $1, \alpha, \alpha^2$ are linearly independent over $\mathbb{Q}$ and $\beta \ne 0$, the strict order relation $<$ is first-order definable in $(\mathbb{Z}; +, 1, g)$ (Konieczny 2025, arXiv:2402.09647v4, Section 1.2, proof of Corollary 1.2, p. 1:3).

## Sources

- J. Konieczny, "Decidability of extensions of Presburger arithmetic by generalised polynomials", *Logical Methods in Computer Science* 21(4), paper 1, 2025, doi:[10.46298/lmcs-21(4:1)2025](https://doi.org/10.46298/lmcs-21(4:1)2025); read in arXiv:2402.09647v4 ([arXiv](https://arxiv.org/abs/2402.09647v4)): Theorems A and B and Corollary 1.2 in the introduction, the conjecture before them, and Proposition 2.1 (poor man's multiplication) opening Section 2.

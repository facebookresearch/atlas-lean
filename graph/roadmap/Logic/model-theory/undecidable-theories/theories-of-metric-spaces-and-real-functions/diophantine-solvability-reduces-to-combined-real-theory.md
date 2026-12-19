# Diophantine solvability reduces to the combined theory of the reals

A Diophantine equation is solvable in positive integers exactly when, in every model of $T[F]^*$ with parameters satisfying an induction-like condition, it is solvable over the set the parameters define.

Let $F$ be any subfield of $\mathbb R$. Let $T_{\mathrm{add}}[F]$ be the first-order theory of $\mathbb R$ in the language $0, 1, +, -, <$ together with unary function symbols $f_a$ ($a \in F$) interpreted as $x \mapsto ax$, and $T_{\mathrm{mult}}[F]$ the first-order theory of $\mathbb R$ in the language $0, 1, \times, \div, <$ with the same symbols $f_a$, where $x \div 0 = 0$. Let $T[F] = T_{\mathrm{add}}[F] \cup T_{\mathrm{mult}}[F]$, and let $T[F]^*$ be the theory in the language $0, 1, +, \times, <$ with constants $c_a$ ($a \in F$) axiomatized by: $0, +, <$ is an ordered abelian group; $1, \times, <$ is a divisible ordered abelian group on the positive elements; $c_{a+b} = c_a + c_b$, $c_{ab} = c_a \times c_b$, and $0 < c_a$ for $0 < a$; $c_{a+b} \times x = c_a \times x + c_b \times x$ and $c_a \times (x + y) = c_a \times x + c_a \times y$.

A quadruple $\langle M, \mu, \kappa, \lambda\rangle$ has *property* $(\ast)$ if $M$ is a model of $T[F]^*$, $\mu, \kappa, \lambda$ are elements of $M$, and the set $I$ of $x$ with $1 \le x \le \mu$ and $(\kappa + x)(\lambda + x) = \kappa\lambda + \kappa x + \lambda x + x^2$ (in $M$) contains $1$ and is closed under $x \mapsto x + 1$.

**Corollary (Avigad and Friedman).** Let $F$ be a countable subfield of $\mathbb R$ and $D$ a Diophantine equation. Then $D$ has a solution in positive integers if and only if for every quadruple $\langle M, \mu, \kappa, \lambda\rangle$ with property $(\ast)$, $D$ has a solution in the set $I$ of that quadruple.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Computable subfields](../../../../Algebra/polynomials/difference-equations-in-sequences/computable-subfields.md)
- [Hilbert's tenth problem over a ring](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [The combined theory of the reals has a model that defines the positive integers with parameters](combined-theory-model-defining-positive-integers.md)

## Proof sketch

If $D$ has a solution in positive integers, then in each quadruple with property $(\ast)$ the set $I$ contains the positive integers of $M$, so $D$ is solvable in $I$. Conversely, the model of the theorem above, with its $\mu, \kappa, \lambda$, has property $(\ast)$ and its set $I$ is exactly the positive integers, so a solution in $I$ is a solution in positive integers (Corollary 11.8 of the source).

## Sources

- J. Avigad and H. Friedman, "Combining decision procedures for the reals", *Logical Methods in Computer Science* 2(4), 2006, paper 4, pp. 1–42, <https://doi.org/10.2168/LMCS-2(4:4)2006>; numbers from arXiv:cs/0601134v4, <https://arxiv.org/abs/cs/0601134v4>: Section 11, properties $(\ast)$ and $(\ast\ast)$, Theorem 11.7 and Corollary 11.8 with its proof.

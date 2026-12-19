# The ∀∀∀∃* consequences of the combined additive and multiplicative theory of the reals are r.e.-complete

The union of the complete theories of the real numbers as an additive structure and as a multiplicative structure, each with scalar multiplication by elements of a subfield $F$, has an undecidable set of consequences; for computable $F$, its ∀∀∀∃* consequences in the language without scalars already form an r.e.-complete set.

**Theorem (Avigad and Friedman).** Let $F$ be any subfield of $\mathbb R$. Let $T_{\mathrm{add}}[F]$ be the first-order theory of $\mathbb R$ in the language $0, 1, +, -, <$ together with unary function symbols $f_a$ ($a \in F$) interpreted as $x \mapsto ax$, and $T_{\mathrm{mult}}[F]$ the first-order theory of $\mathbb R$ in the language $0, 1, \times, \div, <$ with the same symbols $f_a$, where $x \div 0 = 0$. Let $T[F] = T_{\mathrm{add}}[F] \cup T_{\mathrm{mult}}[F]$, and let $T[F]^*$ be the theory in the language $0, 1, +, \times, <$ with constants $c_a$ ($a \in F$) axiomatized by: $0, +, <$ is an ordered abelian group; $1, \times, <$ is a divisible ordered abelian group on the positive elements; $c_{a+b} = c_a + c_b$, $c_{ab} = c_a \times c_b$, and $0 < c_a$ for $0 < a$; $c_{a+b} \times x = c_a \times x + c_b \times x$ and $c_a \times (x + y) = c_a \times x + c_a \times y$. Then

- the set of sentences in the language $0, 1, +, \times, <$ (no constants $c_a$) provable in $T[F]^*$, and the set of sentences in the language $0, 1, +, -, \times, \div, <$ (no symbols $f_a$) provable in $T[F]$, are undecidable;
- in fact, Hilbert's tenth problem reduces to the set of provable sentences of the form $\forall\forall\forall\exists^*$ in either case, so this set is r.e.-complete when $F$ is computable (with effective field operations and order), as $\mathbb Q$ and the real algebraic numbers are.

This is Theorem 11.9 of the source, proved by reducing solvability of Diophantine equations over the positive integers (Hilbert's tenth problem) through a model of $T[F]^*$ in which a set defined from three parameters $\mu, \kappa, \lambda$, with $\mu$ above every natural number, is exactly the set of positive integers (Theorem 11.7 and Corollary 11.8 there).

The source fixes a countable $F$ from Section 9 on, and its Theorem 11.9 says "complete r.e." without assuming $F$ computable. Membership needs that: by its Corollary 10.5 these consequences encode the existential theory of $F$, so for $F = \mathbb Q(\sqrt p : p \in S)$, with $S$ a set of primes that is not r.e., they are not r.e. Hardness holds for every $F$, since an uncountable $F$ reduces to a countable one: a derivation from $T[F]^*$ uses finitely many constants $c_a$, so it is a derivation from $T[F_0]^*$ for the subfield $F_0$ they generate.

By contrast, the universal fragment of $T[F]$ is decidable for every sufficiently computable $F$ (Theorem 7.3 of the source), and the three component theories $T_{\mathrm{add}}[F]$, $T_{\mathrm{mult}}[F]$ and their intersection admit quantifier elimination.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Computable subfields](../../../../Algebra/polynomials/difference-equations-in-sequences/computable-subfields.md)
- [Hilbert's tenth problem over a ring](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Diophantine solvability reduces to the combined theory of the reals](diophantine-solvability-reduces-to-combined-real-theory.md)
- [The additive and multiplicative theory of the reals translates into its constant form](combined-real-theory-translates-into-constant-form.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Proof sketch

Property $(\ast)$ of $\langle M, \mu, \kappa, \lambda\rangle$ is expressed by a formula $\varphi(\mu, \kappa, \lambda)$ in $0, 1, +, \times, <$, so the condition of the corollary on Diophantine equations becomes a $\forall\forall\forall\exists^*$ sentence provable in $T[F]^*$ exactly when the equation is solvable in positive integers. Solvability of Diophantine equations in positive integers is r.e.-complete by the DPRM theorem, and the translations between $T[F]$ and $T[F]^*$ carry the reduction to $T[F]$ (Theorem 11.9 of the source). The models of Section 9 of the source are built for a countable subfield $F$.

## Sources

- J. Avigad and H. Friedman, "Combining decision procedures for the reals", *Logical Methods in Computer Science* 2(4), 2006, paper 4, pp. 1–42, <https://doi.org/10.2168/LMCS-2(4:4)2006>; numbers from arXiv:cs/0601134v4, <https://arxiv.org/abs/cs/0601134v4>: Section 4 (the theories $T[F]$ and $T[F]^*$, Lemmas 4.1 and 4.2), Theorem 7.3, Theorem 11.7, Corollary 11.8 and Theorem 11.9.

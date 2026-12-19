# The additive and multiplicative theory of the reals translates into its constant form

Provability in the combined additive and multiplicative theory of the reals, with scalar multiplications written as unary functions, is the same as provability in the theory that writes them as multiplications by constants.

Let $F$ be any subfield of $\mathbb R$. Let $T_{\mathrm{add}}[F]$ be the first-order theory of $\mathbb R$ in the language $0, 1, +, -, <$ together with unary function symbols $f_a$ ($a \in F$) interpreted as $x \mapsto ax$, and $T_{\mathrm{mult}}[F]$ the first-order theory of $\mathbb R$ in the language $0, 1, \times, \div, <$ with the same symbols $f_a$, where $x \div 0 = 0$. Let $T[F] = T_{\mathrm{add}}[F] \cup T_{\mathrm{mult}}[F]$, and let $T[F]^*$ be the theory in the language $0, 1, +, \times, <$ with constants $c_a$ ($a \in F$) axiomatized by: $0, +, <$ is an ordered abelian group; $1, \times, <$ is a divisible ordered abelian group on the positive elements; $c_{a+b} = c_a + c_b$, $c_{ab} = c_a \times c_b$, and $0 < c_a$ for $0 < a$; $c_{a+b} \times x = c_a \times x + c_b \times x$ and $c_a \times (x + y) = c_a \times x + c_a \times y$.

**Lemma (Avigad and Friedman).** Let $\varphi$ be a formula in the language of $T[F]$ without $-$ and $\div$, and let $\varphi^*$ be the result of replacing each occurrence of $f_a(t)$ with $c_a \times t$, from innermost to outermost. Then $\varphi$ is provable in $T[F]$ if and only if $\varphi^*$ is provable in $T[F]^*$. Conversely, for a formula $\psi$ in the language of $T[F]^*$, let $\psi'$ be the result of replacing each occurrence of $c_a$ with $f_a(1)$; then $\psi$ is provable in $T[F]^*$ if and only if $\psi'$ is provable in $T[F]$. In particular $T[F]$ and $T[F]^*$ prove the same sentences in the symbols $0, 1, +, \times, <$.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Computable subfields](../../../../Algebra/polynomials/difference-equations-in-sequences/computable-subfields.md)
- [Hilbert's tenth problem over a ring](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Proof sketch

The extra symbols of the language of $T[F]$ are definable in $T[F]^*$, and the axioms of each theory translate into theorems of the other, which the source describes as straightforward to verify (Lemmas 4.1 and 4.2 and Theorem 4.3).

## Sources

- J. Avigad and H. Friedman, "Combining decision procedures for the reals", *Logical Methods in Computer Science* 2(4), 2006, paper 4, pp. 1–42, <https://doi.org/10.2168/LMCS-2(4:4)2006>; numbers from arXiv:cs/0601134v4, <https://arxiv.org/abs/cs/0601134v4>: Section 4, Lemmas 4.1 and 4.2 and Theorem 4.3.

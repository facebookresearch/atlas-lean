# The combined theory of the reals has a model that defines the positive integers with parameters

For a countable ordered subfield $F$ of $\mathbb R$, the theory $T[F]^*$ has a model, with the order and addition of a countable real closed field, in which a quadratic identity in three parameters holds exactly at the positive integers below one of them.

Let $F$ be any subfield of $\mathbb R$. Let $T_{\mathrm{add}}[F]$ be the first-order theory of $\mathbb R$ in the language $0, 1, +, -, <$ together with unary function symbols $f_a$ ($a \in F$) interpreted as $x \mapsto ax$, and $T_{\mathrm{mult}}[F]$ the first-order theory of $\mathbb R$ in the language $0, 1, \times, \div, <$ with the same symbols $f_a$, where $x \div 0 = 0$. Let $T[F] = T_{\mathrm{add}}[F] \cup T_{\mathrm{mult}}[F]$, and let $T[F]^*$ be the theory in the language $0, 1, +, \times, <$ with constants $c_a$ ($a \in F$) axiomatized by: $0, +, <$ is an ordered abelian group; $1, \times, <$ is a divisible ordered abelian group on the positive elements; $c_{a+b} = c_a + c_b$, $c_{ab} = c_a \times c_b$, and $0 < c_a$ for $0 < a$; $c_{a+b} \times x = c_a \times x + c_b \times x$ and $c_a \times (x + y) = c_a \times x + c_a \times y$.

**Theorem (Avigad and Friedman).** Let $F$ be a countable subfield of $\mathbb R$, and let $\mathcal R$ be a countable ordered real closed field extending $F$ as in Section 9 of the source. There is a model $M$ of $T[F]^*$ with domain $\mathcal R$ and the same $0$, $1$, $+$ and $<$ as $\mathcal R$, with three elements $\mu, \kappa, \lambda$, such that for all $x$ with $1 \le x \le \mu$,

$$
(\kappa + x)(\lambda + x) = \kappa\lambda + \kappa x + \lambda x + x^2
$$

holds, with the multiplication of $M$, if and only if $x$ is a positive integer.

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

The models used keep the $0$, $1$, $+$ and $<$ of $\mathcal R$ and multiply by $x \times^* y = h^{-1}(h(x)h(y))$, for an order-preserving bijection $h$ of its domain with $h(0) = 0$, $h(1) = 1$ and $h(ax) = a \cdot h(x)$ for $a \in F$. Lemma 11.1 takes $\mu, \kappa, \lambda$ with $n < \mu$, $\mu^n < \kappa$ and $\kappa^n < \lambda$ for every $n \in \mathbb N$. Such a model satisfies $T[F]^*$ (Theorem 9.2 of the source), and a suitable bijection $h$ makes the identity hold exactly at the positive integers in $[1, \mu]$ (Lemma 11.6), which gives the theorem (Theorem 11.7).

## Sources

- J. Avigad and H. Friedman, "Combining decision procedures for the reals", *Logical Methods in Computer Science* 2(4), 2006, paper 4, pp. 1–42, <https://doi.org/10.2168/LMCS-2(4:4)2006>; numbers from arXiv:cs/0601134v4, <https://arxiv.org/abs/cs/0601134v4>: Section 9 (Definition 9.1 and Theorem 9.2) and Section 11 (Lemma 11.1, Lemma 11.6 and Theorem 11.7).

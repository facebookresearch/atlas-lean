# Totally imaginary quadratic extensions of certain abelian totally real fields have undecidable first-order theory

Let $K$ be an infinite totally real field inside the maximal abelian subextension of $F^{(d)}$ for a number field $F$ and $d \ge 2$, containing all roots of a suitable parametrized family of polynomials with unit constant term. Then every totally imaginary quadratic extension $L$ of $K$ has an undecidable first-order theory.

For a number field $F$ and an integer $d \ge 2$, let $F^{(d)}$ be the compositum, in a fixed algebraic closure, of all extensions of $F$ of degree at most $d$, and let $F^{(d)}_{\mathrm{ab}}$ be the maximal abelian extension of $F$ contained in $F^{(d)}$. A field of algebraic numbers is *totally real* when all its embeddings into $\mathbb{C}$ are real, and *totally imaginary* when none is.

**Theorem (Springer).** Let $K$ be an infinite totally real extension of $\mathbb{Q}$ with $K \subseteq F^{(d)}_{\mathrm{ab}}$ for some $d \ge 2$ and some number field $F$. Assume that $K$ contains all roots of every member of a parametrized family of polynomials

$$
f_a(x) = x^n + p_{n-1}(a) x^{n-1} + \cdots + p_1(a) x + p_0(a), \qquad a \in \mathbb{Z}_{> N_0},
$$

where each $p_i(t) \in \mathbb{Z}[t]$, the constant term $p_0(t) = \pm 1$ is constant, and $p_j(t)$ is nonconstant for some $1 \le j \le n - 1$. If $L$ is any totally imaginary quadratic extension of $K$, then the first-order theory of the field $L$, in the language of rings, is undecidable.

The case of $\mathbb{Q}^{(2)}$, the compositum of all quadratic fields, was proved earlier by Martínez-Ranero, Utreras and Videla; the source recovers it as a special case.

## Depends on

- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../number-fields-embeddings/ring-of-integers.md)
- [Definability of the ring of integers in a bounded-degree compositum](bounded-degree-compositum-integers-definable.md)
- [The abelian part of a bounded-degree compositum has the Northcott property](abelian-bounded-degree-compositum-northcott.md)
- [The Northcott property implies an infinite Julia Robinson number](northcott-implies-infinite-julia-robinson-number.md)
- [Rings of integers of totally imaginary quadratic extensions of certain totally real fields are undecidable](totally-imaginary-quadratic-integers-undecidable.md)

## Expansion


The [Bombieri–Zannier theorem](abelian-bounded-degree-compositum-northcott.md) gives the Northcott property for $F^{(d)}_{\mathrm{ab}}$ and hence for its subfield $K$. The [Vidaux–Videla proposition](northcott-implies-infinite-julia-robinson-number.md) then gives $\mathrm{JR}(\mathcal O_K)=+\infty$ (Springer, Proposition 2.4 and Theorem 2.5). The [ring-level theorem](totally-imaginary-quadratic-integers-undecidable.md) supplies undecidability of $\mathcal O_L$ (Theorem 3.5), and Springer invokes [Shlapentokh's definability theorem](bounded-degree-compositum-integers-definable.md) to pass from $\mathcal O_L$ to $L$ (Theorems 2.1 and 3.6). The remaining ring-level steps are to explain how powers of units lie in $\mathcal O_K$ (Lemmas 3.1–3.2), how power sums give a nonconstant polynomial (Lemmas 3.3–3.4), and how the polynomial yields a definable set $\mathbb N\subseteq W\subseteq\mathcal O_K$ (Lemma 2.7) that gives finite definable sets of arbitrarily large cardinality (Lemma 2.6).

## Sources

- Caleb Springer, *Undecidability, unit groups, and some totally imaginary infinite extensions of $\mathbb{Q}$*, Proc. Amer. Math. Soc. 148 (2020), 4705–4715, https://doi.org/10.1090/proc/15153; the theorem stated in the introduction of arXiv:1910.01239v2 and proved there as Theorem 3.6, from Theorem 2.1, Lemma 2.2, Proposition 2.4, Theorem 2.5 and Theorem 3.5.

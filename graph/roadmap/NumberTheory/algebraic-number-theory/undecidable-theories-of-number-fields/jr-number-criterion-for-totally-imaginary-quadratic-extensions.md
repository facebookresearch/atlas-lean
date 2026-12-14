# Undecidability of totally imaginary quadratic extensions through the JR-number

Fields here are subfields of a fixed algebraic closure $\overline{\mathbb{Q}}$ of $\mathbb{Q}$ and may have infinite degree over $\mathbb{Q}$; a field is *totally real* when all its embeddings into $\mathbb{C}$ are real and *totally imaginary* when none is; $\mathcal{O}_F$ is the integral closure of $\mathbb{Z}$ in $F$, and formulas are in the language of rings $\{+, \cdot, 0, 1\}$ with equality. For a set $X$ of totally real algebraic numbers and $t \in \mathbb{R}$, let $X_t$ be the set of elements of $X$ all of whose conjugates lie in $(0, t)$; the *JR-number* of $X$ is $\mathrm{JR}(X) = \inf\{t \in \mathbb{R} : X_t \text{ is infinite}\}$. For a field $F$, $F^{(2)}$ is the compositum of all extensions of $F$ of degree at most $2$.

Let $K_0$ be a totally real field for which $\mathrm{JR}(\mathcal{O}_{K_0})$ is either $\infty$ or an attained minimum, and $K_1$ the maximal totally real subfield of $K_0^{(2)}$. If $K \supseteq K_1$ is a totally real field with $\mathrm{JR}(\mathcal{O}_K) = \mathrm{JR}(\mathcal{O}_{K_0})$ and $L$ is a totally imaginary quadratic extension of $K$, then the first-order theory of $\mathcal{O}_L$ is undecidable.

The source's proof: relativizing the definition of the sets $\{x : 0 \ll x \ll a/b\}$ to an existentially definable $X$ with $\mathcal{O}_{K_0} \subseteq X \subseteq \mathcal{O}_K$ gives a family, parametrized by $a, b$, of subsets of $\mathcal{O}_L$ squeezed between $(\mathcal{O}_{K_0})_{a/b}$ and $(\mathcal{O}_K)_{a/b}$; as $a/b$ approaches the common JR-number from below these are finite of unbounded size, and the Robinson–Henson criterion applies.

## Depends on

- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../number-fields-embeddings/ring-of-integers.md)

## Proof depends on

- [Existentially definable sets between the integers of a totally real field and of a larger one](existentially-definable-sets-between-rings-of-integers-of-totally-real-fields.md)
- [In a totally real field the integers with all conjugates in an interval are uniformly definable](totally-positive-integers-below-a-rational-bound-are-definable.md)
- [Robinson–Henson criterion for undecidability of rings of algebraic integers](robinson-henson-undecidability-criterion.md)

## Sources

- Caleb Springer, *Definability and decidability for rings of integers in totally imaginary fields*, Bull. Lond. Math. Soc. 56 (2024), no. 1, 306–318, https://doi.org/10.1112/blms.12933; read in arXiv:2207.00140v3 (Definition 4.2 and Theorem 4.4 with its proof).

# Term monad of a signature

A signature $\Sigma$ is a set of operators, each operator $\sigma$ with an arity $\mathrm{ar}(\sigma) \in \mathbb{N}$. It
gives the functor $\Sigma \colon \mathbf{Set} \to \mathbf{Set}$,

$$
\Sigma X = \coprod_{\sigma \in \Sigma} X^{\mathrm{ar}(\sigma)},
$$

whose algebras, sets $Z$ with a function $h \colon \Sigma Z \to Z$, are the sets with an operation of arity
$\mathrm{ar}(\sigma)$ for each $\sigma$.

For a set $X$ of variables, the set $TX$ of **$\Sigma$-terms over $X$** is the smallest set that contains a
copy of each $x \in X$ and, with terms $t_1, \dots, t_n$ and an operator $\sigma$ of arity $n$, the formal
expression $\sigma(t_1, \dots, t_n)$: these are the
[terms of the first-order language](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
whose function symbols are the operators. It is a $\Sigma$-algebra by formation of terms. It is the free
$\Sigma$-algebra on $X$: for every $\Sigma$-algebra $(Z, h)$ and every function $g \colon X \to Z$ there is
exactly one algebra morphism $g^* \colon TX \to Z$ that extends $g$, the
[evaluation of terms](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md).

Hence $T$ is a [monad](../../../../CategoryTheory/monads/monads-on-a-category/statement.md) on $\mathbf{Set}$. For $f \colon X \to Y$ the function $Tf \colon TX \to TY$ replaces each
variable $x$ by $f(x)$; the unit $X \to TX$ is the inclusion of the variables, and the multiplication
$TTX \to TX$ evaluates a term whose variables are terms.

## Expansion

A good expansion adds a definition page for the algebras of an endofunctor, and states the universal
property on a page of its own.

## Depends on

- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Monads on a category](../../../../CategoryTheory/monads/monads-on-a-category/statement.md)
- [Terms of a first-order language](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Evaluation of terms in a structure](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)

## Proof depends on

- [The monad of an adjunction](../../../../CategoryTheory/monads/the-monad-of-an-adjunction/statement.md)

## Sources

- The universal property is derived here. For the definitions of the functor of a signature and of its free monad, with terms, inclusion of variables
  and substitution: D. Turi and G. Plotkin, "Towards a mathematical operational semantics", LICS 1997, 280–291,
  [doi:10.1109/LICS.1997.614955](https://doi.org/10.1109/LICS.1997.614955), Section 2, around (7) (not read; unverified).

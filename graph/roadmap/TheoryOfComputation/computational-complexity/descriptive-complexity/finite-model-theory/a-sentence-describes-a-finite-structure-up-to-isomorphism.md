# A first-order sentence describes a finite structure up to isomorphism

Let $\sigma$ be a finite relational signature. In a $\sigma$-structure with an infinite universe satisfaction is defined by the same recursion as in a [finite one](first-order-logic-on-finite-structures.md).

1. For every finite $\sigma$-structure $\mathfrak A$ there is a first-order sentence $\delta_{\mathfrak A}$ over $\sigma$ such that a $\sigma$-structure $\mathfrak B$, finite or not, satisfies $\delta_{\mathfrak A}$ if and only if $\mathfrak B$ is isomorphic to $\mathfrak A$. If the universe of $\mathfrak A$ is $\{a_1,\dots,a_n\}$ with $n$ different elements, one can take

    $$
    \delta_{\mathfrak A}=\exists x_1\cdots\exists x_n\Bigl(\bigwedge_{i<j}\neg\,x_i=x_j\ \wedge\ \forall y\bigvee_{i=1}^ny=x_i\ \wedge\bigwedge_{(R,\bar\imath)\,:\,a_{\bar\imath}\in R^{\mathfrak A}}R(x_{\bar\imath})\ \wedge\bigwedge_{(R,\bar\imath)\,:\,a_{\bar\imath}\notin R^{\mathfrak A}}\neg R(x_{\bar\imath})\Bigr),
    $$

    where $R$ runs through the symbols of $\sigma$ and $\bar\imath=(i_1,\dots,i_r)$ through the tuples of indices of the length of its arity, $a_{\bar\imath}=(a_{i_1},\dots,a_{i_r})$ and $x_{\bar\imath}=(x_{i_1},\dots,x_{i_r})$. Empty conjunctions are left out.
2. Two finite $\sigma$-structures that satisfy the same first-order sentences are isomorphic.
3. Let $\mathcal K$ be a class of finite $\sigma$-structures. The Boolean queries on $\mathcal K$ that are first-order definable are closed under complements in $\mathcal K$, finite unions and finite intersections. Every Boolean query on $\mathcal K$ that consists of finitely many isomorphism classes, and every one whose complement in $\mathcal K$ does, is first-order definable.

So a Boolean query on $\mathcal K$ that is not first-order definable contains infinitely many isomorphism classes, and so does its complement in $\mathcal K$.

## Depends on

- [First-order logic on finite structures and the queries it defines](first-order-logic-on-finite-structures.md)

## Proof depends on

- [First-order satisfaction is invariant under isomorphism](first-order-satisfaction-is-invariant-under-isomorphism.md)

## Related results

- [Even cardinality is not first-order definable](even-cardinality-is-not-first-order-definable.md), for a query that is not definable
- [Ehrenfeucht–Fraïssé theorem](ehrenfeuchtfraisse-theorem.md)

## Expansion

Compare item 1 with the corresponding lemma in Chapter 3 of the book cited below and give the place.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, Chapter 3 (not read; unverified): background, for the description of a finite structure by a sentence.
- The three items in this form and their proofs are derived here.

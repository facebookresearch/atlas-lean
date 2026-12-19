# Mal'tsev polymorphisms characterize strong rectangularity

**Lemma (Dyer–Richerby, Lemma 5).** Let $\Gamma$ be a finite set of relations, including equality, on a finite domain $D$ with at least two elements. A primitive-positive relation over $\Gamma$ is the relation on the free variables of an existentially quantified conjunction of $\Gamma$-atoms. The language $\Gamma$ is *strongly rectangular* if every such relation of arity at least two is rectangular when its coordinates are split into two nonempty groups. For the resulting relation on pairs of tuples, rectangularity means that $(a,c),(a,d),(b,d)$ in the relation force $(b,c)$ to be in it.

The language is strongly rectangular if and only if it admits a *Mal'tsev polymorphism*: an operation $m:D^3\to D$ that preserves each relation in $\Gamma$ under coordinatewise application to three tuples and satisfies

$$
m(a,b,b)=m(b,b,a)=a \qquad (a,b\in D).
$$

**Proof.** If $m$ is a Mal'tsev polymorphism, it preserves every primitive-positive relation over $\Gamma$. Applying it coordinatewise to $(a,c),(a,d),(b,d)$ gives $(b,c)$ by the two identities.

Conversely, for every relation in $\Gamma$ and every ordered triple of its tuples, form a copy of that relation's constraint on fresh variables. The conjunction has three distinguished satisfying assignments: the $i$th assignment uses the $i$th tuple of each ordered triple, for $i=1,2,3$. Identify variables on which the three assignments give the same ordered triple of values. Project the resulting solution relation onto the variables where the first two values agree or the last two values agree. Put variables of the first kind on the left and the others on the right. Both groups occur because equality belongs to $\Gamma$ and $D$ has at least two elements.

On the left, the first and second assignments agree; on the right, the second and third agree. Rectangularity therefore gives a projected solution with the left part of the third assignment and the right part of the first. Extend it to a solution before projection. For each triple of values indexing an identified variable, define $m$ of that triple to be the variable's value in this solution. On triples not represented by a variable, return the first entry unless the first two agree, in which case return the third. The projected solution enforces the Mal'tsev identities on the represented triples. The constraint for each ordered triple of tuples enforces preservation of its relation.

## Depends on

- [Rectangular relations have complete bipartite blocks](rectangular-relations-complete-bipartite-blocks.md)

## Proof depends on

- [Polymorphisms preserve primitive-positive relations](polymorphisms-preserve-primitive-positive-relations.md)

## Sources

- M. Dyer and D. Richerby, “An effective dichotomy for the counting constraint satisfaction problem,” *SIAM Journal on Computing* 42(3):1245–1274, 2013, [doi:10.1137/100811258](https://doi.org/10.1137/100811258). [arXiv:1003.3879v4](https://arxiv.org/pdf/1003.3879v4), §§2.1–2.3, pp. 5–6, and §3, definition of strong rectangularity and Lemma 5, pp. 7–9.

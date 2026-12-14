# Dekker's hypersimple deficiency sets

Dekker showed that every noncomputable computably enumerable set has the same Turing degree as a hypersimple set, namely the deficiency set of any one-one computable enumeration of it; hence every nonzero c.e. Turing degree contains a hypersimple set.

**Theorem (Dekker, 1954).** Let $D_0, D_1, D_2, \dots$ be the canonical numbering of the finite subsets of $\mathbb{N}$ ($D_u$ is the set whose binary characteristic string is the binary expansion of $u$). A *disjoint strong array* is a sequence $(D_{g(n)})_{n \in \mathbb{N}}$ of pairwise disjoint finite sets with $g \colon \mathbb{N} \to \mathbb{N}$ total computable. A set $H \subseteq \mathbb{N}$ is *hypersimple* if $H$ is computably enumerable, $\mathbb{N} \setminus H$ is infinite, and there is no disjoint strong array $(D_{g(n)})_n$ with $D_{g(n)} \cap (\mathbb{N} \setminus H) \ne \emptyset$ for every $n$. Let $A \subseteq \mathbb{N}$ be computably enumerable and not computable (so $A$ is infinite), and let $f \colon \mathbb{N} \to \mathbb{N}$ be a total computable injective function with range $A$. Then the *deficiency set*

$$
D_f = \{ s \in \mathbb{N} : f(t) < f(s) \text{ for some } t > s \}
$$

is hypersimple and $D_f \equiv_T A$. Consequently every Turing degree $\mathbf{a} \ne \mathbf{0}$ that contains a computably enumerable set contains a hypersimple set; in particular, since hypersimple sets are simple, it contains a simple set.

## Expansion

Call $s \notin D_f$ a *true stage*: then $f(t) > f(s)$ for all $t > s$, so every element of $A$ below $f(s)$ already lies in $\{f(0), \dots, f(s)\}$. $D_f$ is c.e. because its defining condition is an unbounded existential search. Its complement is infinite: for every $s$, the stage $t \ge s$ at which $f$ attains its minimum on $\{s, s+1, \dots\}$ (it exists since $f$ is injective with values in $\mathbb{N}$) is a true stage. For $A \le_T D_f$: to decide $x \in A$, use the oracle to find a true stage $s$ with $f(s) > x$ (there are infinitely many true stages and $f$ is injective, so one exists), and answer whether $x \in \{f(0), \dots, f(s)\}$. For $D_f \le_T A$: $s \in D_f$ exactly when some element of $A$ smaller than $f(s)$ is not in $\{f(0), \dots, f(s)\}$, which the oracle for $A$ decides by checking the finitely many numbers below $f(s)$.

For hypersimplicity, suppose a disjoint strong array $(D_{g(n)})_n$ meets $\mathbb{N} \setminus D_f$ in every member. Given $x$, only finitely many $s$ satisfy $f(s) \le x$, so by disjointness one can effectively find $n$ such that $f(s) > x$ for all $s \in D_{g(n)}$; that member contains a true stage $s$ with $f(s) > x$, hence $x \in A$ exactly when $x \in \{f(0), \dots, f(\max D_{g(n)})\}$. This would make $A$ computable, a contradiction.

Key unstated prerequisites needed before this node is ready for formalization:

- The canonical numbering $(D_u)_u$ of finite sets and disjoint strong arrays, with the equivalent formulation of hypersimplicity via hyperimmune complements.
- Every infinite c.e. set is the range of a total computable injective function.
- Turing reducibility and the degree of a set, used for $D_f \equiv_T A$.
- Hypersimple sets are simple: a disjoint strong array of singletons covering an infinite c.e. subset of the complement would contradict hypersimplicity.

## Depends on

- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Simple set](../productive-creative-simple-and-immune-sets/simple.md)

## Proof depends on

- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Simple set](../productive-creative-simple-and-immune-sets/simple.md)
- [Immune set](../productive-creative-simple-and-immune-sets/immune.md)

## Sources

- J. C. E. Dekker, "A theorem on hypersimple sets", *Proceedings of the American Mathematical Society* 5(5) (1954), 791–796, [https://doi.org/10.1090/s0002-9939-1954-0063995-6](https://doi.org/10.1090/s0002-9939-1954-0063995-6) (main theorem: the deficiency set of a one-one enumeration is hypersimple and of the same degree).

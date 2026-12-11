# Aperiodic finite monoids

A monoid $M$ is *aperiodic* when the powers of every element eventually stabilize: for every $x \in M$ there is a natural number $n$ with $x^{n+1} = x^n$. The definition applies to every monoid, finite or infinite. A finite group is aperiodic only when it is trivial, since $x^{n+1} = x^n$ forces $x = 1$ when $x$ is invertible.

The following characterizations are not part of this definition. For a finite monoid $M$, aperiodicity is equivalent to every subsemigroup of $M$ that is a group being trivial, and to $M$ being [$\mathcal{H}$-trivial](../green-s-relations/is-htrivial.md) in the sense of [Green's relations](../green-s-relations/README.md). The finite aperiodic monoids form a [variety of finite monoids](varieties-of-finite-monoids.md), denoted $\mathbf{A}$; see [the aperiodic finite monoids form a pseudovariety](eilenberg-varieties-pseudovarieties-and-sch-tzen/aperiodic-is-pseudovariety.md).

## Sources

- S. Eilenberg, *Automata, Languages, and Machines*, Vol. B, Academic Press, 1976, Chapter V, Example 3.3 (the finite aperiodic monoids, those satisfying $x^{n+1} = x^n$); the definition here also applies to infinite monoids.
- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746, author's copy <https://www.irif.fr/~jep/PDF/HandBook.pdf>: Section 5.1, the paragraph on aperiodic monoids ($x^n = x^{n+1}$, group-freeness, $\mathcal{H}$-triviality and the variety $\mathbf{A}$), with Proposition 2.1.

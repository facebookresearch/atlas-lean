# Finite data for operations on hereditarily orbit-finite sets

Over equality atoms there are finite representations of atoms and hereditarily orbit-finite sets on which the following operations are effective. A set is *hereditarily orbit-finite* if it is orbit-finite, its elements are orbit-finite, and so on recursively down to atoms or the empty set.

- Test the basic atom relation (equality), and test equality of two represented sets.
- Form a singleton from an atom or a set, and form the union of two sets.
- Given a set $X$, compute a finite support for $X$ as a list of atoms; the support need not be specified in advance.
- Given $X$ and a finite set $S$ of atoms, list the orbits under permutations fixing $S$ pointwise that **intersect** $X$. This operation does not assume that $S$ supports $X$.
- Test whether $X$ is empty and, if not, produce an element.

These are operations on finite representations without atoms.

## Depends on

- [Orbit-finiteness with respect to a finite support](../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite.md)

## Proof depends on

- [Enlarging a finite set of fixed atoms splits each orbit finitely](finite-refinement-of-atom-orbits.md)

## Sources

- Mikołaj Bojańczyk and Szymon Toruńczyk, [Imperative Programming in Sets with Atoms](https://doi.org/10.4230/LIPIcs.FSTTCS.2012.4), FSTTCS 2012, §1, pp. 7–9, “Hereditarily orbit-finite sets,” Definition 3 and Theorem 4 (the equality-atom case; see also footnotes 4 and 5).

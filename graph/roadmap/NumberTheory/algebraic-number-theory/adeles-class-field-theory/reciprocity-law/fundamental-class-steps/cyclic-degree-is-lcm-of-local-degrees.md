# Cyclic extensions have degree equal to the lcm of their local degrees

Let $L/K$ be a cyclic extension of number fields of degree $n$. For each place $v$ of $K$ let
$n_v = [L_w : K_v]$ be the local degree at a place $w$ of $L$ above $v$, which does not depend on the choice of
$w$. Then $n$ is the least common multiple of the $n_v$.

Milne's proof. Let $S$ be a finite set of places of $K$ containing the infinite places and the places that
ramify in $L$. For $v \notin S$ the Frobenius element of $v$ in $\mathrm{Gal}(L/K)$ has order $n_v$, the
residue degree of $v$ in $L$. The Frobenius elements of the places outside $S$
[generate](../../cohomology-of-idele-classes/frobenius-elements-generate.md) $\mathrm{Gal}(L/K)$, the
surjectivity of the Artin map in the [reciprocity law](../global-reciprocity-law.md). A cyclic group generated
by elements of orders $n_v$ has order their least common multiple, so the least common multiple of the $n_v$
for $v \notin S$ is $n$; as every $n_v$ divides $n$, so is that of all the $n_v$.

## Depends on

- [Places of a number field](../../places-of-a-number-field/place.md), for the places $v$ and the local degrees

## Proof depends on

- [Frobenius elements generate the Galois group of a solvable extension](../../cohomology-of-idele-classes/frobenius-elements-generate.md), for the Frobenius elements of the places outside $S$ generating $\mathrm{Gal}(L/K)$ (its part 2)
- [Global reciprocity law](../global-reciprocity-law.md), the surjectivity of the Artin map that Milne cites
- [The global Artin map at unramified places](../artin-map-at-unramified-places.md), for the Frobenius element of an unramified place as the image of a uniformizer

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Section VIII.4, Lemma 4.1 with its proof (p. 240), which
  cites the reciprocity law in the form of Corollary VII.4.8.

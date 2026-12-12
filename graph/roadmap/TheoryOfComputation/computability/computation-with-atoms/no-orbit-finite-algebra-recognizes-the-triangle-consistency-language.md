# No orbit-finite algebra recognizes the triangle consistency language

No [orbit-finite algebra](orbit-finite-algebra-recognition.md) recognizes the [triangle consistency language](triangle-consistency-language.md).

The source proves this by reducing membership on connected triangulations to the parity of their conflicts and constructing large toroidal triangulations. Lemma III.5 shows that for a fixed orbit-finite algebra there is a $k$ such that, on every sufficiently large torus, every term and valuation ignore all but at most $k$ of its $\approx$-triangles. A recognizing term cannot ignore any of them, since flipping a single $\approx$-triangle of a connected triangulation changes membership by Lemma III.4; this is impossible once the torus has more than $k$ $\approx$-triangles.

## Depends on

- [Orbit-finite algebra recognition of atom languages](orbit-finite-algebra-recognition.md)
- [The triangle consistency language](triangle-consistency-language.md)

## Proof depends on

- [Least finite support of an element](../../../ComputerScience/programming-language-semantics/nominal-sets/supp.md)

## Sources

- M. Bojańczyk, B. Klin, S. Lasota and S. Toruńczyk, “Turing Machines with Atoms”, *LICS 2013*, [doi:10.1109/LICS.2013.24](https://doi.org/10.1109/LICS.2013.24), Theorem III.3, Lemmas III.4, III.5 and III.7, and Fact III.6.

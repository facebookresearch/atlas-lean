# Checking membership after permuting a represented element

Let $X$ be a legal orbit-finite set over equality atoms, and let $S$ be a finite support of $X$. The orbits used to describe $X$ are taken under permutations fixing $S$ pointwise. The permutation given to the representation algorithm, however, may be **any** finite permutation of the atoms. Only the input element $x$ is promised to belong to $X$.

## Expansion

Supply the effective membership step in the construction of a bit-string representation $e$ for $X$. Given the code $e(x)$ and the finite permutation $\pi$, the algorithm must terminate in both cases: return the code $e(\pi x)$ when $\pi x\in X$, and report an error when $\pi x\notin X$. Account for permutations that move atoms of $S$; computing within a single orbit of the group fixing $S$ does not address the error case. This is an obligation on the construction, not an assumption that membership in $X$ is supplied as an oracle.

## Depends on

- [Orbit-finiteness with respect to a finite support](../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite.md)
- [Set support and invariance of membership](../../../ComputerScience/programming-language-semantics/nominal-sets/set-support-iff.md)
- [Group of finitely supported permutations](../../../ComputerScience/programming-language-semantics/nominal-sets/fin-perm.md)

## Proof depends on

- [Single orbits of nominal sets over equality atoms](single-orbit-presentations-over-equality-atoms.md)
- [Set support and invariance of membership](../../../ComputerScience/programming-language-semantics/nominal-sets/set-support-iff.md)

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, [Turing Machines with Atoms](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics13.pdf), LICS 2013, §II, “Orbit-finite sets,” and §IV-A, “Representations,” especially the input and the two possible outputs of the algorithm.
- Mikołaj Bojańczyk, Bartek Klin and Sławomir Lasota, [Automata with Group Actions](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics11.pdf), LICS 2011, §V, Theorem 10 and Example 17 (the single-orbit presentation).

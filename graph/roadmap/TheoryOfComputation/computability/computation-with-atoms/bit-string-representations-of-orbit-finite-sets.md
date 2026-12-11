# Bit-string representations of orbit-finite sets with atoms

Every legal orbit-finite set $X$ over countably infinite equality atoms has a representation function. This is an injection $e:X\to\{0,1\}^*$ with the following algorithm: given $e(x)$ for $x\in X$ and a finite permutation $\pi$ of the atoms, compute $e(\pi x)$ if $\pi x\in X$, and report an error otherwise. Atoms are represented by natural numbers; a finite permutation, which moves only finitely many atoms, can be given by listing the atoms it moves and their images.

Here *legal* means that $X$ and its elements, recursively, have finite support. A finite support $S$ fixes $X$ in the sense that every permutation fixing $S$ pointwise preserves $X$. Orbit-finiteness means that for some such $S$, the elements of $X$ fall into finitely many orbits under those permutations. The algorithm takes an arbitrary finite permutation, not just one fixing $S$.

## Depends on

- [Orbit-finiteness with respect to a finite support](../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite.md)
- [Group of finitely supported permutations](../../../ComputerScience/programming-language-semantics/nominal-sets/fin-perm.md)

## Proof depends on

- [Single orbits of nominal sets over equality atoms](single-orbit-presentations-over-equality-atoms.md)
- [Checking membership after permuting a represented element](membership-after-permuting-a-represented-element.md)

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, [Turing Machines with Atoms](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics13.pdf), LICS 2013, §II, “Legal sets with atoms” and “Orbit-finite sets”; §IV-A, “Representations” (definition and existence).
- Mikołaj Bojańczyk, Bartek Klin and Sławomir Lasota, [Automata with Group Actions](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics11.pdf), LICS 2011, §V, Theorem 10, Example 17 and the passage on finite families of single-orbit representations following Theorem 11.

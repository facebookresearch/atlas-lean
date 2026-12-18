# Nondeterministic polynomial time exceeds deterministic semidecidability over equality atoms

Over equality atoms, there is an orbit-finite input alphabet and a language that is decidable in nondeterministic polynomial time but is not semidecidable by any deterministic Turing machine with atoms. The witness is the [triangle consistency language](triangle-consistency-language.md).

The quantifier over input alphabets is essential: this is a separation for a structured orbit-finite alphabet, not for ordinary binary strings. In particular it implies that deterministic and nondeterministic polynomial time differ in the model of sets with equality atoms, but it does not resolve the classical $\mathsf P$ versus $\mathsf{NP}$ problem.

## Depends on

- [The triangle consistency language](triangle-consistency-language.md)
- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)

## Proof depends on

- [The triangle consistency language is in nondeterministic polynomial time](triangle-consistency-language-in-nondeterministic-polynomial-time.md)
- [Deterministic atom-machine languages have orbit-finite algebra recognizers](deterministic-atom-machine-languages-have-orbit-finite-algebra-recognizers.md)
- [No orbit-finite algebra recognizes the triangle consistency language](no-orbit-finite-algebra-recognizes-the-triangle-consistency-language.md)

## Sources

- M. Bojańczyk, B. Klin, S. Lasota and S. Toruńczyk, “Turing Machines with Atoms”, *LICS 2013*, [doi:10.1109/LICS.2013.24](https://doi.org/10.1109/LICS.2013.24), Theorem III.1, §II “Complexity classes”, and §§III-A–III-C.

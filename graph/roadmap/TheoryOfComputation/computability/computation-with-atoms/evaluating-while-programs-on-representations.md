# Evaluating while programs with atoms on finite representations

Fix countably infinite equality atoms. There is a single program without atoms with the following behavior. Its inputs are a while program with atoms $I$ and a valuation $\nu$ of the variables in $I$, both given using finite representations of the program and its data. If execution of $I$ from $\nu$ diverges, the evaluator diverges. If that execution terminates with valuation $\mu$, the evaluator terminates and outputs a representation of $\mu$.

In this language an atom variable contains an atom or is undefined, and a set variable holds a hereditarily orbit-finite set. An instruction acts as a partial function on valuations. The language has assignment, conditionals, a sequential `while`, and a parallel `for` over elements of the appropriate type. The evaluator takes the *initial valuation* as input; the theorem is not restricted to running closed programs from empty variables.

## Depends on

- [Finite data for operations on hereditarily orbit-finite sets](finite-data-for-hereditarily-orbit-finite-sets.md)
- [While programs over equality atoms](while-programs-over-equality-atoms.md)

## Proof depends on

- [Finite data for operations on hereditarily orbit-finite sets](finite-data-for-hereditarily-orbit-finite-sets.md)

## Sources

- Mikołaj Bojańczyk and Szymon Toruńczyk, [Imperative Programming in Sets with Atoms](https://doi.org/10.4230/LIPIcs.FSTTCS.2012.4), FSTTCS 2012, §2.1, pp. 9–11, “Syntax,” “Semantics” and Theorem 5, using the representations of Theorem 4 (specialized to equality atoms).

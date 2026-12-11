# While programs over equality atoms

A while program over countably infinite equality atoms has two types of variable. An `atom` variable holds an atom or is undefined. A `set` variable holds a hereditarily orbit-finite set. The program declares its variables; by default atom variables start undefined and set variables start empty.

There is a constant for each atom, together with constants for the empty set and the set of all atoms. Expressions test the atom relations, membership and equality; on sets they form unions, intersections and differences. A singleton can be formed from a value of either type. The operation `theunique` extracts the atom from a singleton containing an atom and is undefined otherwise.

Instructions are type-correct assignments, conditionals, `while` loops, and [parallel `for` loops](parallel-iteration-over-sets-with-atoms.md). In a conditional or a `while` test the true value is $\{\varnothing\}$; false is represented by $\varnothing$. Execution of a program is a partial function from valuations of its variables to valuations: a nonterminating execution has no resulting valuation.

## Depends on

- [Finite data for operations on hereditarily orbit-finite sets](finite-data-for-hereditarily-orbit-finite-sets.md)
- [Parallel iteration over sets with atoms](parallel-iteration-over-sets-with-atoms.md)

## Proof depends on

None.

## Sources

- Mikołaj Bojańczyk and Szymon Toruńczyk, [Imperative Programming in Sets with Atoms](https://doi.org/10.4230/LIPIcs.FSTTCS.2012.4), FSTTCS 2012, §2.1, pp. 9–11, “The datatype,” “Syntax” and “Semantics” (equality atoms).

# Parallel iteration over sets with atoms

A while program with atoms can iterate over all the elements of a hereditarily orbit-finite set without choosing an enumeration. The iterations read separate copies of the same input valuation.

Take equality atoms, a decidable homogeneous structure. Variables hold atoms (possibly undefined) or hereditarily orbit-finite sets. In a command `for x in X do I`, use the elements of $X$ whose type matches the loop variable. For each such element $a$, execute $I$ starting with $x=a$ and the other variables as in the incoming valuation. If any of these executions diverges, the loop diverges. In the terminating case, a set-valued output variable takes the union of its values over the branches. An atom-valued variable can return an atom only when the branches agree on a unique atom; the loop is not a rule for selecting an arbitrary element.

For example, if a set-valued variable is empty at the entrance and each branch inserts just its atom into it, the output is the set of all atoms visited. If there are no elements of the loop variable's type, every set-valued variable becomes $\emptyset$, even a variable that the body never assigns. The agreement condition then singles out no atom; the empty iteration is not a no-op. The parallelism describes a mathematical operation, not infinitely many processors completing an infinite enumeration.

## Depends on

- [Nominal set](../../../ComputerScience/programming-language-semantics/nominal-sets/nominal-set.md)
- [Orbit Finite](../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite.md)
- [Nondeterministic nominal automaton](../../undecidable-problems/automata-over-data-and-structures/nominal-automata/nominal-automata-and-residual-nominal-automata.md)

## Proof depends on

None.

## Sources

- Mikołaj Bojańczyk and Szymon Toruńczyk, [Imperative Programming in Sets with Atoms](https://doi.org/10.4230/LIPIcs.FSTTCS.2012.4), FSTTCS 2012, §2, “Syntax” and “Semantics,” pp. 9–11, especially equations (1) and (2).

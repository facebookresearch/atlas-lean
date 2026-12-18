# Instances given by a variable count, Boolean rows and a budget

An instance is a triple $(n, M, K)$: a natural number $n$, an ordered list $M$ of lists of Booleans, and a natural budget $K$. The rows may repeat and may have any length, including lengths other than $n$; read in variable order, a row of length $n$ is a truth assignment on the $n$ variables.

## Remarks

- The same triples are the instances of MINIMUM DISJUNCTIVE NORMAL FORM ([Feasible instances of MINIMUM DISJUNCTIVE NORMAL FORM](minimum-disjunctive-normal-form-feasible.md)). In both problems, well-formedness asks that every row have length $n$ and that the budget be positive ([Well-formed instances of HORN CORE](well-formed-2-2.md), [Well-formed instances of MINIMUM DISJUNCTIVE NORMAL FORM](well-formed-2-4.md)); HORN CORE's also excludes repeated rows.

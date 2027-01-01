# Array fold programs

Fix $m\ge1$. An *array fold program* with $m$ vector components is a finite list of guarded branches whose guards the source requires to be mutually exclusive. The source does not say whether that requirement ranges over every valuation of the outer terms or only the interpretation of a formula. Its implicit variables are the current array element $e$, the current integer index $i$, counters $c_1,\dots,c_{m-1}$ and a finite-state control variable $s$. The outer terms described below may use free integer and array variables of the surrounding formula; each contributes a fixed integer value to the program.

An atomic guard compares one of $e,i,c_k$ with an integer term $T$, or compares $s$ with an integer constant, using one of $<,>,=,\ne$. The term $T$ contains no implicit variable (it may contain an array variable, as in $e=|b|$): it is evaluated once in the outer interpretation, not recomputed from the fold state. Equivalently, its value is a fixed integer input to the program; Definition 2 of the source replaces each such term by a fresh free integer variable constrained at formula level. Guards are conjunctions of atomic guards. An update increments a counter by an integer constant, assigns an integer constant to $s$, skips, breaks, or combines updates, with at most one update to each implicit variable in a branch. An implicit catch-all branch breaks when no written guard holds.

The program's control-flow graph has the initial state $0$ and every constant assigned to $s$ as vertices. A branch gives an edge from each state satisfying its state guards to the state it assigns, or back to the same state when it does not update $s$. Inside each strongly connected component, every update of a fixed counter is nondecreasing, or every such update is nonincreasing. Different components may use different directions.

To run a program over a finite integer sequence $a$, start with a vector $(i,c_1,\dots,c_{m-1})\in\mathbb Z^m$ and state $s=0$. Before reading an element, stop and return the current vector if $i<0$ or $i\ge |a|$. Otherwise read $e=a[i]$ and evaluate the unique enabled branch, using the implicit catch-all if necessary. A breaking branch returns the current vector without applying its other updates or advancing the index. A nonbreaking branch applies its counter and state updates simultaneously, preserves every component it does not update, increases $i$ by $1$, and repeats. Thus the fold's own element access never evaluates an out-of-bounds read.

## Depends on

- [Strongly connected vertices](../../../ComputerScience/graph-algorithms/traversal-and-connectivity/strongly-connected-components/strongly-connected.md)

## Sources

- P. Daca, T. A. Henzinger and A. Kupriyanov, "Array Folds Logic", in *Computer Aided Verification (CAV 2016)*, Lecture Notes in Computer Science, Springer, 2016, pp. 230–248, doi:[10.1007/978-3-319-41540-6_13](https://doi.org/10.1007/978-3-319-41540-6_13); arXiv:1603.06850v3, Section 2.1 and Table 1 (branch syntax, implicit variables, catch-all branch and the control-flow restriction), and Section 2.2, Table 2 and rules 2–7 (operational semantics, bounds check, simultaneous updates and `break`).

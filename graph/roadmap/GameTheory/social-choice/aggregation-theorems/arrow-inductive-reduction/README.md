# Inductive reduction of Arrow's theorem

A social welfare function for $n \ge 2$ voters and $m + 1 \ge 4$ alternatives that is unanimous, independent of irrelevant alternatives and non-dictatorial gives one with the same three properties for the same $n$ voters and $m$ alternatives, and one for $n + 1$ voters and $m \ge 3$ alternatives gives one for $n$ voters and the same $m \ge 3$ alternatives; so a counterexample to Arrow's theorem would give one for two voters and three alternatives, a finite case a computer can check.

## Idea

Tang and Lin observe that [Arrow's impossibility theorem](../../arrow-s-impossibility-theorem/README.md) follows by induction from a single finite base case. Their Lemmas 1 and 2 turn a counterexample for $m + 1$ alternatives into one for $m$, and one for $n + 1$ voters into one for $n$, by explicit constructions given in the source; iterating reduces every case to two voters and three alternatives, which the source checks by computer.

## Statements

- [Removing an alternative preserves counterexamples to Arrow's theorem](removing-an-alternative-preserves-arrow-counterexamples.md)
- [Merging two voters preserves counterexamples to Arrow's theorem](merging-voters-preserves-arrow-counterexamples.md): the step on the number of voters

## Sources

- F. Lin and P. Tang, "Computer-Aided Proofs of Arrow's and Other Impossibility Theorems", *Proceedings of the 23rd AAAI Conference on Artificial Intelligence* (AAAI 2008), the version read here, on F. Lin's page: <https://cse.hkust.edu.hk/faculty/flin/papers/arrow-aaai08.pdf>; journal version P. Tang and F. Lin, "Computer-aided proofs of Arrow's and other impossibility theorems", *Artificial Intelligence* (2009), <https://doi.org/10.1016/j.artint.2009.02.005>.

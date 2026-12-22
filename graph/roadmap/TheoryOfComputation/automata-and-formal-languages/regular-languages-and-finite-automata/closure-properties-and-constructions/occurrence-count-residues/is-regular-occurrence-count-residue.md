# Regularity of occurrence-count residues

For a pattern $u$ over any alphabet with
decidable equality and $m>0$, the words whose number of contiguous copies of $u$ lies in a
fixed residue class $r$ modulo $m$ form a regular language. All matching offsets count,
including overlaps. For $u$ empty there are $|w|+1$ offsets in a word $w$, by
`Cslib.Algorithms.Lean.StringMatching.occurrences_nil`.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 1(e), printed p. 21 (PDF p. 56), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for binary $0110$ parity; arbitrary patterns and residues are treated here.

# Fewer than $n$ letters suffice to test equality of the entire length-count responses

Two final sets on the same transition table have identical accepted-word counts at
every length if and only if their signatures sum to the same vector on the first
$n$ lengths, including zero. All final tables are identifiable precisely if no two
disjoint subsets, other than two empty sets, give the same truncated sum. This is
not equivalence from tests that reveal the verdict for each separate word.

## Sources

- J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3, §3.2, deterministic runs, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives finite deterministic automata. The bounded aggregate test is local. Proved here.

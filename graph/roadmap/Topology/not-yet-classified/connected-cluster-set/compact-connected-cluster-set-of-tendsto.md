# A sequence confined eventually to a compact set has connected limits if its jumps vanish

In a metric space, suppose a sequence is eventually in a compact set and the distances between
consecutive terms tend to zero. Its set of subsequential limits is nonempty, compact and
connected. No connectedness of the containing set is needed.

## Sources

- proved here. For the related existence of a convergent subsequence of a bounded complex sequence see Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.7, p. 143, https://www.jirka.org/ra/. Mathlib supplies `tendsto_subseq_of_bounded`; the connectedness conclusion uses the additional assumption on the jumps.

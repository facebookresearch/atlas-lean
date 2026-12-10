# Example 5

A deterministic automaton with `k` registers for `kthLastEqLast k`. A control
state `(j, full, acc)` holds the number `j` of letters read so far modulo `k`, whether at least
`k - 1` letters have been read, and whether the word read so far is accepted. Register `i` holds
the letter at the latest position congruent to `i` modulo `k`; before overwriting register `j`,
the automaton compares the current letter with register `j + 1 mod k`, which holds the letter that
becomes the `k`-th last one.

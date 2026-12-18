# The half of a regular language is regular

If $L$ is regular, the language of
words $w$ satisfying $ww\in L$ is regular.

This is also the case $N=\{2\}$ of `IsRegular.exists_power_mem`, via
`half_eq_setOf_exists_power_mem`.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018, Lecture 4, Lemma 4.5, pp. 14–15 (not read; unverified), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lemma proves regularity of the double-word preimage for a finite alphabet using a guessed halfway state. Here a finite recognizing monoid gives the result for any alphabet.

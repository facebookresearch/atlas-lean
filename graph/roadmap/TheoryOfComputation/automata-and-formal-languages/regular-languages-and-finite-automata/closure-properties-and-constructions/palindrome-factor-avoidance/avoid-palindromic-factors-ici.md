# Two consecutive window sizes detect the whole threshold

For words on any alphabet,
excluding palindromic factors at lengths `k` and `k + 1` excludes them at every length from
`k` onwards. At `k = 0` neither language contains any word.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 4(u), p. 23, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks to classify the binary language with cutoff three. The equivalence with two consecutive window sizes for every cutoff, including zero, is proved here.

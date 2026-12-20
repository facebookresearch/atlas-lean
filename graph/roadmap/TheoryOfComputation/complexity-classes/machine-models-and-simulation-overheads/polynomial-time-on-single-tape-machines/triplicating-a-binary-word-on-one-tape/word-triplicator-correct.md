# A single tape suffices for three ordered copies

For every binary input, a finite run
reaches the accepting state with the head at the origin. Its entire tape then agrees with the
initial tape for `w ++ w ++ w`, so every cell outside the three copies is blank.

## Sources

- Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 6, Exercise 2(a), p. 16, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks to triplicate a binary word, not for a particular table or cleanup proof. The exact final tape, accepting state and return to the origin for this machine are proved here.

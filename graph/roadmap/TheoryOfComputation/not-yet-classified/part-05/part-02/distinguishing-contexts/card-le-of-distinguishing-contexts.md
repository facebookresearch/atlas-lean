# Two-sided distinguishability bounds the size of a family of words

Suppose a DFA with
$q$ states recognizes $L$. If each pair of distinct members of a finite indexed family of words
is distinguished by some common prefix and common suffix, the family has size at most $q^q$.
To distinguish a pair means that surrounding the two words by the same prefix and suffix
makes exactly one of the resulting words belong to $L$.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 5(b), p. 24, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks about nonregularity for infinite binary families with ordered witnesses. The finite bound $q^q$ for distinguishability in either direction is proved here.

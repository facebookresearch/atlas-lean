# Silence rejection

Redirect each transition into the rejecting state to a fresh
nonhalting state that loops without changing the tape or head.

## Sources

- Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 7, §7.3, Lemma 1(b), p. 2, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lemma asserts existence of a machine that preserves acceptance and never rejects. The explicit transition redirection on a two-sided tape is defined here; the lecture leaves the proof to the reader.

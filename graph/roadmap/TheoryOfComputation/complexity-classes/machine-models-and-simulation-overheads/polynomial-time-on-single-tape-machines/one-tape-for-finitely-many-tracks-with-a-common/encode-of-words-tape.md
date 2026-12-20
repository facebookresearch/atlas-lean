# Initial single-tape contents for separate words

At a nonnegative position the encoded
initial tape contains the code for the symbols at that index in the $k$ words, with a blank on
each track whose word has ended. All negative positions contain the target blank, zero.

## Sources

- Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016, compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Column encoding of initial contents, generalized to separate words of different lengths on two-sided tracks.

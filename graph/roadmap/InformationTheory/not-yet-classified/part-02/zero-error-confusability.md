# Distinguishability of zero-error block codes

Fix a channel $W$ with discrete input and
output alphabets, a nonempty message set and a deterministic encoder assigning an $n$-letter
input word to each message. In $n$ independent uses of $W$, a decoder can recover every message
on every output word of positive conditional probability precisely when each distinct message
pair has a coordinate where the two input symbols have disjoint output supports. Thus the
zero-error codebooks without feedback depend only on which input pairs share a possible output,
not on the transition probabilities themselves.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §23.3.1, Remark 23.2(1), p. 451, defines the one-use confusability graph and states that it determines zero-error capacity without feedback. This formalization proves the coordinatewise disjoint-support criterion for a decoder at each fixed blocklength. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>

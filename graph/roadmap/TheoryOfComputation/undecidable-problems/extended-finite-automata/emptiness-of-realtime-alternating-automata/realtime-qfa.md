# Realtime QFA

A realtime quantum finite automaton over a finite alphabet `Alphabet`, with a finite basis
`Q` of its register: a chosen initial basis state; for each extended symbol (each letter and
each end-marker) a finite family of Kraus operators `E` with `∑ E†E = I`; and two
complementary orthogonal projections, the accepting and the rejecting outcome of the final
measurement.

# Long Choice

LONG CHOICE on bitstrings, with a fixed polynomial circuit-size bound `p`. If `x` decodes
to an instance `I` that is valid for `p`, its answers are exactly the canonical encodings of the
lists `a` with `IsSolution I a`. Undecodable or invalid inputs have exactly the empty bitstring
as an answer.

## Sources

- A. Pasarkar, C. Papadimitriou and M. Yannakakis, "Extremal Combinatorics, Iterated Pigeonhole Arguments and Generalizations of PPP", ITCS 2023, arXiv:2209.07625, Definition 1.

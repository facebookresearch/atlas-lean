# Stack discipline for MSO pebble transducers

A *pebble transducer* in the MSO model is a [string-to-string MSO interpretation](string-to-string-mso-interpretation.md) with the following restriction on consecutive output positions.

The components of the interpretation are called states. For a fixed input word, a configuration is a state together with a tuple of input positions satisfying that state's universe formula. The tuple, in coordinate order, is the pebble stack. Its length is the stack height, and its last position, if any, is the head. Configurations are consecutive if they are adjacent in the interpretation's linear order on output positions for that input. For every pair of consecutive configurations, either one stack is a prefix of the other, or both stacks have the same positive length and agree below the head.

The number of pebbles is the maximum dimension of the states; the head counts as one of them. With height bounded by $k$, there are $O(n^k)$ configurations on inputs of length $n$, since each state of dimension $j$ contributes at most $n^j$ tuples. In dimension one, stack discipline is vacuous: the empty stack is a prefix of any stack, and two one-position stacks agree below the head.

## Depends on

- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, “On the growth rates of polyregular functions”, LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), Section 1 and footnote 1 (growth bound and counting the head), Definition 3.1 (stack discipline), and the paragraph after Theorem 3.3 (dimension one).

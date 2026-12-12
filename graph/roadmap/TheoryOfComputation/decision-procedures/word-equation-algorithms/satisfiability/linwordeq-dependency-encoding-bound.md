# A potential bounds the LinWordEq dependency-interval encoding

Let $W_0$ be the two marked sides of the input equation concatenated, after the variables with an empty value have been deleted, and let $b_i$ be the bit length of the original symbol at index $i$ under the input code, with constant-length codes for markers. At a current equation $U=V$, write $k_i$ for the number of current positions $p$ whose dependency interval $D(p)$ contains $i$. Define

$$
H_d(U,V) = \sum_i b_i k_i, \qquad H_n(U,V) = \sum_i 2k_i\log_2(k_i+1), \qquad H = H_d+H_n.
$$

For each current position with interval $I$, its dependency-interval name consists of the encoded input substring $W_0[I]$ and the binary rank of the position among the positions whose interval is exactly $I$, starting at rank one. Equal names cannot identify different symbols; different names are allowed for the same symbol. The total bit length charged to substrings and ranks, summed over both sides, is at most $H_d+H_n$. This is the payload bound of Lemma 11: delimiters and prefix framing are charged only up to a constant factor, and the dependency-interval names are for the analysis, not what the machine stores.

For the substring part, each input bit charged at a position is counted once by the corresponding $b_i k_i$. For the rank part, an interval containing $i$ has at most $k_i$ positions of that exact interval, so its positive ranks use at most $2\log_2(k_i+1)$ bits apiece. Charge each rank to any one index in its nonempty interval; at most $k_i$ positions charge index $i$. Terms with $k_i=0$ contribute zero. When several names denote the same letter, using one of least cost for that letter does not increase the total. With fixed binary framing these names give a prefix-code comparison for the bound on the Huffman representation.

## Depends on

- [LinWordEq dependency intervals preserve order and substrings](linwordeq-dependency-interval-invariants.md)

## Sources

- Artur Jeż, "Word Equations in Nondeterministic Linear Space", ICALP 2017, LIPIcs 80, Article 95, https://doi.org/10.4230/LIPIcs.ICALP.2017.95, Section 3, the prefix-framing convention, Section 3.1, "Encoding of letters", and Section 3.2, Lemma 11 (pp. 95:5, 95:7 and 95:9).

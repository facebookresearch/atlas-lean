# Avoid on encoded gate lists

Decode the input bitstring as a gate-list description
using the canonical pair and list encodings. The description specifies a De Morgan circuit
(constants, negation, binary conjunction and disjunction) with $n$ inputs and $m$ outputs by
listing the two counts, the gates in order and the output wires, using binary numerals with
low bits first. For a valid circuit $C$ with $m=n+1$, the answers are the strings $y$ of length
$m$ such that $C(u)\ne y$ for every $n$-bit input $u$, in output-wire order. This includes
$n=0$, with one possible input. For a decoding error, an invalid description or $m\ne n+1$,
the only answer is the one-bit string $1$, as for a zero-input circuit outputting $0$.

## Sources

- [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2, Definition 3, p. 8)](<https://arxiv.org/abs/2106.00875v3>), restricted here to one extra output bit. The encoding and the convention outside the instance domain are fixed here.

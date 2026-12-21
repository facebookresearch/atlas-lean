# Decoding volume converse for the binary symmetric channel

Fix a binary block of length $n$, crossover probability $0\lt d<1/2$, and a deterministic code
with a finite message alphabet. Suppose every message is decoded correctly with probability
at least the noise mass of the radius-$L$ Hamming ball about its codeword. Then each decoding
region contains at least $V=\sum_{j=0}^L\binom nj$ words and the code size times $V$ is at most
$2^n$. Here a word at distance $h$ has probability $(1-d)^n[d/(1-d)]^h$. The claim only
bounds the sizes: the actual regions need not contain the balls. Codewords may repeat.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part IV, Exercise IV.32(a), p. 469. The exercise asks for the decoding region size using a binomial quantile for a binary symmetric channel with crossover strictly between zero and one half. The formulation for any qualifying radius, directly in terms of ball mass, and the summed code-size bound are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>

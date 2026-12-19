# Pairwise output affinities bound decoding error for a fixed codebook

Transmit one of finitely many messages through $n$ independent uses of a finite-output
channel $W$, with arbitrary input alphabet and codewords $c_i$. If decoding selects any
message of largest likelihood, the error probability given $i$ is at most
$\sum_{j\ne i}\prod_k\sum_y\sqrt{W(y\mid c_{ik})W(y\mid c_{jk})}$. Consequently the
uniform-message error for a nonempty message set is bounded by the mean of these row sums.
Repeated codewords, likelihood ties and zero transition probabilities are allowed.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part IV, Exercise IV.31(a), displayed code bound and additive Bhattacharyya distance, p. 469. The exercise asks for an average error bound using base-two Bhattacharyya distances for a code. The conditional bounds for each message, expressed as products of affinities with ties and repeated words permitted, and their average are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>

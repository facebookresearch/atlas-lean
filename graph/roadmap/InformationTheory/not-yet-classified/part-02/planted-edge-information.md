# Mutual information in a graph with a planted community

Choose a size-$k$ community from a finite vertex set using any positive probability law on a
finite nonempty list of candidates. Distinct unordered vertex pairs are independent given
the community: an internal edge occurs with probability $p$, every other edge with probability
$q$, where $0\lt p,q<1$. If $G$ denotes the graph, $C$ the community label and $Q$ the independent
edge law of density $q$, then $I(C;G)+D(P_G\Vert Q)=\binom{k}{2}d(p\Vert q)$ in nats.
Here $d$ is binary relative entropy. In particular even observing all edges supplies at most
the right-hand side in information, without any assumption on the decoder.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §30.3, Theorem 30.3 proof, p. 592. The proof bounds the information for a uniformly chosen community and an assortative planted graph by the number of internal edges times binary KL. The version for arbitrary positive priors, either ordering of the edge probabilities, and the exact null-divergence remainder in nats is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>

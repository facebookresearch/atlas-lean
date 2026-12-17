# Directed information is the KL cost of removing forward dependence over two uses

On finite nonempty alphabets, draw the first input $x$ from $p$, observe $y$ from $A_x$, draw
$u$ from the feedback encoder $B_{xy}$, then observe $v$ from $C_{xyu}$. Assume all these
laws are strictly positive. Keep the input policy but replace the channel by any strictly
positive output-only law $R(y,v)$. The least KL divergence from the original experiment to
these references equals $I(X;Y)+I(X,U;V\mid Y)$ in nats. The excess cost of using $R$ is
exactly the divergence from the true output-pair law to $R$, so the true output law attains
the minimum. An output-only law can generate $y$ first and then $v$ conditional on $y$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §23.2, Definition 23.5 and Lemma 23.6, pp. 449–450, give the directed-information minimum; §4.1, (4.2), p. 67, gives the one-step KL decomposition. For two uses with fixed input policy, this formalization proves the exact output-pair KL remainder for every positive reference law. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>

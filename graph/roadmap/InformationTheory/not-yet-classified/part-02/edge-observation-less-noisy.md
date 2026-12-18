# Less-noisy edge observations increase information even after conditioning

Let finitely many vertices carry arbitrarily dependent finite-alphabet labels. At each listed
edge observe its endpoint pair through one of two finite channels. Outputs are independent
given all vertex labels. For every joint law of an auxiliary target and one endpoint pair,
assume the second channel gives at least the mutual information of the first. Then it also
gives at least as much information about the target from the full transcript, conditionally on
any finite side observation jointly distributed with the labels and target. The result includes
coordinates of the vertex labels as target or side information. Entropies are in nats. For an
unnormalized mass column $v$, its weighted entropy is $\sum_u -v_u\log v_u+m\log m$, with
$m=\sum_u v_u$ and zero terms contributing zero.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §33.8, Theorem 33.19, p. 650, compares edge observations for target and conditioning subsets of vertices. The finite-alphabet statement with a joint auxiliary target and side observation and indexed edge list is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>

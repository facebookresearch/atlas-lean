# Composite independence tests realize precisely the channel coding LP powers

Fix a channel $W$ on finite nonempty alphabets and a positive message count $M$. The null
samples $X$ from a chosen prior $p$ and $Y$ from the corresponding channel row. Under each
alternative, $X$ retains that prior and $Y$ is independent with arbitrary law. Tests valued
in $[0,1]$ must accept with probability at most $1/M$ for every alternative. The attainable
null powers, multiplied by $M$, equal the attainable objectives $\sum_{xy} W(y|x)r_{xy}$
of the linear relaxation: $0\le r_{xy}\le\pi_x\le1$, $\sum_x\pi_x\le M$, and
$\sum_xr_{xy}\le1$ for each output $y$. Zero prior entries are permitted. The two objective sets
also agree for any real reward table $W$; row normalization is needed only for the
probabilistic interpretation.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §22.3, pp. 429–430, identifies the optimized composite testing bound for a channel with the coding LP of §18.7, (18.21)–(18.22), p. 368, after scaling by the message count. This formalization proves equality of the entire sets of attainable objectives, including zero prior entries and arbitrary real reward tables. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>

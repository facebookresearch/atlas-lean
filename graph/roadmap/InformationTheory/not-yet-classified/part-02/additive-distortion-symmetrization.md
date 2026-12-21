# Uniform inputs are worst for additive distortion on a finite abelian group

Take a reproduction channel $W$ for a uniform source on a finite abelian group. Average the
law of the difference between reproduction and source to obtain a noise law $q$. Adding this
noise independently to any source law $p$ preserves the uniform experiment's mean distortion
for every cost depending only on the difference. It uses no more mutual information in nats
than $W$ used for the uniform source. Thus every feasible uniform-source channel supplies a
feasible channel for each other source, without increasing either its rate or its distortion.
Zero input probabilities and zero channel entries are allowed.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part V, Exercise V.24(c), p. 551, asks to show that the uniform law maximizes the rate–distortion function for a transitive invariant distortion. The explicit additive-channel construction and the comparison channel by channel are proved here for finite abelian groups. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>

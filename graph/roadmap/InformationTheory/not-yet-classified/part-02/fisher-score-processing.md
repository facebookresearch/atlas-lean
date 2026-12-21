# A fixed observation channel loses the conditional variation of the score

Follow a differentiable real parameter path through positive input probabilities on a finite
input alphabet. Pass the input through a fixed stochastic matrix to a finite output space,
with all output masses positive at the parameter in question. For each law its score is the
derivative of the log mass, and its directional Fisher information is the mean squared score.
The input information minus the output information equals the expected squared difference
of their scores under the joint law. Thus processing cannot increase this information, with
equality exactly when the two scores coincide on every positive transition. Channel zeros
are allowed. The parameter path can be any direction in a larger parameter space.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part I, Exercise I.46(a–b), p. 184. The exercise asks for a Fisher matrix inequality and equality under sufficiency. The directional finite-law identity, the squared score-loss expression and the precise equality criterion along a parameter path are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>

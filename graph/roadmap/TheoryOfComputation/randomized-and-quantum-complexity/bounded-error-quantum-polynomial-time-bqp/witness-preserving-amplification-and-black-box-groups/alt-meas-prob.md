# Branch weight of alternating measurement outcomes

For matrices `P` and `D`, a vector
`φ₀` on `N` qubits and an outcome sequence `y` of length `n`, this is the squared norm of the
branch vector `altMeasChain P D y φ₀`, with `P` applied first: an unnormalised branch weight.
It is the Born-rule probability of observing `y` when alternately measuring `{P, 1 - P}` and
`{D, 1 - D}`, starting from `φ₀`, only when `φ₀` is a unit vector and `P` and `D` are
orthogonal projectors.

In Marriott and Watrous the starting state is a unit message state with the work space in its
all-zero state, and the measurements are projective; the probability of a sequence of outcomes
is then this weight. The definition here allows arbitrary matrices and starting vectors.

## Sources

- C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3, proof of Theorem 3.3.

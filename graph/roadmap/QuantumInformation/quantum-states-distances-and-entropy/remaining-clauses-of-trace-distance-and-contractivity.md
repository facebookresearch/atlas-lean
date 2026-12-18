# Trace distance: metric, operational form and contractivity

The trace distance $T(\rho, \sigma) = \tfrac12 \lVert \rho - \sigma \rVert_1$, its expression through absolute eigenvalues, its
nonnegativity, its symmetry and its bound by $1$ are separate results and are not part of this node. This node collects the remaining clauses.

## Expansion

The remaining metric clause requires the triangle inequality $T(\rho,\tau)\le T(\rho,\sigma)+T(\sigma,\tau)$ and definiteness $T(\rho,\sigma)=0$ if and only if $\rho=\sigma$, for density operators on a common finite-dimensional complex Hilbert space.

## Depends on

- [Quantum channel](../quantum-operations/quantum-channel.md)
- [Trace norm and trace distance](density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Proof depends on


- [Holevo–Helstrom theorem](../quantum-operations/holevohelstrom-theorem.md): the equal-prior operational form
- [Trace norm and trace distance](density-matrices-and-fidelity/trace-norm-and-trace-distance.md): the trace norm is a norm
- [Trace distance as optimal equal-prior discrimination bias](trace-distance-operational-form.md)
- [Trace distance contracts under positive trace-preserving maps](trace-distance-positive-map-contractivity.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 1.1.3 (the trace norm is a norm), Theorem 3.4 (Holevo–Helstrom) and Corollary 3.40 with the remark after it ($\lVert \Phi(X) \rVert_1 \le \lVert X \rVert_1$ for positive trace-preserving $\Phi$). <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- M. M. Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Lemma 9.1.1 ($\tfrac12\lVert\rho - \sigma\rVert_1 = \max_{0 \le \Lambda \le I} \mathrm{Tr}\{\Lambda(\rho - \sigma)\}$), Lemma 9.1.2 (triangle inequality) and Exercise 9.1.9 (monotonicity under channels). <https://arxiv.org/abs/1106.1445>

# Four-point crossing probability for critical isoradial FK-Ising

On a $\delta$-isoradial graph satisfying a uniform bounded-angles condition, take a simply connected discrete quadrilateral with marked boundary points $a_\delta,b_\delta,c_\delta,d_\delta$ in cyclic order. Use the critical FK-Ising law with the alternating wired/free/wired/free boundary conditions of §6. The boundary-wiring graph connects the vertices within $a_\delta b_\delta$ and within $c_\delta d_\delta$ separately, without a boundary identification between the two wired arcs. Let $P_\delta$ be the probability of the interface pairing $a_\delta\leftrightarrow b_\delta$, $c_\delta\leftrightarrow d_\delta$ in the medial loop representation of Figure 9.

Fix $r,R,t>0$. Suppose the corresponding planar domain $\Omega_\delta$ contains $B(0,r)$ and is contained in $B(0,R)$. Require that both of the wired arcs, or both of the free arcs, have harmonic measure from $0$ strictly larger than $t$. Then $|P_\delta-p(\Omega_\delta;a_\delta,b_\delta,c_\delta,d_\delta)|\le\varepsilon(\delta,r,R,t)$, with $\varepsilon\to0$ as $\delta\downarrow0$ uniformly in the graph and domain at fixed angle bound. The function $p$ depends only on the conformal modulus. In the upper half-plane normalization $(a,b,c,d)=(0,1-u,1,\infty)$, with $0<u<1$, it is

$$
p(\mathbb H;0,1-u,1,\infty)
=\frac{\sqrt{1-\sqrt{1-u}}}{\sqrt{1-\sqrt u}+\sqrt{1-\sqrt{1-u}}}.
$$

## Depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)
- [Random-cluster probability with a boundary wiring](../../../StatisticalMechanics/random-cluster-model/fkg-inequality-and-monotonicity-of-random-cluste/bc-prob.md)
- [Harmonic measure](../../../Analysis/potential-theory/perron-method-and-harmonic-measure/is-harmonic-measure.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Normalized Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)
- [Biholomorphic maps between open sets of the plane](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)

## Proof depends on

- [Smirnov's fermionic Ising observables](smirnov-fermionic-ising-observable.md)
- [S-holomorphicity and discrete Riemann–Hilbert boundary values of the fermionic Ising observables](smirnov-fermionic-observable-s-holomorphicity.md)
- [Discrete primitive of an s-holomorphic function](s-holomorphic-primitive-and-superharmonicity.md)
- [Harmonicity and uniform regularity of discrete holomorphic functions on isoradial graphs](discrete-holomorphic-harmonicity-and-beurling-regularity.md)

## Expansion

Separate the two four-point observables for the alternative pairings, the strip boundary-value problem controlling their primitives, and the normalization that recovers the pairing probability. These are the remaining prerequisites in the proof of Theorem 6.1.

## Sources

- D. Chelkak and S. Smirnov, *Universality in the 2D Ising model and conformal invariance of fermionic observables*, Invent. Math. 189 (2012), 515–580, [arXiv:0910.2045v2](https://arxiv.org/abs/0910.2045v2), §1.2, pp. 7–9 (uniform angle bound and Theorem C); §6, pp. 42–43, Figure 9 and Theorem 6.1 (event, harmonic-measure hypotheses and formula).

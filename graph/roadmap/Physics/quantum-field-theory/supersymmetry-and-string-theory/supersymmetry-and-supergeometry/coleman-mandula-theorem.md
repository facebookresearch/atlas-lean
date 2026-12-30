# Coleman–Mandula theorem

For a theory in four-dimensional Minkowski space with only massive particles, finitely many below each mass, and a nontrivial two-body $S$-matrix whose elastic amplitudes are analytic, every connected Lie group of symmetries of the $S$-matrix is locally isomorphic to the direct product of the Poincaré group and a compact internal symmetry group.

**Setting.** Let $\mathcal{P}$ be the universal cover of the proper orthochronous Poincaré group of Minkowski space $\mathbb{R}^{1,3}$, and let $\mathcal{H}$ be a Hilbert space of asymptotic states carrying a unitary representation of $\mathcal{P}$, with $S$ a unitary operator on $\mathcal{H}$ commuting with that representation. The hypotheses are those of Coleman and Mandula, in the form given by Weinberg:

1. **Particle finiteness and mass gap.** The one-particle states form a direct sum of irreducible positive-energy unitary representations of $\mathcal{P}$ of strictly positive masses, and for every $M>0$ only finitely many particle types have mass below $M$. The multiparticle states are the (symmetrized or antisymmetrized) tensor products of one-particle states.
2. **Nontrivial scattering.** Any two-particle state undergoes some reaction at almost all energies: for two-particle states $|p,p'\rangle$ the transition operator $T=S-1$ satisfies $T|p,p'\rangle\neq0$ at almost all centre-of-mass energies. (In particular the two-body amplitudes do not vanish identically.)
3. **Analyticity.** The elastic two-body scattering amplitudes are analytic functions of the centre-of-mass scattering angle at almost all energies and angles.
4. **Symmetries.** $G$ is a group of unitary operators on $\mathcal{H}$ that commute with $S$, carry one-particle states to one-particle states, act on multiparticle states as on tensor products of one-particle states, and contain the image of $\mathcal{P}$. $G$ is a connected Lie group whose generators act on one-particle momentum-space wavefunctions through distribution kernels in momentum.

**Theorem.** Under hypotheses 1–4 the Lie algebra $\mathfrak{g}$ of $G$ is the direct sum of Lie algebras $\mathfrak{g}=\mathfrak{p}\oplus\mathfrak{i}$, where $\mathfrak{p}$ is the Poincaré algebra and $\mathfrak{i}$ consists of generators that commute with every Poincaré generator and act on one-particle states by Hermitian matrices on the particle-type labels, independently of momentum and spin. The internal algebra $\mathfrak{i}$ is a compact Lie algebra, the direct sum of a compact semisimple Lie algebra and an abelian one. Consequently $G$ is locally isomorphic to $\mathcal{P}\times K$ with $K$ a compact Lie group.

The conclusion concerns symmetry groups, hence even generators only. It changes when fermionic generators forming a Lie superalgebra are allowed: see the [Haag–Łopuszański–Sohnius theorem](haag-lopuszanski-sohnius-theorem.md). Massless particles fall outside hypothesis 1. The theorem concerns the stated model of an $S$-matrix and does not assert that nature satisfies its hypotheses.

## Depends on

None.

## Proof depends on

- [Real Lie algebras with an invariant inner product](../../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/semisimple-lie-algebras/real-lie-algebras-with-an-invariant-inner-product.md), for the structure of the internal algebra

## Expansion

The node needs the scattering-theory framework stated as its own definitions before the theorem can be a task: the universal cover of the Poincaré group and its positive-energy irreducible unitary representations of positive mass (Wigner's classification), the Fock space of asymptotic multiparticle states built from them, the $S$-matrix and its two-body elastic amplitudes as functions of energy and angle, and the notion of a symmetry of the $S$-matrix with the distribution-kernel regularity of its generators. On the algebraic side it needs the structure theorem that a real Lie algebra admitting an invariant positive-definite inner product is the direct sum of a compact semisimple and an abelian Lie algebra, which is on the page [Real Lie algebras with an invariant inner product](../../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/semisimple-lie-algebras/real-lie-algebras-with-an-invariant-inner-product.md). A good expansion states these as separate planned pages, then splits the proof as in the sources: generators commuting with the four-momentum act as internal symmetries plus translations and Lorentz generators; and the full symmetry algebra is spanned by those and the Lorentz generators.

## Sources

- S. Weinberg, *The Quantum Theory of Fields, Vol. III: Supersymmetry*, Cambridge University Press, 2000, Chapter 24 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.2 (not read; unverified).

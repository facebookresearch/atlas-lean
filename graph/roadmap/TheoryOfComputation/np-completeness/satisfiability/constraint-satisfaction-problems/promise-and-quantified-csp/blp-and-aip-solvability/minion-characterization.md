# Minion homomorphisms characterize relaxation solvability

Let $\mathbb A\to\mathbb B$ be a finite promise template, and fix $\mathcal Q\in\{\mathrm{AIP},\mathrm{BLP},\mathrm{BLP+AIP}\}$. Then

$$
\mathcal Q\text{ solves }\mathrm{PCSP}(\mathbb A,\mathbb B)\quad\Longleftrightarrow\quad \mathscr M_{\mathcal Q}\to\mathrm{Pol}(\mathbb A,\mathbb B).
$$

The arrow on the right asks for one assignment $f\mapsto\xi(f)$ on all arities: each $n$-ary coefficient vector (or compatible pair) gets a polymorphism $\mathbb A^n\to\mathbb B$, and $\xi(f^\pi)=\xi(f)^\pi$ for every minor map $\pi$. Mere existence of this assignment suffices; computability is not a hypothesis. The AIP and BLP cases are due to Barto, Bulín, Krokhin and Opršal, and the combined case to Brakensiek, Guruswami, Wrochna and Živný.

## Expansion

For standalone AIP and standalone BLP, expand both implications between relaxation solvability and the corresponding minion homomorphism from the proofs of Barto, Bulín, Krokhin and Opršal, citing exact proof locators. For BLP, the two assertions are items (1) and (3) of Theorem 7.9 in arXiv:1811.00970v3. For BLP+AIP, Lemma 5.5 (p. 1242) and Theorem 4.1 (pp. 1239–1240) of Brakensiek, Guruswami, Wrochna and Živný establish the implication from a compatible-pair minion homomorphism to solvability. Expand the reverse implication using the Appendix A proof cited immediately after Lemma 5.4 (p. 1242), accounting for how correctness on finite instances yields one arity-preserving assignment that commutes with every minor map.

## Depends on

- [Relaxation algorithms and the templates they solve](relaxation-solvability.md)
- [The affine integer minion](affine-integer-minion.md)
- [The basic linear programming minion](basic-linear-minion.md)
- [The minion of compatible BLP and AIP pairs](compatible-pair-minion.md)
- [The polymorphism minion of a promise template](../polymorphism-minion-of-a-promise-template.md)
- [Minion homomorphisms](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md)

## Proof depends on

- [Compatible-pair minion maps yield odd–even block symmetry](compatible-pair-odd-even-blocks.md)
- [Wide block-symmetric polymorphisms suffice for BLP+AIP](wide-block-symmetry-rounding.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, Theorem 2.1.
- L. Barto, J. Bulín, A. Krokhin and J. Opršal, “Algebraic Approach to Promise Constraint Satisfaction,” *J. ACM* 68(4), 2021, doi:10.1145/3457606.
- J. Brakensiek, V. Guruswami, M. Wrochna and S. Živný, “The Power of the Combined Basic LP and Affine Relaxation for Promise CSPs,” *SIAM J. Comput.* 49, 2020, doi:10.1137/20M1312745.

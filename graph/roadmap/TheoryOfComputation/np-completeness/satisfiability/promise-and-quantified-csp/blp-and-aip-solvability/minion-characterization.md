# Minion homomorphisms characterize relaxation solvability

Let $\mathbb A\to\mathbb B$ be a finite promise template, and fix $\mathcal Q\in\{\mathrm{AIP},\mathrm{BLP},\mathrm{BLP+AIP}\}$. Then

$$
\mathcal Q\text{ solves }\mathrm{PCSP}(\mathbb A,\mathbb B)\quad\Longleftrightarrow\quad \mathscr M_{\mathcal Q}\to\mathrm{Pol}(\mathbb A,\mathbb B).
$$

The arrow on the right asks for one assignment $f\mapsto\xi(f)$ on all arities: each $n$-ary coefficient vector (or compatible pair) gets a polymorphism $\mathbb A^n\to\mathbb B$, and $\xi(f^\pi)=\xi(f)^\pi$ for every minor map $\pi$. Mere existence of this assignment suffices; computability is not a hypothesis. The AIP and BLP cases are due to Barto, Bulín, Krokhin and Opršal, and the combined case to Brakensiek, Guruswami, Wrochna and Živný.

## Expansion

A good expansion adds pages for the steps of the proofs in the cited works of Barto, Bulín, Krokhin and Opršal (AIP and BLP) and of Brakensiek, Guruswami, Wrochna and Živný (BLP+AIP), each citing its locator.

- Prove that for every minion $\mathscr M$ and promise template $(\mathbb A, \mathbb B)$, homomorphisms from the free structure $\mathbb F_{\mathscr M}(\mathbb A)$ to $\mathbb B$ correspond one-to-one to minion homomorphisms $\mathscr M \to \mathrm{Pol}(\mathbb A, \mathbb B)$ (stated without proof in Barto, Bulín, Krokhin and Opršal, 2019, arXiv:1811.00970v3, Lemma 4.4, pp. 24–25).
- Prove that a countable relational structure all of whose finite substructures map homomorphically to a finite structure $\mathbb B$ itself maps homomorphically to $\mathbb B$ (Barto, Bulín, Krokhin and Opršal, 2019, arXiv:1811.00970v3, Remark 7.13, pp. 47–48).
- Prove that the basic linear programming relaxation of an instance $\mathbb X$ is feasible exactly when $\mathbb X \to \mathbb F_{\mathscr M_{\mathrm{BLP}}}(\mathbb A)$ (Brakensiek, Guruswami, Wrochna and Živný, 2020, arXiv:1907.04383v3, Appendix A, Observation 13, p. 14).
- Prove that if the affine integer relaxation of an instance $\mathbb X$ has a solution $\mu$, then $v \mapsto \sum_{a} \mu_v(a) x_a$ is a homomorphism from $\mathbb X$ to the structure of integer affine combinations on $\mathbb A$ (Barto, Bulín, Krokhin and Opršal, 2019, arXiv:1811.00970v3, proof of Theorem 7.19, p. 51).
- Prove that, conversely, every homomorphism from $\mathbb X$ to that structure gives a solution of the affine integer relaxation of $\mathbb X$ (stated without proof in Barto, Bulín, Krokhin and Opršal, 2019, arXiv:1811.00970v3, proof of Theorem 7.19, p. 51).
- Prove that this structure is isomorphic to the free structure $\mathbb F_{\mathscr M_{\mathrm{AIP}}}(\mathbb A)$ (stated without proof in Barto, Bulín, Krokhin and Opršal, 2019, arXiv:1811.00970v3, Remark 7.21, p. 51).
- Prove that the combined BLP+AIP relaxation of an instance $\mathbb X$ is feasible exactly when $\mathbb X \to \mathbb F_{\mathscr M_{\mathrm{BLP+AIP}}}(\mathbb A)$ (stated without proof in Brakensiek, Guruswami, Wrochna and Živný, 2020, arXiv:1907.04383v3, Appendix A, Observations 13 and 15, pp. 14–15).

## Depends on

- [Relaxation algorithms and the templates they solve](relaxation-solvability.md)
- [The affine integer minion](affine-integer-minion.md)
- [The basic linear programming minion](basic-linear-minion.md)
- [The minion of compatible BLP and AIP pairs](compatible-pair-minion.md)
- [The polymorphism minion of a promise template](../polymorphism-minion-of-a-promise-template.md)
- [Minion homomorphisms](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, Theorem 2.1.
- L. Barto, J. Bulín, A. Krokhin and J. Opršal, “Algebraic Approach to Promise Constraint Satisfaction,” *J. ACM* 68(4), 2021, doi:10.1145/3457606.
- J. Brakensiek, V. Guruswami, M. Wrochna and S. Živný, “The Power of the Combined Basic LP and Affine Relaxation for Promise CSPs,” *SIAM J. Comput.* 49, 2020, doi:10.1137/20M1312745.
- arXiv:1811.00970v3 (2019), read; published as L. Barto, J. Bulín, A. Krokhin and J. Opršal, *J. ACM* 68(4), 2021. The step locators follow this version.
- arXiv:1907.04383v3 (2020), read; published as J. Brakensiek, V. Guruswami, M. Wrochna and S. Živný, *SIAM J. Comput.* 49, 2020. The step locators follow this version.

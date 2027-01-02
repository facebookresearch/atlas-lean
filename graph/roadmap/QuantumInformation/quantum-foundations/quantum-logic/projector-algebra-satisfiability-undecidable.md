# Satisfiability in the projector algebras of all finite-dimensional or all Hilbert spaces is undecidable

No algorithm decides whether a propositional formula can be strongly satisfied by projectors on some nonzero finite-dimensional Hilbert space, or on some nonzero Hilbert space, with connectives applied only to commuting projectors; this holds over the reals and over the complex numbers.

**Theorem (Dawar and Shah).** For $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the strong satisfiability problems [$\mathbf{SAT}^{=1}(\mathbf{P}(\mathbb{K}^{<\omega}))$ and $\mathbf{SAT}^{=1}(\mathbf{P}(\mathbb{K}^\infty))$](satisfiability-in-projector-partial-algebras.md), over nonzero spaces, are undecidable (Theorem 7.4 of the source, whose proof goes through strong satisfaction, Proposition 7.3). The source adds that $\mathbf{SAT}^{=1}(\mathbf{P}(\mathbb{K}^{<\omega}))$ is complete for the class of recursively enumerable languages. The source writes these problems as $\mathbf{SAT}(\cdot)$, the notation it uses when weak and strong satisfiability coincide.

By contrast, the source shows that satisfiability in the class of all non-trivial partial Boolean algebras is NP-complete, and that for each fixed dimension $d \ge 3$ over $\mathbb{R}$ and $d \ge 4$ over $\mathbb{C}$ satisfiability in $\mathbf{P}(\mathbb{K}^d)$ is complete for the existential theory of the reals.

## Depends on

- [Satisfiability in partial Boolean algebras of projectors](satisfiability-in-projector-partial-algebras.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on


- [Quantum commuting isomorphism of graphs is undecidable](../undecidable-problems-for-nonlocal-games/nonlocal-games-on-graphs/quantum-commuting-isomorphism-is-undecidable.md)
- [Quantum homomorphisms between finite relational structures](hilbert-space-quantum-homomorphism.md)
- [Quantum homomorphisms reduce to strong projector satisfiability on the same space](quantum-homomorphism-to-strong-sat.md)

## Expansion

Establish the undecidability of deciding whether two finite relational structures admit a quantum homomorphism on some nonzero $\mathbb K$-Hilbert space, separately for the class of finite-dimensional spaces and the class of all Hilbert spaces, for each $\mathbb K\in\{\mathbb R,\mathbb C\}$. Make explicit how the cited results on Boolean constraint satisfaction with operator assignments and on quantum graph isomorphism supply these undecidability inputs. In particular, link the undecidability of Boolean constraint satisfaction with operator solutions on nonzero spaces from Atserias, Kolaitis, and Severini, Journal of Computer and System Sciences 105 (2019), 171–198, and make explicit the transfer from those solutions to strong projector satisfiability without allowing the zero space as a witness.

## Sources

- Anuj Dawar and Nihil Shah, "Complexity of satisfiability in Kochen–Specker partial Boolean algebras", in *41st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2026)*, LIPIcs 380, 37:1–37:25, 2026, doi:[10.4230/LIPIcs.LICS.2026.37](https://doi.org/10.4230/LIPIcs.LICS.2026.37). Numbering of the version read, arXiv:2602.24164v1: Theorem 7.4 and the remark after it, Definition 7.1 and Proposition 7.3.

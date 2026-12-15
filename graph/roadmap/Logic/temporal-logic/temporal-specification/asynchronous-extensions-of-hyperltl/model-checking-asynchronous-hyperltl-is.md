# Model checking asynchronous HyperLTL is equivalent to second-order arithmetic

Model checking finite transition systems against asynchronous HyperLTL sentences is exactly as hard as deciding truth in second-order arithmetic, already for each of the two fragments with an existential or a universal trajectory quantifier.

**Theorem (Regaud and Zimmermann).** Model checking [asynchronous HyperLTL](asynchronous-hyperltl.md), deciding $\mathcal T \models \varphi$ for a finite transition system $\mathcal T$ and a sentence $\varphi$, is equivalent to truth in second-order arithmetic $(\mathbb N, +, \cdot, <, \in)$: there are reductions in both directions, and the lower bound holds for A-AHLTL and for E-AHLTL (Theorem 4 of the source); the proof reduces to model checking a fixed transition system. The same holds for finite-state satisfiability, whether some transition system satisfies a given sentence (Theorem 5).

## Depends on

- [Asynchronous HyperLTL](asynchronous-hyperltl.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Model checking asynchronous HyperLTL reduces to truth in second-order arithmetic](model-checking-asynchronous-hyperltl-reduces-to-second-order-arithmetic.md)
- [Truth in second-order arithmetic reduces to model checking asynchronous HyperLTL with a universal trajectory](second-order-arithmetic-reduces-to-model-checking-universal-trajectory-hyperltl.md)

## Expansion

- Prove that a sentence of second-order arithmetic can quantify over codes of finite transition systems and state that the coded system satisfies a given asynchronous HyperLTL sentence (used without proof in Regaud and Zimmermann, proof of Theorem 5, citing Regaud and Zimmermann, "The Complexity of Generalized HyperLTL with Stuttering and Contexts" (GandALF 2025), Theorem 6.3).
- Prove that for the finite transition system $\mathcal T_0$ whose traces are exactly the traces over $\{\#, \dagger\}$ and the traces over $\{\$, \dagger\}$ along each of which $\dagger$ alternates, some sentence $\alpha_m$ of asynchronous HyperLTL with a universal trajectory quantifier, using further propositions, has every model projecting onto $\{\#, \$, \dagger\}$ to the traces of $\mathcal T_0$ (used without proof in Regaud and Zimmermann, proof of Theorem 5, citing Regaud and Zimmermann, "The Complexity of Generalized HyperLTL with Stuttering and Contexts" (GandALF 2025), Theorem 6.1).
- Prove that from each sentence $\varphi'$ produced by the [universal-trajectory reduction to model checking $\mathcal T_0$](second-order-arithmetic-reduces-to-model-checking-universal-trajectory-hyperltl.md) one can compute a sentence with a universal trajectory quantifier in prenex normal form that is satisfied by some finite transition system exactly when $\mathcal T_0 \models \varphi'$ (stated without proof in Regaud and Zimmermann, proof of Theorem 5).
- Prove that truth in second-order arithmetic reduces to finite-state satisfiability of asynchronous HyperLTL sentences with an existential trajectory quantifier (stated without proof in Regaud and Zimmermann, Theorem 5).

## Sources

- G. Regaud and M. Zimmermann, "The Complexity of Asynchronous HyperLTL", *Electronic Proceedings in Theoretical Computer Science* 454, 2026, pp. 183–199, <https://doi.org/10.4204/EPTCS.454.13>; read as arXiv:2606.06091v2, <https://arxiv.org/abs/2606.06091v2>: Section 2 (arithmetic and the analytical hierarchy), Theorems 4 and 5 with their proofs, and Section 1.

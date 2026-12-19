# The Diophantine problem in Thompson's groups F and T is undecidable

No algorithm decides whether a finite system of equations with constants has a solution in Thompson's group $F$; the same holds in Thompson's group $T$, which contains $F$ as an equationally definable subgroup.

Let $G$ be a finitely generated group and $V$ a finite set of variables. An *equation* in $G$ is an element $w$ of the free product $G * F(V)$ of $G$ with the free group on $V$, written $w = 1$; a *solution* is a homomorphism $\phi \colon G * F(V) \to G$ that fixes $G$ pointwise and sends $w$ to $1$. A finite system of equations has a solution if one homomorphism solves all of them. The *Diophantine problem* in $G$ asks, given a finite system of equations in $G$ (with constants written as words in the generators), whether it has a solution.

**Theorem (Elliott and Levine).** The Diophantine problem in [Thompson's group $F$](thompson-f.md) is undecidable (Theorem 1.1 of arXiv:2502.14970v3). The Diophantine problem in Thompson's group $T$ is undecidable (Corollary 1.2 of arXiv:2502.14970v3).

By contrast, $F$ has decidable conjugacy problem, so $F$ is a group with decidable conjugacy problem and undecidable Diophantine problem. Bardakov and Tolstykh had shown earlier that the first-order theory of $F$ is undecidable, a weaker statement. The source expects the method not to apply to Thompson's group $V$, whose abelianization is trivial.

## Depends on

- [Thompson's group F by its standard presentation](thompson-f.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Group homomorphism](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Equationally definable subsets of a group](equationally-definable-subsets.md)
- [Equationally definable cyclic subgroups and submonoids of Thompson's group F](equationally-definable-cyclic-subgroups-and-submonoids.md)
- [The commutator subgroup of Thompson's group F is equationally definable](commutator-subgroup-equationally-definable.md)
- [Exponent-sum constraints in Thompson's group F are equationally definable](exponent-sum-constraints-equationally-definable.md)
- [Abelianization of Thompson's group F](abelianization-of-thompson-f.md)
- [The endpoint slopes of Thompson's group F give its abelianization](endpoint-slopes-of-thompson-f.md)
- [Membership in the commutator subgroup of Thompson's group F](commutator-subgroup-endpoint-criterion.md)

## Expansion

- Prove that no algorithm decides whether a finite system of polynomial equations with integer coefficients has a solution in the natural numbers (used without proof in Elliott–Levine, Theorem 2.12).
- Prove that $F$ is the centralizer in $T$ of a finite subset of $T$ (used without proof in Elliott–Levine, Section 3, proof of Corollary 1.2).

## Sources

- L. Elliott and A. Levine, "The Diophantine problem in Thompson's group $F$", *Mathematics of Computation* 95(360):2013–2023, 2026 (published online 2025), doi:10.1090/mcom/4113; read as arXiv:2502.14970v3, <https://arxiv.org/abs/2502.14970v3>: Theorem 1.1, Corollary 1.2, the definitions of Section 2.2, Theorem 2.12 and the proofs in Section 3, with the numbering of that version.

# Separations between Cutting Planes and algebraic proof systems

Cutting Planes refutes the standard CNF encoding of the functional pigeonhole principle in polynomial size where Polynomial Calculus and $\mathrm{PCR}(\mathbb{F})$ require exponential size, while Nullstellensatz degree over any field can be exponentially smaller than the logarithm of Cutting Planes proof length.

Compare the Cutting Planes proof system $\mathrm{CP}$ with Hilbert's Nullstellensatz and Polynomial Calculus / Polynomial Calculus with Resolution ($\mathrm{PC}$ and $\mathrm{PCR}(\mathbb{F})$) over any field $\mathbb{F}$.

**Theorem (Buss; Mikša–Nordström; Göös–Kamath–Robere–Sokolov).**

1. *Functional pigeonhole principle separation (Buss 1999, Section 15.2, Theorem 32, crediting Cook–Coullard–Turán 1987; Buss–Nordström 2021, Section 7.7.2; Mikša–Nordström 2015, Section 1 and Theorems 4.9–4.10):* Cutting Planes refutes the standard CNF encoding of $\mathrm{PHP}^{n+1}_n$ (and hence of $\mathrm{FPHP}^{n+1}_n$) in polynomial size, whereas over every field $\mathbb{F}$, every $\mathrm{PC}$ or $\mathrm{PCR}(\mathbb{F})$ refutation of the standard CNF encoding of $\mathrm{FPHP}^{n+1}_n$ requires size $\exp(\Omega(n))$ (see [Functional pigeonhole principle formulas are hard for polynomial calculus](../../algebraic-and-semialgebraic-proof-systems/polynomial-calculus-lower-bounds/functional-pigeonhole-principle-pc-lower-bound.md)).
2. *Nullstellensatz versus Cutting Planes (Göös–Kamath–Robere–Sokolov 2019, Theorem 6, p. 38:9, and Section 4.2, pp. 38:11–38:12):* Fix any field $\mathbb{F}$. Let $G = (V, E)$ be a directed regular graph with $\mathrm{in\text{-}deg}(v) = \mathrm{out\text{-}deg}(v) = k/2$ for every $v \in V$ (drawn from the constant-degree expander family of Alekhnovich et al. for a sufficiently large constant $k$, as in Section 4.2, p. 38:11), with $N := |E| = k|V|/2$ edge variables $\{z_e : e \in E\}$, and fix a distinguished vertex $v^* \in V$. Define the unsatisfiable $k\mathrm{Lin}(\mathbb{F})$-CSP $F = F_{G,\mathbb{F}}$ by the directed flow equations

    $$
    \forall v \in V:\quad \sum_{(v, u) \in E} z_{(v, u)} - \sum_{(u, v) \in E} z_{(u, v)} = \mathbf{1}_{v^*}(v),
    $$

    where $\mathbf{1}_{v^*}(v^*) = 1$ and $\mathbf{1}_{v^*}(v) = 0$ for $v \ne v^*$ (unsatisfiable since summing over $v \in V$ yields $0 = 1$). Its natural booleanized $k$-CNF encoding $F_{\mathrm{bool}}$ over $N$ Boolean variables has resolution width $w = \Omega(N)$ and constant-degree $\mathbb{F}$-Nullstellensatz refutations (Section 4.2, Remark 9, pp. 38:11–38:12). Composing $F_{\mathrm{bool}}$ once per Boolean variable with the indexing gadget $\mathrm{Ind}^N_m$ for $m = N^C$ with a sufficiently large constant $C \ge 1$ (Theorem 6, p. 38:9, and Section 4.2, p. 38:12) yields an $N^{O(1)}$-variate constant-arity Boolean CSP (CNF) family $F' = F_{\mathrm{bool}} \circ \mathrm{Ind}^N_m$ admitting $\mathbb{F}$-Nullstellensatz refutations of degree $O(\log N)$ while requiring Cutting Planes refutations of length $N^{\Omega(w)} = 2^{\Omega(N \log N)}$, witnessing that $\mathbb{F}$-Nullstellensatz degree can be exponentially smaller than the logarithm of Cutting Planes refutation length.

## Depends on

- [Polynomial calculus](../../algebraic-and-semialgebraic-proof-systems/polynomial-calculus.md)
- [Functional pigeonhole principle formulas are hard for polynomial calculus](../../algebraic-and-semialgebraic-proof-systems/polynomial-calculus-lower-bounds/functional-pigeonhole-principle-pc-lower-bound.md)
- [Nullstellensatz proof system](../../algebraic-and-semialgebraic-proof-systems/nullstellensatz-proof-system.md)
- [Cutting planes equals facelike stabbing planes](../../resolution-tradeoffs-lifting-and-qbf/lifting-and-branch-and-cut/cutting-planes-equal-facelike-stabbing-planes.md)
- [Polynomial-time translation of proofs](../../../../propositional-logic/propositional-proof-complexity/polynomial-time-translation-of-proofs.md)

## Proof depends on

- [Polynomial calculus](../../algebraic-and-semialgebraic-proof-systems/polynomial-calculus.md)
- [Functional pigeonhole principle formulas are hard for polynomial calculus](../../algebraic-and-semialgebraic-proof-systems/polynomial-calculus-lower-bounds/functional-pigeonhole-principle-pc-lower-bound.md)
- [Nullstellensatz proof system](../../algebraic-and-semialgebraic-proof-systems/nullstellensatz-proof-system.md)

## Sources

- S. R. Buss, "Propositional proof complexity: an introduction", in *Computational Logic*, NATO ASI Series F 165, Springer, 1999, pp. 127–178, author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf97/paper.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf97/paper.pdf) (Section 15.2, Theorem 32: polynomial-size Cutting Planes refutation of $\mathrm{PHP}_n$, crediting Cook–Coullard–Turán 1987).
- S. R. Buss and J. Nordström, "Proof complexity and SAT solving", in *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, pp. 233–350, [doi:10.3233/FAIA200990](https://doi.org/10.3233/FAIA200990), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf) (Section 7.7.2: polynomial-size Cutting Planes refutation of $\mathrm{PHP}^{n+1}_n$, crediting Cook–Coullard–Turán 1987).
- M. Mikša and J. Nordström, "A generalized method for proving polynomial calculus degree lower bounds", in *CCC 2015*, LIPIcs 33, Schloss Dagstuhl, 2015, pp. 467–487, [doi:10.4230/LIPIcs.CCC.2015.467](https://doi.org/10.4230/LIPIcs.CCC.2015.467) (Section 1 and Theorems 4.9–4.10: exponential $\mathrm{PC}$ and $\mathrm{PCR}(\mathbb{F})$ size lower bound on the standard CNF encoding of $\mathrm{FPHP}^{n+1}_n$ and boundary-expander $\mathrm{FPHP}_G$).
- M. Göös, P. Kamath, R. Robere, and D. Sokolov, "Adventures in monotone complexity and TFNP", in *ITCS 2019*, LIPIcs 124, Schloss Dagstuhl, 2019, pp. 38:1–38:19, [doi:10.4230/LIPIcs.ITCS.2019.38](https://doi.org/10.4230/LIPIcs.ITCS.2019.38) (Theorem 6, p. 38:9, and Section 4.2, pp. 38:11–38:12, *Nullstellensatz vs. Cutting Planes*: directed $k/2$-in/out-regular flow system $F_{G,\mathbb{F}}$ on $N = |E|$ variables with $w = \Omega(N)$ resolution width, $\mathbb{F}$-Nullstellensatz degree $O(\log N)$ vs. Cutting Planes length $N^{\Omega(w)}$ for $F_{\mathrm{bool}} \circ \mathrm{Ind}^N_m$ with $m = N^C$).

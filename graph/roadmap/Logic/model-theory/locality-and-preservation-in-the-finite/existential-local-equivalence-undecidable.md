# Having an existential local equivalent over finite structures is undecidable

Over finite structures, no algorithm decides whether a first-order sentence closed under disjoint unions is equivalent to an existential local sentence, the existential closure of a formula that only speaks about a bounded neighbourhood of its free variables.

**Setting.** For a finite relational signature $\sigma$, the Gaifman graph of a $\sigma$-structure joins two elements that occur together in a tuple of some relation, and $d(x, y)$ is the distance in it. A formula $\tau(\vec{x})$ is *$r$-local* if its quantifiers are relativised to the elements at distance at most $r$ from $\vec{x}$. An *existential local sentence* is a sentence $\exists \vec{x}.\, \tau(\vec{x})$ with $\tau$ an $r$-local formula for some $r$; these sentences are exactly as expressive as positive Boolean combinations of basic local sentences $\exists \vec{x}.\, \bigwedge_{i \ne j} d(x_i, x_j) > 2r \wedge \bigwedge_i \psi_{\le r}(x_i)$. $\mathrm{Fin}(\sigma)$ is the class of finite $\sigma$-structures. A sentence $\varphi$ is *closed under disjoint unions* over $\mathrm{Fin}(\sigma)$ if for every finite model $A$ of $\varphi$ and every $B \in \mathrm{Fin}(\sigma)$, the disjoint union $A \uplus B$ is again a model of $\varphi$ (Section 1.1.4 of the source); by Lemma 2.5 of the source this is preservation under local elementary embeddings over $\mathrm{Fin}(\sigma)$. For instance $\forall x\, E(x, x)$ is not closed under disjoint unions, since adding a point without a loop gives a structure that is not a model.

**Theorem (Lopez).** It is in general not possible to decide whether a first-order sentence $\varphi$ closed under disjoint unions over $\mathrm{Fin}(\sigma)$ is equivalent over $\mathrm{Fin}(\sigma)$ to an existential local sentence: there is a finite relational signature $\sigma$, the one used in the source's reduction, for which no algorithm decides this for given $\varphi$ (Theorem 5.13 of the source). Moreover, no algorithm computes, from a sentence that is equivalent over $\mathrm{Fin}(\sigma)$ to an existential local sentence, such an equivalent sentence (Theorem 5.15).

Over arbitrary structures, by contrast, the source proves that the sentences equivalent to existential local ones are exactly those preserved under local elementary embeddings, extending the Łoś–Tarski theorem (Theorem 1.2).

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Halting is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Finite disjoint unions of ordered chains](ordered-chain-class.md)
- [An existential local test for two connected components](ordered-chain-two-components.md)
- [The ordered-chain axiom](ordered-chain-axiom.md)
- [Ordered chains satisfy the repaired ordered-chain axiom](ordered-chains-satisfy-axiom.md)

## Expansion

Both reductions use the ordered chains in $\mathcal C_{\mathrm{ord}}$, expanded by unary predicates encoding configurations of a universal Turing machine $U$ in the ordered blocks. The two-component test $\varphi_{CC}$ and the inclusion $\mathcal C_{\mathrm{ord}}\subseteq\{A\in\mathrm{Fin}(\sigma):A\models A_{\mathrm{ord}}\}$ for the repaired axiom in the underlying binary signature are established. The converse finite-model characterization requires the argument of Lemma 5.6 for the repaired axiom, including the exact successor-block size in part (e). The universal-local form of the repaired axiomatization and the transfer in Fact 5.2 also require separate results. The transfer must establish both preservation under disjoint unions and existential-local equivalence when passing from $\varphi$ on the ordered class to $A_{\mathrm{ord}}\Rightarrow\varphi$ on all finite structures in the expanded signature.

The machine encoding requires the configuration labels and the local formulas for corresponding tape positions and legal transitions $\theta_T(x,y)$ (Lemma 5.9), the initial configuration on $\langle M\rangle$ with no predecessor $\theta_I^{\langle M\rangle}(x)$ (Fact 5.10), the final configuration with no successor $\theta_F(x)$ (Fact 5.11), and the test $\theta_N(x)$ that an ordered block has no successor (Fact 5.12).

**Theorem 5.13.** The reduction forms $\varphi_M=(\exists x\,\theta_I^{\langle M\rangle}(x))\land\forall x\,\forall y\,((S(x,y)\land\neg(x\le y))\Rightarrow\theta_T(x,y))$. The remaining argument must establish that $\varphi_M\lor\varphi_{CC}$ is computable from $M$ and closed under disjoint unions on the ordered class. If $M$ halts, a bound on the run of $U$ gives a finite disjunction of existential local run descriptions, each ending with $\theta_N$, together with the disjunct $\varphi_{CC}$. If $M$ does not halt, a run with more than $k(2r+1)$ ordered blocks has a block outside the radius-$r$ neighborhoods of any $k$ witnesses. Changing the state in such a block preserves the candidate existential local sentence but breaks the run condition.

**Theorem 5.15.** The second reduction adds $\exists x\,\theta_F(x)$ to $\varphi_M$ before taking the disjunction with $\varphi_{CC}$. Its promise argument requires the bounded-run description with a final test when $M$ halts. When $M$ does not halt, no connected model can satisfy both endpoint tests and all transitions, while structures with at least two components already satisfy $\varphi_{CC}$. The remaining extraction argument must show why an equivalent existential local sentence with $k$ witnesses and radius $r$ forces any halting run to have length at most $2k(2r+1)$, yielding a decision by bounded simulation.

## Sources

- Aliaume Lopez, "When locality meets preservation", in *Proceedings of the 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, 1–14, ACM, 2022, doi:[10.1145/3531130.3532498](https://doi.org/10.1145/3531130.3532498). Numbering of the version read, arXiv:2204.02108v1: Theorems 5.13 and 5.15 in Section 5.2 and their proofs, with Fact 5.2, Lemmas 5.3, 5.5, 5.6 and 5.9 and Facts 5.10–5.12, Theorem 1.2, Section 1.1 (existential local sentences, and closure under disjoint unions in Section 1.1.4), Lemma 2.5 and Section 3.

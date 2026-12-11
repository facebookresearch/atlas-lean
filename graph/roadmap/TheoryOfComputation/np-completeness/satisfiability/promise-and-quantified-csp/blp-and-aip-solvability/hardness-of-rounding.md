# Families of relaxation rounding problems are TFNP-hard, as a statement

For a template solved by $\mathcal Q$, the rounding problem $\mathrm{sPCSP}_{\mathcal Q}(\mathbb A,\mathbb B)$ takes a finite instance $\mathbb I$ **accepted by** $\mathcal Q$ and asks for a homomorphism $\mathbb I\to\mathbb B$. Its promise is acceptance, not the stronger condition $\mathbb I\to\mathbb A$.

Fix one of the pairs

$$
(\mathcal Q,k)=(\mathrm{AIP},4),\quad(\mathrm{BLP},5),\quad\text{or}\quad(\mathrm{BLP+AIP},5).
$$

This is the statement that, for every total NP search problem $\Lambda$, there is a template $(\mathbb A,\mathbb B)\in\mathcal S^{\mathcal Q}_k$ such that $\Lambda$ many-one reduces in polynomial time to $\mathrm{sPCSP}_{\mathcal Q}(\mathbb A,\mathbb B)$. The reduction builds an accepted instance and recovers a solution to the original input from **any** homomorphism returned. It also states that, for AIP and BLP, the same holds with $k=2$ when $\Lambda$ ranges only over tally TFNP (unary inputs). Larrauri proves this in arXiv:2504.04639v4, Theorems 3.1(1–2), 3.2(1–2) and 3.3(1); Theorem 1.1 (p. 3) is its informal summary.

These are hardness statements about *families*: the template may depend on $\Lambda$. They do not give one TFNP-complete template or separate decision PCSP from ordinary search PCSP.

## Expansion

A good expansion adds pages for the steps of the source's proofs of Theorems 3.1(1–2), 3.2(1–2) and 3.3(1) (Propositions 4.2(1) and 5.2(1), Theorem 8.6 and §§9.1–9.3), each citing its locator.

## Depends on

- [Relaxation algorithms and the templates they solve](relaxation-solvability.md)
- [The class TFNP](../../../../complexity-classes/total-search-problems/tfnp.md)

## Proof depends on

- [Minion homomorphisms characterize relaxation solvability](minion-characterization.md)
- [Representing bounded-arity minors by a promise template, as a statement](bounded-arity-template.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” arXiv:2504.04639v4 (25 May 2026; listed among the accepted papers of FOCS 2025), Theorem 1.1 (informal, p. 3), §2 (search reductions), Theorems 3.1(1–2), 3.2(1–2) and 3.3(1), and §10.

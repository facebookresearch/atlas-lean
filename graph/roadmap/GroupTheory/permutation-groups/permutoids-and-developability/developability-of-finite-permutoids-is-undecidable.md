# Developability of finite permutoids is undecidable

No algorithm decides whether a permutoid on a finite set can be completed to a finite permutation group, proving a conjecture of Cameron.

A permutoid $(\Pi; X)$ is a set $\Pi$ of partial permutations of a set $X$ that contains the identity and is such that partial compositions, when defined, have at most one extension in $\Pi$. A finite permutoid is developable (completable) if there are a finite set $Y$, an injection $\Phi\colon X \to Y$ and, for each $p \in \Pi$, a permutation $f_p$ of $Y$ extending $p$ along $\Phi$ (that is, $f_p(\Phi(x)) = \Phi(p(x))$ for $x$ in the domain of $p$), with $f_{1_X}$ the identity and $f_r = f_p f_q$ whenever $r$ extends $p \cdot q$; only the map $\Phi$ on points must be injective, and distinct $p$ may have the same $f_p$ (Definition 2.1 and Remarks 2.2(2) of the source). There does not exist an algorithm that, given a finite permutoid $(\Pi; X)$, can determine whether or not it is developable (Theorem 4.1 of the source); this is Cameron's conjecture of 2004.

A naive search finds a completion when one exists, so the developable finite permutoids form a recursively enumerable set that is not recursive.

The source's proof: biautomatic groups have a uniform solution to the word problem, and no algorithm decides which members of a certain recursive class of finite presentations of biautomatic groups have a non-trivial finite quotient. An algorithm for developability would decide this, through the developable quotients of Cameron permutoids.

## Depends on

- [Permutoids and their developments](permutoid.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Having a proper finite-index subgroup is undecidable for finitely presented groups](../../profinite-and-topological-groups/triviality-problem-for-profinite-completions/proper-finite-index-subgroup-undecidable.md), in its form for biautomatic groups
- [Developable quotients of a Cameron permutoid detect the finite quotients of the group](developable-quotients-of-cameron-permutoids-detect-finite-quotients.md)

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups", Forum of Mathematics, Sigma 5 (2017), article e10, https://doi.org/10.1017/fms.2017.6; read in arXiv:1405.4368v2 (with an appendix by B. Steinberg) (Definition 2.1, Remarks 2.2, Theorem 4.1, Remark 4.2 and the paragraph after it).

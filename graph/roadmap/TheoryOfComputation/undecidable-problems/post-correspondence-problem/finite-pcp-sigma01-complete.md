# The finite Post correspondence problem is Σ⁰₁-complete

Given finite alphabets $\Sigma,\Gamma$ and two morphisms $u,v:\Sigma^*\to\Gamma^*$, the question is whether $u(x)=v(x)$ for some **nonempty** word $x\in\Sigma^+$. Equivalently, given a finite list of pairs of words, one asks whether a nonempty sequence of indices, with repetitions allowed, gives equal concatenations of the two components.

The set of codes of yes-instances is $\Sigma^0_1$-complete: it belongs to $\Sigma^0_1$, and every $\Sigma^0_1$ set of natural numbers many-one reduces to it by a total computable function.

## Depends on

- [The Post correspondence problem](pcp.md)
- [Finite PCP solutions in the morphism presentation](pcp-iff-exists-nonempty-word.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Computable many-one reductions](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [PCP is recursively enumerable](re-pred-pcp.md)
- [$\Sigma^0_1$ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [R.e. predicates are recognizable by single-tape machines](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/of-re-pred.md)
- [Single-tape halting many-one reduces to string rewriting reachability](many-one-reducible-tm0-halts-on-sr.md)
- [Reachability for rules with nonempty sides many-one reduces to PCP](../string-rewriting-systems/many-one-reducible-sr-pcp.md)

## Sources

- O. Finkel, V. Halava, T. Harju and E. Sahla, [“On bi-infinite and conjugate Post correspondence problems”](https://doi.org/10.1051/ita/2023008), *RAIRO – Theoretical Informatics and Applications* 57 (2023), article 7. [arXiv:2111.04484v3](https://arxiv.org/abs/2111.04484v3), §1, p. 2: Problem 1, its morphism formulation and the stated $\Sigma^0_1$-completeness of finite PCP.
- P. Karandikar and Ph. Schnoebelen, [“Generalized Post Embedding Problems”](https://doi.org/10.1007/s00224-014-9561-9), *Theory of Computing Systems* 56 (2015), 697–716. [arXiv:1109.1691v4](https://arxiv.org/abs/1109.1691v4), §7, proof of Theorem 18 (the morphism problem used for hardness).

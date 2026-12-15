# Expansive spineless extensions of FLe have undecidable theoremhood

If a finite set of spineless simple equations contains an expansive one, the variety of commutative residuated lattices it axiomatizes has an undecidable equational theory; so infinitely many extensions of $\mathsf{FL_e}$ by structural rules, such as the rule for $x \leq x^2 \vee x^3$, have undecidable theoremhood.

**Theorem (Galatos and St. John).** Let $\Gamma$ be a finite set of [spineless simple equations](simple-and-spineless-equations-over.md) containing an expansive equation. Then the variety $\mathsf{CRL} + \Gamma$ has an undecidable equational theory (Theorem 5.9). In particular, for every one-variable basic equation $[n,P] : x^n \leq \bigvee_{p \in P} x^p$ such that $P$ contains at least two distinct positive integers and every element of $P$ is greater than $n$, $\mathsf{CRL} + [n,P]$ has an undecidable equational theory (Theorem 7.17).

Equivalently, theoremhood in the extension of $\mathsf{FL_e}$ by the corresponding structural rules is undecidable; for example for $\mathsf{FL_e}$ with the rule corresponding to $x \leq x^2 \vee x^3$. Previously all known extensions of $\mathsf{FL_e}$ by structural rules had decidable theoremhood.

## Depends on

- [Simple and spineless equations over commutative residuated lattices](simple-and-spineless-equations-over.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Commutative residuated lattices with spineless equations have undecidable word problem](spineless-extensions-of-crl-have-undecidable.md)
- [An expansive simple equation makes a variety of commutative residuated lattices negatively n-potent](expansive-spineless-undecidability/expansive-equations-give-negative-n-potency.md)
- [The equational theory of a negatively n-potent variety containing a machine algebra is at least as hard as acceptance](expansive-spineless-undecidability/equational-theory-at-least-as-hard-as-machine-acceptance.md)

## Expansion

- Prove that the linearization over $\mathsf{CRL}$ of a one-variable basic equation $[n,P]$ whose set $P$ contains at least two distinct positive integers is a spineless simple equation equivalent to $[n,P]$ over $\mathsf{CRL}$ (Galatos and St. John, Lemma 5.4 and Equation (4)).

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46; read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Theorem 5.9, Corollary 5.8, Lemma 5.6, Theorem 7.17 and Section 5.3 of arXiv:2005.00645v1.

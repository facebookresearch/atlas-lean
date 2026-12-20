# Ordinal rank in the cumulative hierarchy

Work in Zermelo-Fraenkel set theory (ZF), with the [cumulative hierarchy](cumulative-hierarchy.md) $(V_\alpha)_{\alpha \in \mathrm{On}}$ and the class $V = \bigcup_{\alpha \in \mathrm{On}} V_\alpha$. For each set $x \in V$ (in ZF, every set lies in $V$), the *ordinal rank* $\operatorname{rank}(x)$ is the least von Neumann ordinal $\alpha$ such that $x \subseteq V_\alpha$.

## Remarks

The source's claims beyond the statement above. Button states that $\operatorname{rank}(x)$ exists for every set $x$ (§11.6, Proposition 11.16, p. 159) and proves that $\operatorname{rank}(x) = \operatorname{lsub}_{y \in x}\operatorname{rank}(y)$ (the least strict upper bound of the ranks of members of $x$, Proposition 11.20, p. 160). Monk defines $\operatorname{rank}(x)$ as the smallest ordinal $\alpha$ such that $x \in V_{\alpha+1}$ (since $V_{\alpha+1} = \mathcal{P}(V_\alpha)$) and proves $\operatorname{rank}(x) = \sup_{y \in x}(\operatorname{rank}(y) + 1)$ (Chapter 12, p. 175 and Theorem 12.7(iv), pp. 175-176). Cantone and Longo define the rank of a set $u \in V$ as the least ordinal $\gamma$ such that $u \in V_\gamma$ (§2, p. 226). For Mathlib's quotient model `ZFSet` at a fixed universe level, pinned Mathlib defines the corresponding recursive rank as `ZFSet.rank` ([Ordinal rank of a ZF set](rank-of-a-zf-set.md)).

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [The cumulative hierarchy in ZF](cumulative-hierarchy.md)

## Proof depends on

- [Foundation holds if and only if every set lies in the cumulative hierarchy](foundation-iff-every-set-in-cumulative-hierarchy.md), ensuring that every set lies in some stage $V_\alpha$.
- [Stages of the cumulative hierarchy are transitive and increasing](stages-transitive-and-increasing.md), ensuring that every set lying in a stage $V_\alpha$ is also a subset of $V_\alpha$ by transitivity of $V_\alpha$.
- [In ZF, von Neumann ordinals are linearly ordered and every nonempty definable class has a least ordinal](../transitive-sets-and-von-neumann-ordinals/zf-ordinal-trichotomy.md), ensuring that the least such ordinal $\alpha$ exists (Button, §11.6, Proposition 11.16, p. 159).

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §11.6, Definition 11.15 and Propositions 11.16 and 11.20, pp. 159-160, <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>.
- J. Donald Monk, *Notes on Set Theory*, July 22, 2024, Chapter 12, p. 175 and Theorem 12.7(iv), pp. 175-176, <https://euclid.colorado.edu/~monkd/full.pdf>.
- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224-237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, §2, p. 226.

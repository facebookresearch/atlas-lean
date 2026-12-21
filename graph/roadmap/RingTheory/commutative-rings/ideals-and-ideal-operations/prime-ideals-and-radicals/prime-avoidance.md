# Prime avoidance

Let $R$ be a commutative ring with identity, let $n \ge 1$, let $\mathfrak a \subseteq R$ be a subset with $x + y \in \mathfrak a$ and $xy \in \mathfrak a$ whenever $x, y \in \mathfrak a$, and let $\mathfrak p_1, \dots, \mathfrak p_n$ be ideals of $R$ such that $\mathfrak p_3, \dots, \mathfrak p_n$ are prime; no ideal is assumed prime when $n \le 2$. If $\mathfrak a \not\subseteq \mathfrak p_j$ for every $j$, then some $x \in \mathfrak a$ lies in none of $\mathfrak p_1, \dots, \mathfrak p_n$. Equivalently, if $\mathfrak a \subseteq \mathfrak p_1 \cup \dots \cup \mathfrak p_n$, then $\mathfrak a \subseteq \mathfrak p_i$ for some $i$.

## Depends on

- [Prime ideal of a commutative ring](prime-ideal.md)
- [Ideal of a ring](../ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

- [Prime ideal of a commutative ring](prime-ideal.md)
- [Ideal of a ring](../ideal.md)

## Remarks

- The source lists the ideals as $\mathfrak p_1, \dots, \mathfrak p_n$ and starts its induction at $n = 1$, which is why $n \ge 1$ above.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Lemma 10.15.2, Tag 00DS, https://stacks.math.columbia.edu/tag/00DS, states the case where $\mathfrak a$ is an ideal: an ideal contained in none of finitely many ideals, all but two of which are prime, has an element outside all of them. J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, Proposition 2.8, p. 6, states the case where $\mathfrak a$ is an ideal and $\mathfrak p_2, \dots, \mathfrak p_r$ are prime.
- Mathlib proves the case where $\mathfrak a$ is an ideal, for finitely many ideals all prime except possibly two: [Ideal.subset_union_prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L1057 "Ideal.subset_union_prime").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf, Lemma (3.19) (Prime Avoidance), p. 13.

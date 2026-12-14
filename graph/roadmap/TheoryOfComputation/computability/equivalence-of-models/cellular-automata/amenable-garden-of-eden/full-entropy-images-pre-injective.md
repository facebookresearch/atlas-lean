# Full-entropy images force pre-injectivity for cellular automata $A^G\to A^G$

Let $G$ be a countable group with a right Følner sequence $\mathcal F=(F_n)$, let $A$ be a finite nonempty alphabet, and let $\tau:A^G\to A^G$ be a cellular automaton. If

$$
h_{\mathcal F}(\tau(A^G))=\log|A|,
$$

then $\tau$ is [pre-injective](../group-foundations/pre-injectivity.md).

## Proof sketch

Suppose pre-injectivity fails. There are distinct mutually erasable patterns $p_1,p_2$ on a finite nonempty set $\Omega$. Choose a memory set $S$ containing $1_G$, put $E=\Omega S^{-1}S$, and choose an $E$-tiling $T$. Let

$$
Z=\{z\in A^G:z|_{t\Omega}\ne tp_1\text{ for every }t\in T\}.
$$

The disjoint sets $tE$ allow simultaneous replacement of each occurrence of $tp_1$ by $tp_2$. These replacements produce an element of $Z$, so $Z$ is nonempty. They preserve the global image: any memory window meeting a replaced block is contained in that block's $tE$ and sees no other replacement. Mutual erasability therefore applies one block at a time at each output site, even if infinitely many blocks are replaced. Consequently $\tau(Z)=\tau(A^G)$.

Each $Z_{tE}$ omits a pattern extending $tp_1$, so the missing-pattern entropy gap and entropy monotonicity give

$$
h_{\mathcal F}(\tau(A^G))=h_{\mathcal F}(\tau(Z))
\le h_{\mathcal F}(Z)<\log|A|,
$$

a contradiction. The existence of distinct patterns ensures $|A|\ge2$.

## Depends on

- [Pre-injective cellular automata over a group](../group-foundations/pre-injectivity.md)
- [Pattern entropy along a Følner sequence](pattern-entropy.md)

## Proof depends on

- [Pre-injectivity is the absence of distinct mutually erasable patterns](../group-foundations/pre-injectivity-and-patterns.md)
- [Existence of $E$-tilings](../../../../../Geometry/geometric-group-theory/amenable-groups/group-tilings/existence-of-separated-coverings.md)
- [A missing pattern on each tile forces an entropy gap](missing-pattern-entropy-gap.md)
- [Cellular automata do not increase pattern entropy](entropy-does-not-increase.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Theorem 5.18, proof of (b) to (c).

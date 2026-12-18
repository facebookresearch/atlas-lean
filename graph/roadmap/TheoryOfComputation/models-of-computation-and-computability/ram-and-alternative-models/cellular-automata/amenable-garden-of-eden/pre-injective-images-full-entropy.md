# Pre-injective cellular automata $A^G\to A^G$ have full-entropy images

Let $G$ be a countable group with a right Følner sequence $\mathcal F=(F_n)$, let $A$ be a finite nonempty alphabet, and let $\tau:A^G\to A^G$ be a [pre-injective cellular automaton](../group-foundations/pre-injectivity.md). Then

$$
h_{\mathcal F}(\tau(A^G))=\log|A|.
$$


## Proof sketch

Put $X=\tau(A^G)$ and choose a memory set $S$ containing $1_G$. If $h_{\mathcal F}(X)<\log|A|$, the estimate

$$
|X_{F_nS^{-1}}|\le |X_{F_n}|\,|A|^{|F_nS^{-1}\setminus F_n|}
$$

and negligible thickening give, for some $n$, $|X_{F_nS^{-1}}|<|A|^{|F_n|}$.

Fix $a_0\in A$ and vary the input arbitrarily on $F_n$, fixing it equal to $a_0$ elsewhere. There are $|A|^{|F_n|}$ inputs. Their outputs all agree outside $F_nS^{-1}$, because a site outside that set has a memory window disjoint from $F_n$. There are fewer possible output patterns inside it, so two distinct inputs have the same global image. They differ only on a finite set, contradicting pre-injectivity. The general entropy upper bound gives equality.

## Depends on

- [Pre-injective cellular automata over a group](../group-foundations/pre-injectivity.md)
- [Pattern entropy along a Følner sequence](pattern-entropy.md)

## Proof depends on

- [Finite thickening is negligible along a right Følner sequence](../../../../../Geometry/geometric-group-theory/amenable-groups/folner-sequences/finite-thickening-is-negligible.md)
- [Pattern entropy upper bound](folner-pattern-entropy-le-log-card.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Theorem 5.18, proof of (c) to (b), equations (5.19)–(5.20).

# Artinian module

Let $R$ be a commutative ring with identity and $M$ an $R$-module. The module $M$ is *Artinian*, or satisfies the *descending chain condition*, if every descending chain $M_1 \supseteq M_2 \supseteq M_3 \supseteq \cdots$ of submodules of $M$ stabilizes: there is an index $n$ with $M_k = M_n$ for all $k \ge n$. The ring $R$ itself is Artinian when it is Artinian as a module over itself; its submodules are its ideals, so this is the notion of an [Artinian ring](artinian-ring.md).

## Remarks

For modules over an arbitrary semiring, Mathlib defines [Artinian modules](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Defs.lean#L42 "IsArtinian") by well-founded strict inclusion of submodules, [equivalently](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L134 "monotone_stabilizes_iff_artinian") by stabilization of every descending chain.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, Worldwide Center of Mathematics, open copy under the CC BY-NC-SA 3.0 license at <https://web.mit.edu/18.705/www/13Ed.pdf>, Definition (16.26), p. 100. The rings here are commutative with identity; see (1.1), p. 1.

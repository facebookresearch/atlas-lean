# Semidirect product of groups

Let $N$ and $G$ be groups and $\varphi\colon G \to \operatorname{Aut}(N)$ a homomorphism. The *semidirect product* $N \rtimes_\varphi G$ is the set $N \times G$ with the multiplication

$$
(n_1, g_1)(n_2, g_2) = \big(n_1\, \varphi(g_1)(n_2),\ g_1 g_2\big).
$$

It is a group with identity $(1, 1)$ and inverse $(n, g)^{-1} = (\varphi(g^{-1})(n^{-1}), g^{-1})$.

Not part of the definition: the maps $n \mapsto (n, 1)$ and $g \mapsto (1, g)$ are injective homomorphisms, the first with normal image, and $(1, g)(n, 1)(1, g)^{-1} = (\varphi(g)(n), 1)$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Proposition 3.10 and the construction before it, p. 47.
- C. Löh, *Geometric Group Theory*, lecture notes, version of July 29, 2022, <https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>, Definition 1.3.3, p. 31.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`SemidirectProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SemidirectProduct.lean#L46 "SemidirectProduct").

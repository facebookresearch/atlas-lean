# Ping-pong lemma for free products

Let $(H_i)_{i\in I}$ be a family of groups, let $G$ be a group, and let $f_i:H_i\to G$ be homomorphisms; assume that $I$ has at least two elements, and that $I$ has at least three elements or some $H_i$ has at least three elements. Let $G$ act on a set $X$ and let $X_i\subseteq X$ ($i\in I$) be non-empty, pairwise disjoint subsets such that for all $i\ne j$ and all $h\in H_i\setminus\{1\}$,

$$
f_i(h)\cdot X_j\subseteq X_i .
$$

Then the homomorphism $\ast_{i\in I}H_i\to G$ from the free product restricting to the $f_i$ is injective. The images of the $f_i$ need not generate $G$.

## Background

- [Free product of monoids and groups](../../../GroupTheory/free-groups/free-products/free-product.md): the free product of the family.

## Sources

- Mathlib, [`Monoid.CoprodI.lift_injective_of_ping_pong`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L902 "Monoid.CoprodI.lift_injective_of_ping_pong").
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Outlook 3.3.2 (two subgroups $G_1,G_2$ with $|G_1|\ge3$, $|G_2|\ge2$ generating $G$).

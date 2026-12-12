# Semidirect products by a finite cyclic group with conjugate images are isomorphic

Let $N$ be a group, $Q$ a finite cyclic group and $\theta, \theta'\colon Q \to \operatorname{Aut}(N)$ homomorphisms such that the subgroups $\theta(Q)$ and $\theta'(Q)$ of $\operatorname{Aut}(N)$ are conjugate. Then $N \rtimes_\theta Q \cong N \rtimes_{\theta'} Q$.

## Remarks

The source's claims beyond the statement above. Milne, the notes after Summary 3.20, p. 50: "If $Q$ is infinite, the proof Lemma 3.19 fails (it may not be possible to choose $a'$ to generate $Q$). The following counterexample was provided by Thomas Lamm. Let $N = C_{25}$ with generator $a$, $Q = C_\infty$ with generator $b$."

## Expansion

Statement prerequisites:

- [Conjugate of a subgroup](../../permutation-groups/finite-permutation-groups/intersections-of-conjugate-soluble-subgroups/conjugate-subgroup.md), for conjugacy of the two images

- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the resulting isomorphism

- [Semidirect product of groups](semidirect-product.md), for $N \rtimes_\theta Q$
- [Automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md), for $\operatorname{Aut}(N)$
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md), for the cyclic group $Q$

Proof prerequisites:

- [Compatible isomorphisms of the factors give an isomorphism of semidirect products](compatible-isomorphisms-of-factors-give-an-isomorphism-of-semidirect-products.md), applied with an automorphism $\alpha$ of $N$ conjugating a generator $\theta(a)$ to a generator $\theta'(a^i)$, $i$ prime to $|Q|$, and with $\beta(q) = q^i$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Lemma 3.19 and the notes after Summary 3.20, p. 50.

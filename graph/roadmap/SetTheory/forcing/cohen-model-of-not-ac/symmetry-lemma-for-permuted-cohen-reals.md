# Symmetry lemma for permutations of the Cohen reals

Let $M$ be a countable transitive model of ZFC, $P = \mathrm{Fn}(\omega \times \omega, 2, \aleph_0)$, and $\dot a_i$, $\dot A$ the canonical names of the Cohen reals and of their set. Let $\varphi(u_0, \dots, u_{k-1}, v_0, \dots, v_{l-1}, w)$ be a formula of the language of set theory, $\alpha_0, \dots, \alpha_{k-1}$ ordinals of $M$, $i_0, \dots, i_{l-1} < \omega$, and $\pi\in M$ a permutation of $\omega$ with action $\pi'$ on $P$. Then for every $p \in P$,

$$p \Vdash \varphi(\check\alpha_0, \dots, \check\alpha_{k-1}, \dot a_{i_0}, \dots, \dot a_{i_{l-1}}, \dot A) \iff \pi'(p) \Vdash \varphi(\check\alpha_0, \dots, \check\alpha_{k-1}, \dot a_{\pi(i_0)}, \dots, \dot a_{\pi(i_{l-1})}, \dot A).$$

For the forward direction, take an $M$-generic $H$ containing $\pi'(p)$. Since $\pi$ and its inverse belong to $M$, $(\pi')^{-1}[H]$ is $M$-generic, contains $p$, and gives the same extension, and the evaluations of the names transform as for the canonical names. The converse uses $\pi^{-1}$.

## Depends on

- [Canonical names of the Cohen reals under permutations](names-of-the-cohen-reals-under-permutations.md)
- [The forcing theorem](../generic-extensions/forcing-theorem.md)

## Proof depends on

- [Permutations of ω act on the forcing that adds ω Cohen reals](permutations-of-the-cohen-forcing.md)
- [Canonical names of the Cohen reals under permutations](names-of-the-cohen-reals-under-permutations.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013, Section 19, Lemma 122 and its proof, pp. 74–75, <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.

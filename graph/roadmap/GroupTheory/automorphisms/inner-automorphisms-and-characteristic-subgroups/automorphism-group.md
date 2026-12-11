# Automorphism group

Let $M$ be a set with a binary operation, for instance a group. An *automorphism* of $M$ is a bijection $\varphi\colon M \to M$ with $\varphi(xy) = \varphi(x)\varphi(y)$ for all $x, y$; its inverse map is again an automorphism. The automorphisms of $M$ form a group $\operatorname{Aut}(M)$ under composition, with product $(\varphi\psi)(x) = \varphi(\psi(x))$, the identity map as identity element, and inverse maps as inverses.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 3, "Automorphisms of groups", p. 43 (for groups; the binary-operation setting follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulAut`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/End.lean#L630 "MulAut").

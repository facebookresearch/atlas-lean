# The number of Sylow p-subgroups is congruent to 1 modulo p

Let $G$ be a group and $p$ a prime, and suppose that $G$ has only finitely many [Sylow $p$-subgroups](sylow-subgroup.md); every finite group satisfies this. Then the number $n_p$ of Sylow $p$-subgroups of $G$ satisfies $n_p \equiv 1 \pmod p$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Theorem 5.6(b) (Sylow II), p. 79, with the proof on p. 80 (for finite $G$; the general form follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`card_sylow_modEq_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L375 "card_sylow_modEq_one").

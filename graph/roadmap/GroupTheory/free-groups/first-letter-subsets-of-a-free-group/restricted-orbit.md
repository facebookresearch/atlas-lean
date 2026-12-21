# Deleting the initial letter in a restricted orbit

Let $S$ be a set with decidable equality, and let the free group $F(S)$ act on a set $X$ on the left. For $x\in X$ and each signed letter $b$ (a generator or its formal inverse), let $C_b x$ denote the set of all $g x$ for which the reduced word of $g\in F(S)$ starts with $b$. Given a signed letter $a$, write $a^{-1}$ for the opposite sign on the same generator, also viewed as a one-letter group element. Then

$$
a^{-1}(C_a x)=\{x\}\cup\bigcup_{b\ne a^{-1}} C_b x.
$$

On the left, $a^{-1}$ acts on every point of $C_ax$; the union runs over signed letters. The action need not be free.

Source: Mathlib, [FreeGroup.Orbit.duplicate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Orbit.lean#L74 "FreeGroup.Orbit.duplicate").

# Kernel of integer reduction modulo a natural number

Let $a\in\mathbb Z$ and $m\in\mathbb N$. The image of $a$ in the [integers modulo $m$](integers-modulo-a-natural-number.md) equals zero if and only if $m$ divides $a$ in $\mathbb Z$. For modulus zero this means $a=0$; for modulus one every integer maps to zero.

## Sources

- Mathlib, [`ZMod.intCast_zmod_eq_zero_iff_dvd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ZMod/Basic.lean#L512-L513).

# Chinese remainders for a finite family of residue rings

Let $I$ be finite and $m_i$ a natural number for each $i\in I$, with
$\gcd(m_i,m_j)=1$ whenever $i\ne j$. Put $M=\prod_{i\in I}m_i$. The Chinese remainder
isomorphism of rings is

$$
\mathbb Z/M\mathbb Z\longrightarrow\prod_{i\in I}\mathbb Z/m_i\mathbb Z,
\qquad [a]_M\longmapsto ([a]_{m_i})_{i\in I}.
$$

Here $[a]_m$ denotes the class of an integer $a$ modulo $m$. Modulus zero gives the
integers themselves. For $I=\varnothing$, $M=1$ and both rings have one element.

## Sources

- Mathlib, [`ZMod.prodEquivPi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ZMod/QuotientRing.lean#L78-L85 "ZMod.prodEquivPi"); for its coordinates, [`ZMod.prodEquivPi_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ZMod/QuotientRing.lean#L89-L93 "ZMod.prodEquivPi_apply").

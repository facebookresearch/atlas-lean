# Encoding of PPAL* formulas

**Encoding of PPAL* formulas.** Let $AP$ be a finite nonempty type of propositions, enumerated
as $e : AP \simeq \{0, \dots, |AP| - 1\}$, and let $\langle a, b \rangle$ be Mathlib's pairing
`Nat.pair` of natural numbers, $b^2 + a$ if $a < b$ and $a^2 + a + b$ otherwise. The code of a
PPAL* formula is defined by recursion: $\top$ has code $0$, and a
formula built by the connective of tag $t$ from data of code $m$ has code $11m + t + 1$, where the
tags and the codes of the data are: $\varphi \wedge \psi$, tag $0$, $\langle \varphi, \psi \rangle$;
$\neg\varphi$, tag $1$, $\varphi$; $\exists i\, \varphi$, tag $2$, $\langle i, \varphi \rangle$;
$i = 0$, tag $3$, $i$; $i \bmod k = 0$, tag $4$, $\langle i, k \rangle$; $i = j + k$, tag $5$,
$\langle i, \langle j, k \rangle \rangle$; $p_i$, tag $6$, $|AP| \cdot i + e(p)$;
$\langle i \rangle \varphi$, tag $7$, $\langle i, \varphi \rangle$; $\{\varphi!\}\psi$, tag $8$,
$\langle \varphi, \psi \rangle$; $\{\varphi!\}^k \psi$, tag $9$,
$\langle k, \langle \varphi, \psi \rangle \rangle$; and $\{\varphi!\}^* \psi$, tag $10$,
$\langle \varphi, \psi \rangle$, each formula among the data standing for its code.

## Sources

- introduced here, for the formulas of D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over parameterized systems*, AAMAS 2021, 1254–1262, Definitions 3.3 and 4.4 (numbering of arXiv:2102.04361v3, the version read), which are given there to algorithms as input without a fixed encoding.

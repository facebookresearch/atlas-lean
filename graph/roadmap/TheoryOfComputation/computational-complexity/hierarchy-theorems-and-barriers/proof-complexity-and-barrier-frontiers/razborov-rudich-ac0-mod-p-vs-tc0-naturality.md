# Naturality of $\mathrm{AC}^0[p]$ lower bounds and the $\mathrm{TC}^0$ cryptographic frontier

For every prime $p$, the Razborov–Smolensky $\mathrm{AC}^0[p]$ lower bound yields a $\mathrm{P}$-natural property (ruling out subexponentially secure PRFs in $\mathrm{AC}^0[p]$), whereas a sufficiently hard $\mathrm{TC}^0$-computable PRF, such as the DDH-based Naor–Reingold function, would rule out natural proofs against $\mathrm{TC}^0$.

## Statement

1. *Naturality of $\mathrm{AC}^0[p]$ lower bounds*: For every prime $p$, the Razborov–Smolensky lower bound naturalizes: it yields a $\mathrm{P}$-natural property useful against $\mathrm{AC}^0[p]$. Consequently, by the Razborov–Rudich natural proofs barrier, no subexponentially secure ($2^{n^\varepsilon}$-hard) pseudorandom function family exists in $\mathrm{AC}^0[p]$.

2. *$\mathrm{TC}^0$ barrier frontier*: If some pseudorandom function family computable in $\mathrm{TC}^0$ is secure against circuits of size $2^{n^\varepsilon}$ with distinguishing advantage at most $2^{-n^\varepsilon}$, for some constant $\varepsilon > 0$, then no $\mathrm{P}/\mathrm{poly}$-natural property is useful against $\mathrm{TC}^0$. The Naor–Reingold function family is computable in $\mathrm{TC}^0$, and its security rests on the decisional Diffie–Hellman assumption; the $\mathrm{TC}^0$ candidate Razborov and Rudich name is subset-sum based (Impagliazzo–Naor).

## Proof

For part 1, Razborov and Rudich (Section 3.2; Section 4) show that the Razborov–Smolensky argument yields a $\mathrm{P}$-natural property useful against $\mathrm{AC}^0[p]$, and the barrier then excludes subexponentially secure pseudorandom functions there. Part 2 follows directly from Razborov–Rudich (Section 4; Section 6) applied to such a $\mathrm{TC}^0$-computable family.

## Depends on

- [Razborov-Rudich: the natural proofs barrier](../natural-proofs-barrier/razborov-rudich-natural-proofs.md)
- [Natural property](../natural-proofs-barrier/natural-property.md)
- [Smolensky's theorem: MOD_q is not in AC0\[p\]](../../../circuit-complexity/lower-bounds-for-restricted-circuits/constant-depth-circuit-lower-bounds/smolensky-s-theorem-mod-q-is-not-in-ac0-p.md)
- [The Naor–Reingold function is a PRF under DDH](../../../../ComputerScience/cryptography/symmetric-key/pseudorandom-function-constructions/naor-reingold-prf-security-under-ddh.md)

## Proof depends on

- [Razborov-Rudich: the natural proofs barrier](../natural-proofs-barrier/razborov-rudich-natural-proofs.md)
- [Natural property](../natural-proofs-barrier/natural-property.md)
- [Smolensky's theorem: MOD_q is not in AC0\[p\]](../../../circuit-complexity/lower-bounds-for-restricted-circuits/constant-depth-circuit-lower-bounds/smolensky-s-theorem-mod-q-is-not-in-ac0-p.md)
- [Razborov–Smolensky polynomial approximation of AC0\[p\]](../../../circuit-complexity/lower-bounds-for-restricted-circuits/constant-depth-circuit-lower-bounds/razborovsmolensky-polynomial-approximation-of.md)
- [The Naor–Reingold function is a PRF under DDH](../../../../ComputerScience/cryptography/symmetric-key/pseudorandom-function-constructions/naor-reingold-prf-security-under-ddh.md)

## Sources

- A. A. Razborov and S. Rudich, "Natural proofs", *Journal of Computer and System Sciences* 55(1):24–35, 1997, Section 3.2 ($\mathrm{AC}^0[q]$ lower bounds, $q$ a prime power, are $\mathrm{NC}^2$-natural, hence $\mathrm{P}$-natural), Section 4 (Theorem 4.1 and the remark after Theorem 4.3) and Section 6 (a natural proof against $\mathrm{TC}^0$ would break a $\mathrm{TC}^0$ pseudo-random function), [https://doi.org/10.1006/jcss.1997.1494](https://doi.org/10.1006/jcss.1997.1494).
- M. Naor and O. Reingold, "Number-theoretic constructions of efficient pseudo-random functions", *Journal of the ACM* 51(2):231–262, 2004, Section 1 (the DDH-based pseudo-random function; computable in $\mathrm{TC}^0$, Section 4.3), [https://doi.org/10.1145/972639.972643](https://doi.org/10.1145/972639.972643).

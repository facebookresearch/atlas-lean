# Christodoulou irreducible mass of a Kerr black hole

**Theorem.** A Kerr black hole of mass $M > 0$ and angular momentum $J = aM$ with $|a| \le M$ has horizon area $A = 8\pi M r_{+}$, where $r_{+} = M + \sqrt{M^2 - a^2}$. Its mass satisfies $M^2 = M_{\mathrm{irr}}^2 + J^2/(4 M_{\mathrm{irr}}^2)$ with $M_{\mathrm{irr}} = \sqrt{A/16\pi}$, so $M_{\mathrm{irr}} \le M \le \sqrt 2\, M_{\mathrm{irr}}$.

Setting. Units $G = c = 1$; the Kerr metric in Boyer–Lindquist coordinates with parameters $M > 0$ and $a$, $|a| \le M$; $r_{\pm} = M \pm \sqrt{M^2 - a^2}$; the event horizon is $r = r_{+}$ and its cross-sections have area $A = 4\pi (r_{+}^2 + a^2)$.

1. $A = 8\pi M r_{+}$.
2. With $M_{\mathrm{irr}} = \sqrt{A/(16\pi)}$ and $J = aM$: $M^2 = M_{\mathrm{irr}}^2 + J^2/(4 M_{\mathrm{irr}}^2)$.
3. $M_{\mathrm{irr}} \le M \le \sqrt 2\, M_{\mathrm{irr}}$, with $M = M_{\mathrm{irr}}$ exactly when $a = 0$ and $M = \sqrt 2\, M_{\mathrm{irr}}$ exactly when $|a| = M$. Hence $M - M_{\mathrm{irr}} \le (1 - 1/\sqrt 2)\, M$.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](kerr-metric-boyer-lindquist.md)
- [Horizons and extremality of the Kerr metric](kerr-horizons-and-extremality.md)

## Proof depends on

- [Horizons and extremality of the Kerr metric](kerr-horizons-and-extremality.md): the outer root of the horizon polynomial.

## Expansion

Since $r_{+}^2 - 2M r_{+} + a^2 = 0$, $r_{+}^2 + a^2 = 2M r_{+}$, which is part 1. Then $M_{\mathrm{irr}}^2 = M r_{+}/2$ and $J^2/(4 M_{\mathrm{irr}}^2) = M a^2/(2 r_{+})$, whose sum is $M (r_{+}^2 + a^2)/(2 r_{+}) = M^2$. Part 3 follows from $M \le r_{+} \le 2M$. Christodoulou showed that processes such as the [Penrose process](negative-killing-energy.md) can lower $M$ toward $M_{\mathrm{irr}}$ but never below it, and that reversible processes keep $M_{\mathrm{irr}}$ fixed; with Hawking's area theorem (horizon area does not decrease under the null energy condition) this bounds the extractable rotational energy by about $29\%$ of the mass of an extremal hole. The area theorem is Hawking's (1971) and is not used in the proof above.

## Sources

- H. S. Reall, [*Black Holes*](http://www.damtp.cam.ac.uk/user/hsr1000/black_holes_lectures_2024.pdf), Cambridge Part III (2024), §7.6, Eqs. (7.44)–(7.46): irreducible mass, the mass–angular-momentum identity and its relation to horizon area.
- S. A. Teukolsky, "The Kerr metric", Classical and Quantum Gravity 32 (2015), 124006; arXiv:1410.2130v2, §5, Eq. (5.1): the horizon area $A = 8\pi M r_+$. https://doi.org/10.1088/0264-9381/32/12/124006
- D. Christodoulou, "Reversible and irreversible transformations in black-hole physics", Physical Review Letters 25 (1970), 1596–1597. https://doi.org/10.1103/PhysRevLett.25.1596
- S. W. Hawking, "Gravitational radiation from colliding black holes", Physical Review Letters 26 (1971), 1344–1346. https://doi.org/10.1103/PhysRevLett.26.1344
- D. Christodoulou and R. Ruffini, "Reversible transformations of a charged black hole", Physical Review D 4 (1971), 3552–3555. https://doi.org/10.1103/PhysRevD.4.3552

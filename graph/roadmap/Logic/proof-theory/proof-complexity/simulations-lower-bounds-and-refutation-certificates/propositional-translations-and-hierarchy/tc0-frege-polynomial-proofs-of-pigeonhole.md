# Polynomial-size TC^0-Frege proofs of the pigeonhole principle

Constant-depth threshold logic ($\mathrm{TC}^0$-Frege) admits polynomial-size proofs of the propositional pigeonhole principle $\mathrm{PHP}^{n+1}_n$, and the corresponding two-sorted bounded arithmetic theory $VTC^0$ proves the relational pigeonhole principle.

Let $\mathrm{PHP}^{n+1}_n$ be the propositional pigeonhole principle tautology on $(n+1) n$ variables $p_{i,j}$ ($1 \le i \le n+1$, $1 \le j \le n$). In the two-sorted language $\mathcal{L}^2_A$ of $VTC^0$, represent a mapping by a string variable $X$ encoding pairs $(y, z)$ (writing $X(y, z)$ for $\langle y, z \rangle \in X$, read as $y$ being an image of $z$).

**Theorem (Beame–Pitassi; Nguyen–Cook; Cook–Nguyen; Müller–Tzameret).**

1. *Polynomial-size $\mathrm{TC}^0$-Frege proofs:* There exists a constant depth $d_0 \ge 1$ such that for all $n \ge 1$, $\mathrm{PHP}^{n+1}_n$ admits a depth-$d_0$ $\mathrm{TC}^0$-Frege proof of size polynomial in $n$ (Beame–Pitassi 1998, Section 3.6; Müller–Tzameret 2014, Section 1.1, citing Cook–Nguyen 2010).
2. *Provability in $VTC^0$ (Nguyen–Cook 2006, Appendix B, Theorem B.1, p. 38):* The two-sorted bounded arithmetic theory $VTC^0$ proves the relational pigeonhole principle asserting that if every input $z \le a$ has an image $y < a$, then some $y < a$ is shared by two distinct inputs:

    $$
    VTC^0 \vdash \forall z \le a\, \exists y < a\, X(y, z) \supset \exists y < a\, \exists z_1 \le a\, \exists z_2 < z_1\, \bigl(X(y, z_1) \wedge X(y, z_2)\bigr).
    $$

## Depends on

- [TC^0-Frege (threshold logic)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)
- [Cook–Nguyen two-sorted theory VTC^0](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-foundations/two-sorted-theory-vtc0.md)
- [Frege p-simulates Cutting Planes and mutual p-simulation of threshold logic](tc0-frege-p-simulates-cutting-planes.md)

## Proof depends on

- [TC^0-Frege (threshold logic)](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)
- [Cook–Nguyen two-sorted theory VTC^0](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-foundations/two-sorted-theory-vtc0.md)

## Sources

- S. Müller and I. Tzameret, "Short propositional refutations for dense random 3CNF formulas", *Annals of Pure and Applied Logic* 165(12):1864–1918, 2014, [doi:10.1016/j.apal.2014.08.001](https://doi.org/10.1016/j.apal.2014.08.001), author's copy [https://pure.royalholloway.ac.uk/ws/files/23615316/3CNF_EF.pdf](https://pure.royalholloway.ac.uk/ws/files/23615316/3CNF_EF.pdf) (Section 1.1: $\mathrm{TC}^0$-Frege admits polynomial-size proofs of the propositional pigeonhole principle, citing Cook–Nguyen 2010).
- P. Beame and T. Pitassi, "Propositional proof complexity: past, present, and future", *Bulletin of the EATCS* 65:66–89, 1998, author's copy [http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf](http://www.math.ucsd.edu/~sbuss/CourseWeb/Math268_2014W/BeamePitassi_pastpresentfuture.pdf) (Section 3.6: polynomial-size $\mathrm{TC}^0$-Frege proofs of symmetric counting principles including $\mathrm{PHP}$).
- P. Nguyen and S. Cook, "Theories for $\mathrm{TC}^0$ and other small complexity classes", *Logical Methods in Computer Science* 2(1:3):1–40, 2006, [doi:10.2168/LMCS-2(1:3)2006](https://doi.org/10.2168/LMCS-2(1:3)2006), open copy [https://lmcs.episciences.org/2257/pdf](https://lmcs.episciences.org/2257/pdf) (Appendix B, Theorem B.1, p. 38: provability of the relational pigeonhole principle in $VTC^0$).
- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapters IX–X: $VTC^0$ and $\mathrm{TC}^0$-Frege).

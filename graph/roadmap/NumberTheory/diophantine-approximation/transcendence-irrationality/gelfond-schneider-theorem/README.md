# Hilbert's seventh problem: the Gelfond–Schneider theorem

Let $a$ and $b$ be complex numbers that are algebraic over $\mathbb{Q}$, with $a \ne 1$ and $b$ not rational, and let $z$ be a complex number with $e^z = a$. Then $e^{bz}$ is transcendental over $\mathbb{Q}$. As $z$ runs through the logarithms of $a$, the numbers $e^{bz}$ are the values of $a^b$, so every value of $a^b$ is transcendental; the hypothesis $e^z = a$ already gives $a \ne 0$.

Hilbert asked for a proof that $\alpha^\beta$, for an algebraic base $\alpha$ and an irrational algebraic exponent $\beta$, is always transcendental or at least irrational, with $2^{\sqrt 2}$ and $e^\pi = i^{-2i}$ as examples. He gave the same question a geometric form: in an isosceles triangle whose base angle and vertex angle have an algebraic irrational ratio, the ratio of base to side is transcendental (Problem 7, pp. 455–456). Gelfond and Schneider answered it independently in 1934.

## Idea

Hermite and Lindemann had shown that $e^\alpha$ is transcendental for every algebraic $\alpha \ne 0$, which settles $e$ and $\pi$; see the [Hermite–Lindemann theorem](../hermite-lindemann.md) and the [transcendence of $\pi$](../transcendental-pi.md). Hilbert asked for the next case, where an exponential takes an algebraic value $a = e^z$ at a point $z$ that need not be algebraic, and one looks at the value at $bz$. The theorem says that $a$, $b$ and $a^b$ cannot all be algebraic unless $b$ is rational or $a$ is $0$ or $1$. For instance $2^{\sqrt 2}$ is transcendental, and so is $e^\pi$, a value of $i^{-2i}$ (take $z = i\pi/2$, so $e^z = i$, and $b = -2i$). An equivalent form: if $\alpha$ and $\beta$ are nonzero algebraic numbers and $\log \alpha$, $\log \beta$ are linearly independent over $\mathbb{Q}$, then they are linearly independent over the algebraic numbers.

Both proofs assume that $e^{bz}$ is algebraic and build an auxiliary function of a complex variable $t$, with integer coefficients of controlled size and many zeros. Gelfond's is a polynomial in $e^{t}$ and $e^{bt}$ that vanishes to high order at many integer multiples of $z$. Schneider's is a polynomial in $t$ and $e^{zt}$ that vanishes at many points $m + nb$ with integers $m$ and $n$. In both, analytic estimates force a further value of the function, or of one of its derivatives, to be small, while this value is a nonzero algebraic number that cannot be that small.

## Statements

- [Gelfond–Schneider theorem for every value of a complex power](gelfond-schneider-complex-exp.md)
- [Gelfond–Schneider theorem for real powers](gelfond-schneider-real-rpow.md): the special case of a positive real base and a real exponent, with the real power $\alpha^\beta$

## In Mathlib

- [Transcendental element of an algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Defs.lean#L49 "Transcendental")
- [Algebraic element of an algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Defs.lean#L45 "IsAlgebraic")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 7, pp. 455–456. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- A. Gelfond, *Sur le septième problème de Hilbert*, Bull. Acad. Sci. URSS, VII série, Classe des sciences mathématiques et naturelles, 1934, no. 4, 623–634.
- Th. Schneider, *Transzendenzuntersuchungen periodischer Funktionen I. Transzendenz von Potenzen*, J. Reine Angew. Math. 172 (1935), 65–69; the volume is dated 1935, and zbMATH dates the paper 1934 (Zbl 0010.10501).
- R. Tijdeman, *Hilbert's seventh problem: on the Gel'fond–Baker method and its applications*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 241–268.

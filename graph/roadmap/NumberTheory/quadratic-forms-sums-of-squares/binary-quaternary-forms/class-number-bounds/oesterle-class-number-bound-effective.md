# Oesterlé's class number bound up to a constant

There is a real number $C > 0$ such that for every fundamental discriminant $D < 0$, with $d = |D|$,

$$\vartheta(d) \log d \le C\, h(D), \qquad \vartheta(d) = \prod_{p \in P(d)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$

where $P(d)$ is the set of primes dividing $d$ other than the largest one (the empty product being
$1$), $\log$ is the natural logarithm and $h(D)$ is the Gauss class number of $D$.

This is Oesterlé's Théorème 1 without its effectivity clause. Théorème 1 asserts moreover that $C$ is
effectively computable: his proof produces $C$ from the constants of [Goldfeld's
criterion](goldfeld-oesterle-class-number-criterion.md) for finitely many explicit data. The statement
above asserts only that $C$ exists. Effectivity is a property of Oesterlé's proof, recorded by
[Oesterlé's admissible constant](oesterle-class-number-lower-bound.md) $C = 7000$.

## Depends on

- [Gauss class number of a discriminant](kronecker-s-class-number-sums/gauss-class-number.md)
- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Prime number](../../../primes-primality/prime-number.md), for $P(d)$

## Proof depends on

The proof is Oesterlé's §4.3, by cases on whether $37$ or $139$ divides $d$; $C$ is the largest of the three
constants below.

- [Oesterlé's bound when the discriminant is prime to $37 \cdot 139$](oesterle-class-number-bound-proof/bound-prime-to-37-and-139.md)
- [Oesterlé's bound when $37$ divides the discriminant and $139$ does not](oesterle-class-number-bound-proof/bound-divisible-by-37-not-139.md)
- [Oesterlé's bound when $139$ divides the discriminant](oesterle-class-number-bound-proof/bound-divisible-by-139.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310) and its proof in §4.3 (pp. 320–321), with §1.4 a) (p. 312), §§2.1–2.2 (p. 313), §§4.1–4.2 (pp. 319–320) and Théorème 2 (p. 318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). The displayed formulas are legible in the page images of the Numdam scan; its text layer omits them.
- Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in* $\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, [proof of Proposition 2.6, p. 615](https://doi.org/10.1017/S0305004125101825), which quotes Théorème 1 and §5.1 as $h(D) \ge (\log|D|/7000) \prod_{p \in P(|D|)} (1 - \lfloor 2\sqrt p \rfloor/(p + 1))$; this gives the statement with $C = 7000$.

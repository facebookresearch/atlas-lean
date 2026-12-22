# The standard character at a place and its conductor

Let $v$ be a place of a number field $K$. Write $F=K_v$ and let $E$ be the completion
of $\mathbb Q$ below $v$. For $E=\mathbb R$ put $\psi_E(t)=e^{-2\pi i t}$. For
$E=\mathbb Q_p$ there is a unique continuous additive character $\psi_E$ into the complex
unit circle with kernel $\mathbb Z_p$ and $\psi_E(p^{-n})=e^{2\pi i/p^n}$ for every integer
$n\ge 0$. In either case

$$
\psi_v(x)=\psi_E(\operatorname{Tr}_{F/E}x)
$$

is a nontrivial continuous additive character of $F$ with values in the unit circle.
In particular, the trace at a complex place is $z\mapsto 2\operatorname{Re} z$.

At a finite place let $\mathcal O_v$ be the valuation ring and $\mathfrak d_v$ its
different over $\mathbb Z_p$. The conductor, in the convention of the largest fractional
$\mathcal O_v$-ideal on which $\psi_v$ is trivial, is the inverse different:

$$
\{a\in F:\psi_v(ax)=1\text{ for every }x\in\mathcal O_v\}
=\mathfrak d_v^{-1}.
$$

## Depends on

- [Adelic norm](../adeles-and-ideles/adelic-norm.md), for the completions and the distinction between real, complex and finite places.
- [The p-adic numbers](../../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md) at a rational prime.
- [The p-adic integers](../../../p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md), for the kernel at the base field.
- [Ideals below the different](../../../../RingTheory/ramification/different-and-discriminant-ideals/le-different-ideal-iff-mul-dual-le-one.md), for the different and trace dual.

## Proof depends on

- [The quotient of the p-adic field by its integers](../../../p-adic-numbers/p-adic-pontryagin-duals/padic-quotient-int.md), on which the fractions with prime-power denominator specify the character.
- [Trace criterion against a principal fractional ideal](../../../../RingTheory/ramification/different-and-discriminant-ideals/map-trace-le-span-singleton-iff.md), with base ideal $\mathbb Z_p$, to identify the fractional ideals in the kernel.

## Sources

- [Poisson summation formula for adeles](adelic-poisson-summation.md), opening paragraph, for the signs and trace convention.
- B. Poonen, *Tate's thesis*, MIT 18.786, Spring 2015, PDF of 2025-10-11, §4.3, paragraph after Definition 4.5 (not read; unverified).

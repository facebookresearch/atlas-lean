# Quotient integration along a chain of unimodular subgroups

Let $H_1 \subseteq H_2 \subseteq H$ be unimodular locally compact Hausdorff groups with a countable basis of open sets, each closed in the next, and fix Haar measures on them. By the [quotient integral formula](invariant-measure-on-the-quotient-and-the-quotient-integral-formula.md), $H_1\backslash H$, $H_2\backslash H$ and $H_1\backslash H_2$ carry right-invariant measures normalized compatibly with these Haar measures. The right-invariant measure on $H_1\backslash H$ is then the product of those on $H_2\backslash H$ and $H_1\backslash H_2$: integrating over $H_1\backslash H$ is integrating first over $H_1\backslash H_2$ and then over $H_2\backslash H$,

$$
\int_{H_1\backslash H} \varphi(\dot x)\, d\dot x = \int_{H_2\backslash H} \int_{H_1\backslash H_2} \varphi(\dot y\, x)\, d\dot y\, d\dot x
$$

for every continuous compactly supported function $\varphi$ on $H_1\backslash H$.

## Depends on

- [Invariant measure on the quotient and the quotient integral formula](invariant-measure-on-the-quotient-and-the-quotient-integral-formula.md), for the normalized measures on the three quotients

## Proof depends on

- [Invariant measure on the quotient and the quotient integral formula](invariant-measure-on-the-quotient-and-the-quotient-integral-formula.md), for the integration formulas of the three pairs

## Sources

- J. Arthur, "An introduction to the trace formula", in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4, American Mathematical Society, 2005, 1–263, <https://www.claymath.org/library/proceedings/cmip04c.pdf>: §1, p. 9, the paragraph after the geometric expansion of the trace, which uses that for unimodular $H_1 \subset H_2 \subset H$ the right-invariant measure on $H_1\backslash H$ factors as the product of the right-invariant measures on $H_2\backslash H$ and $H_1\backslash H_2$.

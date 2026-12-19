# A nonunit derivative causes a collision in a dual-number fiber

**Lemma (Al-Ezeh–Al-Maktry–Frisch, proof of Theorem 4.1, §4, p. 8).** Let $R$ be a finite commutative ring with identity, and let $D=R[T]/(T^2)$ with $\varepsilon=T\bmod T^2$. Write $f=f_0+\varepsilon f_1$ with $f_0,f_1\in R[X]$, and let $f_0'$ be the formal derivative of $f_0$. If $f_0'(a)$ is not a unit for some $a\in R$, then there is a nonzero $b\in R$ for which the distinct dual numbers $a$ and $a+b\varepsilon$ have the same image under evaluation of $f$.

## Depends on

- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [Three value tables determine a polynomial function on dual numbers](equality-of-functions.md), for the evaluation rule $f(a+b\varepsilon)=f_0(a)+\varepsilon(bf_0'(a)+f_1(a))$.
- In the proof of condition (2) of Theorem 4.1, the nonunit $f_0'(a)$ has a nonzero annihilator $b$ because $R$ is finite. Then $bf_0'(a)=0$, so the evaluation rule gives $f(a+b\varepsilon)=f(a)$ even though the inputs have different infinitesimal coordinates.

## Sources

- Hasan Al-Ezeh, Amr Ali Al-Maktry and Sophie Frisch, [*Polynomial functions on rings of dual numbers over residue class rings of the integers*](https://doi.org/10.1515/ms-2021-0039), *Mathematica Slovaca* 71 (2021), no. 5, 1063–1088. Read as [arXiv:1910.00238v4](https://arxiv.org/abs/1910.00238v4): §4, proof of condition (2) of Theorem 4.1, p. 8; evaluation rule in Lemma 2.7, pp. 3–4.

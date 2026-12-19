# A polynomial permutation of the dual numbers induces a permutation of the base ring

**Lemma (Al-Ezeh–Al-Maktry–Frisch, proof of Theorem 4.1, §4, p. 8).** Let $R$ be a finite commutative ring with identity, and let $D=R[T]/(T^2)$ with $\varepsilon=T\bmod T^2$. For $f_0,f_1\in R[X]$, if evaluation of $f=f_0+\varepsilon f_1$ is a bijection $D\to D$, then evaluation of $f_0$ is a bijection $R\to R$.

## Depends on

- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Three value tables determine a polynomial function on dual numbers](equality-of-functions.md), for the evaluation rule: the scalar coordinate of $f(a+b\varepsilon)$ is $f_0(a)$ for $a,b\in R$.
- In the proof of condition (1) of Theorem 4.1, take any $c\in R$ as an output in $D$ with infinitesimal coordinate zero. Surjectivity gives a preimage $a+b\varepsilon$. Comparing scalar coordinates gives $f_0(a)=c$. Thus evaluation of $f_0$ is surjective on the finite set $R$, hence bijective.

## Sources

- Hasan Al-Ezeh, Amr Ali Al-Maktry and Sophie Frisch, [*Polynomial functions on rings of dual numbers over residue class rings of the integers*](https://doi.org/10.1515/ms-2021-0039), *Mathematica Slovaca* 71 (2021), no. 5, 1063–1088. Read as [arXiv:1910.00238v4](https://arxiv.org/abs/1910.00238v4): §4, proof of condition (1) of Theorem 4.1, p. 8; evaluation rule in Lemma 2.7, pp. 3–4.

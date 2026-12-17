# Fourth-power descent for norm-one units in the quadratic construction

Work inside a fixed algebraic closure of $\mathbb Q$. Let $K\subseteq M\subseteq K_\infty$, with $K$ and $M$ number fields and $K_\infty$ totally real, meaning every embedding into $\mathbb C$ has image in $\mathbb R$. Take $a,d\in\mathcal O_K$ and write $G=K(\sqrt a)$ and $H=K(\delta)$, where $\delta^2=d$. Assume $G$ is not totally real, $[GK_\infty:K_\infty]=2$, and $d$ is not a square in $K_\infty$. For every embedding $\sigma:K\to\mathbb R$, require $|\sigma(d)|>1$ and $\sigma(d)>0$ if and only if $\sigma(a)<0$. Juxtaposition denotes the compositum, the smallest field containing the indicated fields, and $N_{L/J}$ denotes the field norm, the determinant over $J$ of multiplication by the given element on $L$. If $x,y\in\mathcal O_G$ and $\varepsilon=x+\delta y$ is a unit of $\mathcal O_{GHM}$ with $N_{GHM/GM}(\varepsilon)=1$, then $\varepsilon^4=u+\delta v$ for some $u,v\in\mathcal O_M$. Moreover, $\varepsilon^4$ is a unit of $\mathcal O_{HM}$ with $N_{HM/M}(\varepsilon^4)=1$.

Alternative proof inputs: the fixed-field calculation in $GHM/M$, Dirichlet’s unit theorem for the totally imaginary quadratic extension $M(\sqrt{ad})/M$, and the Pell-unit torsion bound. If $\sigma_G$ changes the sign of $\sqrt a$ and fixes $HM$, then $\varepsilon/\sigma_G(\varepsilon)$ is fixed by the simultaneous sign change of $\sqrt a$ and $\delta$. It is a norm-one unit of $M(\sqrt{ad})/M$, so it is torsion by Dirichlet’s unit theorem. The Pell-unit torsion bound then gives order dividing four.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)

## Proof depends on

- [A root of unity from an integral Pell equation has order dividing four](pell-unit-torsion-order-divides-four.md)

## Sources

- Alexandra Shlapentokh, "Rings of algebraic numbers in infinite extensions of Q and elliptic curves retaining their rank", Archive for Mathematical Logic 48 (2009), 77–114, doi:10.1007/s00153-008-0118-y; arXiv:0705.4324v1, Section 7, Notation and Assumptions 7.1 and Corollary 7.4, first assertion.

# Field-regime maximizers of the external-field Kac–Rice exponent

The two-variable exponent in the external-field Kac–Rice integral has explicit maximizers in every field regime, with the supercritical maximizers lying beyond the semicircle edge.

Use the setup and the function $G$ from [Exact finite-dimensional Kac–Rice formula with an external field](external-field-finite-dimensional-kac-rice-formula.md). Define

$$
\Phi(\eta)
:= \left(
-\frac{|\eta|\sqrt{\eta^2-2}}{2}
+ \log\frac{|\eta|+\sqrt{\eta^2-2}}{\sqrt{2}}
\right)\mathbf{1}_{\{|\eta|\ge\sqrt{2}\}},
$$

$$
F(x,\gamma)
:= G(x,\gamma)
 + \Phi\!\left(\frac{x+h\gamma}{\sqrt{2\xi''}}\right),
\qquad
\eta:=\frac{x+h\gamma}{\sqrt{2\xi''}},
$$

and set

$$
a:=\frac{\xi'}{\xi''}\in(0,1],
\qquad
h_c:=\sqrt{\xi''-\xi'}.
$$

**Proposition (Belius–Černý–Nakajima–Schmidt, 2022, Proposition 4.2).** The maximizers of $F$ over $\mathbb{R}\times(-1,1)$ are as follows.

1. If $h^2>\xi''-\xi'$, the unique maximizers are $\pm(x_*,\gamma_*)$, where

    $$
    \gamma_*:=\frac{h}{\sqrt{\xi'+h^2}},
    \qquad
    x_*:=\frac{\xi'+\xi''}{\sqrt{\xi'+h^2}},
    \qquad
    \eta_*:=\frac{\xi'+\xi''+h^2}{\sqrt{2\xi''(\xi'+h^2)}}>\sqrt{2},
    $$

    and

    $$
    F(x_*,\gamma_*)
    =\frac{h^2}{2\xi'}-\frac12\log\frac{\xi''}{\xi'}.
    $$

2. If $a<1$ and $h_c\sqrt{a}<h\le h_c$, the unique maximizers are $\pm(x_0,\gamma_0)$, where

    $$
    \gamma_0:=\frac1h\sqrt{\frac{\xi''h^2-\xi'(\xi''-\xi')}{\xi''}},
    \qquad
    x_0:=\frac{h\gamma_0(\xi'+\xi'')}{\xi''-\xi'},
    $$

    $$
    \eta_0:=\frac{h\gamma_0\sqrt{2\xi''}}{\xi''-\xi'},
    \qquad
    H:=\frac{\xi''h^2}{\xi'(\xi''-\xi')},
    $$

    and

    $$
    F(x_0,\gamma_0)=\frac12(H-1-\log H).
    $$

3. If $a<1$ and $0\le h\le h_c\sqrt{a}$, then $(0,0)$ is the unique maximizer and $F(0,0)=0$.

4. If $a=1$ and $h=0$, then $F(x,\gamma)=\frac12\log(1-\gamma^2)+\Phi(x/\sqrt{2\xi''})$, and its maximum is $0$.

## Depends on

- [Exact finite-dimensional Kac–Rice formula with an external field](external-field-finite-dimensional-kac-rice-formula.md): the exponent $G(x,\gamma)$ and the two-dimensional Kac–Rice integral
- [Mean GOE density outside the semicircle and uniform exponential bounds](mean-goe-density-outside-semicircle-bounds.md): the correction $\Phi$ and its uniform exponential control

## Proof depends on

- [Mean GOE density outside the semicircle and uniform exponential bounds](mean-goe-density-outside-semicircle-bounds.md): $\Phi'(\eta)=-\operatorname{sgn}(\eta)\sqrt{\eta^2-2}$ outside $[-\sqrt2,\sqrt2]$
- [Exact finite-dimensional Kac–Rice formula with an external field](external-field-finite-dimensional-kac-rice-formula.md): the latitude and radial-derivative variables that produce $F$

## Sources

- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), article 12, Proposition 4.2, [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).

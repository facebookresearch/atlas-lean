# Cutoff $\phi^4$ measure in a box

Let $d\in\{2,3\}$, $m>0$ and $\lambda>0$, let $\Lambda\subset\mathbb R^d$ be a bounded box, that is, a product of bounded intervals of positive length, and let $\kappa\ge1$. Let $\mu_C$ be the [Gaussian free field measure](gaussian-free-field-and-wick-ordering.md) on $\mathcal S'(\mathbb R^d)$ with covariance $C=(-\Delta+m^2)^{-1}$.

Fix an even function $\chi\in C_c^\infty(\mathbb R^d)$ with $\chi\ge0$ and $\int\chi=1$, and put $\chi_\kappa(x)=\kappa^d\chi(\kappa x)$. The *cutoff field* is the smooth function $\phi_\kappa=\chi_\kappa*\phi$. Under $\mu_C$ each $\phi_\kappa(x)$ is a centred Gaussian variable of variance $c_\kappa=\langle\chi_\kappa,C\chi_\kappa\rangle\in(0,\infty)$, and its Wick powers are

$$
:\!\phi_\kappa(x)^2\!:_C=\phi_\kappa(x)^2-c_\kappa,\qquad
:\!\phi_\kappa(x)^4\!:_C=\phi_\kappa(x)^4-6c_\kappa\phi_\kappa(x)^2+3c_\kappa^2 .
$$

For real numbers $\delta$ and $e$, the *mass counterterm* and the *vacuum counterterm*, let

$$
V_{\Lambda,\kappa}(\phi)=\int_\Lambda\Bigl(\lambda:\!\phi_\kappa(x)^4\!:_C+\tfrac12\delta:\!\phi_\kappa(x)^2\!:_C+e\Bigr)\,dx .
$$

This is a finite random variable that is bounded below for fixed $\kappa$. So $Z_{\Lambda,\kappa}=\int e^{-V_{\Lambda,\kappa}}\,d\mu_C$ lies in $(0,\infty)$. The *cutoff $\phi^4$ measure in $\Lambda$* is the probability measure

$$
d\nu_{\Lambda,\kappa}=\frac1{Z_{\Lambda,\kappa}}\,e^{-V_{\Lambda,\kappa}}\,d\mu_C
$$

on $\mathcal S'(\mathbb R^d)$. In dimension $2$ one takes $\delta=e=0$. In dimension $3$ the numbers $\delta$ and $e$ are chosen as functions of $\lambda$ and the cutoff; this page does not fix them.

## Depends on

- [Euclidean Gaussian free field measure and Wick ordering](gaussian-free-field-and-wick-ordering.md)

## Proof depends on

- [Euclidean Gaussian free field measure and Wick ordering](gaussian-free-field-and-wick-ordering.md), for the law of $\phi_\kappa(x)$

## Expansion

First compare the definition with the cited book, in particular the form of the cutoff and the sign and the normalization of the counterterms. An expansion proves that $V_{\Lambda,\kappa}$ is measurable and bounded below.

## Sources

- J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer, 1987. https://doi.org/10.1007/978-1-4612-4728-9, §8.6 and Chapter 23, for the regularized interaction in two and in three dimensions.

# Relative injectivity by stabilizer means

**Lemma (Frigerio, Lemma 4.22, degree zero).** Let $\Gamma$ be a discrete group acting on a set $S$ with amenable point stabilizers. Let $W$, $A$, and $B$ be real normed spaces with left actions of $\Gamma$ by linear isometries. Equip the continuous dual $V=W'$ with the left dual action $(g\cdot v)(w)=v(g^{-1}\cdot w)$ for $g\in\Gamma$, $v\in V$, and $w\in W$. Equip the space $\ell^\infty(S;V)$ of bounded functions with the supremum norm and the action $(g\cdot f)(s)=g\cdot f(g^{-1}s)$. Suppose $\iota:A\to B$ is a bounded $\Gamma$-equivariant linear injection with a linear left inverse $\sigma:B\to A$ of norm at most one. Then each bounded $\Gamma$-equivariant linear map $\alpha:A\to\ell^\infty(S;V)$ extends to a $\Gamma$-equivariant linear map $\beta:B\to\ell^\infty(S;V)$ with $\beta\circ\iota=\alpha$ and $\|\beta\|\le\|\alpha\|$.

Choose a representative $r$ in each orbit and a left-invariant mean $\mu_r$ on $\ell^\infty(\Gamma_r;\mathbb R)$, where $\Gamma_r$ is the stabilizer of $r$. For $s\in S$, write $r_s$ for its orbit representative and choose $g_s\in\Gamma$ with $g_s\cdot r_s=s$. For $b\in B$ and $w\in W$, the extension is given by

$$
\langle\beta(b)(s),w\rangle=\mu_{r_s}(F_{b,s,w}),\qquad
F_{b,s,w}(h)=\left\langle\big((g_s h)\cdot\alpha(\sigma((g_s h)^{-1}\cdot b))\big)(s),w\right\rangle\quad(h\in\Gamma_{r_s}),
$$

where $\langle v,w\rangle=v(w)$ for $v\in V$. Left invariance makes this formula independent of the choice of transporter $g_s$ for the fixed representative $r_s$.

## Depends on

- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)
- [Zimmer-amenable G-space](zimmer-amenable-g-space.md)

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Section 4.9, Definition 4.20 and the degree-zero construction in the proof of Lemma 4.22, pp. 57–59.

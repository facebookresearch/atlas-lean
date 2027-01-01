# Coulomb–Yukawa comparison with a localization cutoff

**Lemma (Conlon–Lieb–Yau, §II, (2.16) and Lemma 2.1).** Let $h:\mathbb R^3\to\mathbb R$ be an even, compactly supported $C^4$ function with $a_0=h(0)>0$ and $h(z)=a_0+a_1|z|^2+O(|z|^3)$ as $z\to0$, for some $a_1\in\mathbb R$. For a localization length $\ell>0$ and screening parameter $\mu>0$, set

$$
f_{\mu,\ell}(z)=\frac{a_0-e^{-\mu|z|}h(z/\ell)}{|z|}\quad(z\ne0),\qquad f_{\mu,\ell}(0)=a_0\mu.
$$

There is a constant $C_h>0$ depending only on $h$ such that, if $\mu\ell\ge C_h$, then for every integer $M\ge1$, all positions $z_1,\dots,z_M\in\mathbb R^3$, and all charges $e_1,\dots,e_M\in\{-1,1\}$,

$$
\sum_{1\le i<j\le M} e_i e_j f_{\mu,\ell}(z_i-z_j)\ge-\frac{a_0\mu M}{2}.
$$

**Proof.** Use the decomposition from the proof of Lemma 2.1 with zero screening in the first kernel. Put $g=h/a_0$, $\alpha=a_1/a_0$, and $\omega=\mu\ell$. For $y\ne0$ write $r=|y|$ and set

$$
F(y)=\frac{g(y)-1-\alpha r^2}{r(1+r^5)},\qquad B_\omega(y)=(1+r^5)e^{-\omega r},\qquad K(y)=\frac{1-e^{-\omega r}g(y)}{r}=\frac{1-e^{-\omega r}}{r}-\alpha r e^{-\omega r}-B_\omega(y)F(y).
$$

Extend $K$ continuously by $K(0)=\omega$. Use the Fourier convention $\widehat u(p)=\int_{\mathbb R^3}e^{-ip\cdot y}u(y)\,dy$, with the Coulomb transform understood as the zero-screening limit of the Yukawa transform. Write $S=\omega^2+|p|^2$. For $p\ne0$, the transform of the first term in the decomposition is $4\pi\omega^2/(|p|^2 S)\ge 4\pi\omega^2/S^2$. The transform of $r e^{-\omega r}$ is $8\pi(3\omega^2-|p|^2)/S^3$, so the absolute contribution of the second term is at most $24\pi|\alpha|/S^2$.

To control the remainder, evenness and Taylor's formula give $g(y)-1-\alpha r^2=O(r^4)$, with derivatives of order $j\le4$ bounded by a constant times $r^{4-j}$ near zero. Thus the second and fourth derivatives of $F$ are integrable near zero, where they are $O(r)$ and $O(r^{-1})$, respectively. They are also integrable at infinity, where $g=0$ and these derivatives are $O(r^{-6})$ and $O(r^{-8})$. The integrability of $\Delta F$ and $\Delta^2 F$ gives $|\widehat F(p)|\le A_h\min\{|p|^{-2},|p|^{-4}\}$ for some constant $A_h$, so $\widehat F$ is integrable. The transform of $e^{-\omega r}$ is $8\pi\omega/S^2$; applying $(-\partial_\omega)^5$ gives the transform of $r^5 e^{-\omega r}$, bounded by a constant times $\omega^{-4}/S^2$. In particular $|\widehat B_\omega(p)|\le A\omega/S^2$ for an absolute constant $A$ when $\omega\ge1$, and its integral in absolute value is bounded independently of $\omega$.

In the convolution of $\widehat F(q)$ with $\widehat B_\omega(p-q)$, for $|p|\le\omega$ use $|\widehat B_\omega(p-q)|\le A\omega^{-3}$ and the integrability of $\widehat F$. For $|p|>\omega$, split at $|q|=|p|/2$. On the inner region, $|p-q|\ge|p|/2$, so $|\widehat B_\omega(p-q)|\le16A\omega/S^2$. On the outer region use $|\widehat F(q)|\le16A_h|p|^{-4}$ and the uniform integral bound for $\widehat B_\omega$. This gives $|\widehat{B_\omega F}(p)|\le D_h\omega/S^2$ for some constant $D_h$ depending only on $h$. All three transformed terms are integrable in $p$, and their sum satisfies

$$
\widehat K(p)\ge\frac{4\pi\omega^2-24\pi|\alpha|-D_h\omega}{S^2}\qquad(p\ne0).
$$

The numerator is nonnegative for sufficiently large $\omega$. Since $f_{\mu,\ell}(z)=(a_0/\ell)K(z/\ell)$, its transform is the nonnegative integrable function $a_0\ell^2\widehat K(\ell p)$. Fourier inversion now gives the ordered-pair identity used in (2.20):

$$
\sum_{i,j=1}^M e_i e_j f_{\mu,\ell}(z_i-z_j)=\frac{1}{(2\pi)^3}\int_{\mathbb R^3}\widehat f_{\mu,\ell}(p)\left|\sum_{i=1}^M e_i e^{ip\cdot z_i}\right|^2\,dp\ge0.
$$

The diagonal is $M f_{\mu,\ell}(0)=a_0\mu M$, and the off-diagonal part is twice the stated pair sum.

## Sources

- J. G. Conlon, E. H. Lieb, and H.-T. Yau, “The $N^{7/5}$ law for charged bosons,” *Communications in Mathematical Physics* 116 (1988), 417–448, §II, pp. 424–426, (2.10), (2.16), and Lemma 2.1 and its proof, including (2.20), [doi:10.1007/BF01229202](https://doi.org/10.1007/BF01229202).

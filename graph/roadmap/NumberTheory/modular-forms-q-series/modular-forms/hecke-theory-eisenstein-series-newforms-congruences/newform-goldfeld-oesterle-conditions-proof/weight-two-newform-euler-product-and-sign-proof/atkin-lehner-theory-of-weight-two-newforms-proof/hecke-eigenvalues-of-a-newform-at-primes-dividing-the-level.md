# Hecke eigenvalues of a newform at primes dividing the level

Let $f=\sum a_nq^n$ be a normalized newform of weight $2$ and level $N$, and let $p$ be a prime dividing $N$. If $p^2\mid N$ then $a_p=0$. If $p\parallel N$ then $a_p\in\{1,-1\}$; if moreover $N$ is squarefree, $a_p=-w_p$, where $w_p\in\{\pm1\}$ is the eigenvalue of the Atkin–Lehner involution $W_p$ on $f$.

For every $N$, $a_p=0$ when $p^2\mid N$ and $a_p^2=1$ when $p\parallel N$ are the trivial-character case of Stein's Theorem 11.1.10(2)(b). For squarefree $N$, where every $p\mid N$ has $p\parallel N$, the sign is proved as follows. Let $\mathrm{Tr}:S_2(\Gamma_0(N))\to S_2(\Gamma_0(N/p))$ be the trace. Up to a positive constant it is the Petersson adjoint of the inclusion of $S_2(\Gamma_0(N/p))$, so $\mathrm{Tr}\,h=0$ for every new form $h$, in particular for $f$. The Atkin–Lehner involution $W_p$, the slash by a matrix $\begin{pmatrix}p\beta&1\\N\gamma&p\end{pmatrix}$ with $p^2\beta-N\gamma=p$, preserves the new space (steps 1 and 2 below), commutes with the $T_\ell$, $\ell\nmid N$, and squares to the identity, so $W_pf=w_pf$ with $w_p=\pm1$ by multiplicity one, as for the Fricke involution. The identity $\mathrm{Tr}\,h=h+p^{1-k/2}U_pW_ph$ in weight $k=2$ then gives $U_pW_pf=-f$, so $a_pw_p=-1$.

The old space is the sum, over the primes $q\mid N$, of $S_2(\Gamma_0(N/q))$ and of the forms $g(q\tau)$ with $g\in S_2(\Gamma_0(N/q))$.

1. $W_p$ maps old forms to old forms. For $q=p$, $W_p$ maps $g$ to a constant multiple of $g(p\tau)$ and $g(p\tau)$ to a constant multiple of $g$. For $q\ne p$, the matrix of $W_p$ and its conjugate $\begin{pmatrix}p\beta&q\\(N/q)\gamma&p\end{pmatrix}$ by $\mathrm{diag}(q,1)$ are Atkin–Lehner matrices at $p$ for the level $N/q$, so $W_p$ maps $S_2(\Gamma_0(N/q))$ into itself and $g(q\tau)$ to a constant multiple of $h(q\tau)$ with $h\in S_2(\Gamma_0(N/q))$. No source cited here states this step.
2. $W_p$ maps new forms to new forms. $W_p$ is an involution on $S_2(\Gamma_0(N))$ and is unitary for the Petersson product, hence self-adjoint, so by step 1 it preserves the orthogonal complement of the old space, the new space. No source cited here states this step.

## Depends on

- [Is Gamma0 Newform](../../../oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms
- [q-expansion coefficients](../../../../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md), for $a_p$
- [Atkin–Lehner matrices $W_Q$](../../../atkin-lehner-involutions/atkin-lehner-datum.md) and [Atkin–Lehner slash](../../../atkin-lehner-involutions/al-slash.md), for $W_p$

## Proof depends on

- [Weight-two newforms are $U_p$-eigenforms](newforms-are-u-p-and-fricke-eigenforms.md), for $U_pf=a_pf$
- [Multiplicity one for weight-two newforms](multiplicity-one-for-weight-two-newforms.md), for $W_pf=w_pf$
- [Old Submodule Gamma0](../../../oldforms-and-level-raising/old-submodule-gamma0.md) and [New Submodule Gamma0](../../../oldforms-and-level-raising/new-submodule-gamma0.md), for the old and new subspaces in steps 1 and 2
- [Level-raising map g ↦ g(dτ)](../../../oldforms-and-level-raising/rescale-lin.md), for the spanning set of the old subspace
- [Hecke operator $U_p$, $p \mid N$](../../../hecke-operators-on-q-expansions/hecke-operator/hecke-ulin.md), for $U_p$
- [Petersson inner product of cusp forms](../../../../petersson-inner-product-and-l-functions/petersson-inner-product/petersson.md), for the trace as an adjoint and the self-adjointness of $W_p$ in step 2

## Sources

- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, p. 96: the trivial-character case of Theorem 11.1.10(2)(b), which is printed for a character modulo $MN/q$ and reads, with trivial character, $a_q=0$ if $q^2\mid MN$ and $a_q^2=q^{k-2}$ if $q^2\nmid MN$; and Remark 11.1.7 (the new subspace as an intersection of kernels of trace maps), https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
- S. V. Deo and A. Medvedovsky, *Newforms mod p in squarefree level, with applications to Monsky's Hecke-stable filtration* (2022), §3.3.1, p. 6 (the statement $a_\ell(f)=-\varepsilon(f)\ell^{(k-2)/2}$); §4, equation (4.2), p. 8 (the trace identity); Proposition 6.3, pp. 11–12, https://par.nsf.gov/servlets/purl/10319126

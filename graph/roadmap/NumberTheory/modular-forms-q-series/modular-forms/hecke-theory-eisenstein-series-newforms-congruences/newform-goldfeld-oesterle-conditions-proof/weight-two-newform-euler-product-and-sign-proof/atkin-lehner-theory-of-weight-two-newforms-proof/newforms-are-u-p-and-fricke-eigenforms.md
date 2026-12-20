# Weight-two newforms are $U_p$-eigenforms

Let $f=\sum a_nq^n$ be a normalized newform of weight $2$ and level $N$. For every prime $p\mid N$, $U_pf=a_pf$; hence $f$ is a normalized eigenform of weight $2$ on $\Gamma_0(N)$, an eigenform of every $T_\ell$ ($\ell\nmid N$) and every $U_p$ ($p\mid N$) with $a_1=1$. That $f$ is also an eigenform of the Fricke involution is the [Fricke eigenvalue of a newform](../../../../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md).

For every $N$, this is the first clause of Stein's Theorem 11.1.10 ($f|U^N_q=a_qf$ for $q\mid N$), with trivial character and $k=2$. For squarefree $N$ it is proved as follows. Fix $p\mid N$, and let $W_p$ be the Atkin–Lehner involution at $p$, the slash by a matrix $\begin{pmatrix}p\beta&1\\N\gamma&p\end{pmatrix}$ with $p^2\beta-N\gamma=p$. The old space is the sum, over the primes $q\mid N$, of $S_2(\Gamma_0(N/q))$ and of the forms $g(q\tau)$ with $g\in S_2(\Gamma_0(N/q))$.

1. $W_p$ maps old forms to old forms. For $q=p$, $W_p$ maps $g$ to a constant multiple of $g(p\tau)$ and $g(p\tau)$ to a constant multiple of $g$. For $q\ne p$, the matrix of $W_p$ and its conjugate $\begin{pmatrix}p\beta&q\\(N/q)\gamma&p\end{pmatrix}$ by $\mathrm{diag}(q,1)$ are Atkin–Lehner matrices at $p$ for the level $N/q$, so $W_p$ maps $S_2(\Gamma_0(N/q))$ into itself and $g(q\tau)$ to a constant multiple of $h(q\tau)$ with $h\in S_2(\Gamma_0(N/q))$. No source cited here states this step.
2. $U_p$ maps old forms to old forms: for $g\in S_2(\Gamma_0(R))$ with $R\ne N$ and $dR\mid N$, $U_p(g(d\tau))=g(\tfrac dp\tau)$ if $p\mid d$; $U_p(g(d\tau))=(U_pg)(d\tau)$ if $p\nmid d$ and $p\mid R$; and $U_p(g(d\tau))=(T_pg)(d\tau)-p\,g(pd\tau)$ if $p\nmid dR$, using $pdR\mid N$. No source cited here states this step.
3. $U_p$ maps new forms to new forms. The Petersson adjoint of $U_p$ on $S_2(\Gamma_0(N))$ is $W_pU_pW_p^{-1}$, and $W_p$ is an involution; by steps 1 and 2 this adjoint preserves the old space, so $U_p$ preserves its orthogonal complement, the new space. No source cited here states this step.

The form $U_pf$ is then new, and since $U_p$ commutes with every $T_\ell$, $\ell\nmid N$, it satisfies $T_\ell(U_pf)=a_\ell\,U_pf$; multiplicity one gives $U_pf=a_1(U_pf)\,f$, and $a_1(U_pf)=a_p(f)$ by the action of $U_p$ on $q$-expansions. This is the argument of Corato's Corollary 3.7, given that $U_p$ preserves the new space.

## Depends on

- [Is Gamma0 Newform](../../../oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms
- [Hecke operator $U_p$, $p \mid N$](../../../hecke-operators-on-q-expansions/hecke-operator/hecke-ulin.md), for $U_p$
- [Normalized eigenform of weight 2 on Γ0(N)](../../../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md), for the conclusion

## Proof depends on

- [Multiplicity one for weight-two newforms](multiplicity-one-for-weight-two-newforms.md), for "a new $T_\ell$-eigenvector with the eigenvalues of $f$ is a multiple of $f$"
- [Old Submodule Gamma0](../../../oldforms-and-level-raising/old-submodule-gamma0.md) and [New Submodule Gamma0](../../../oldforms-and-level-raising/new-submodule-gamma0.md), for the old and new subspaces in steps 1–3
- [Level-raising map g ↦ g(dτ)](../../../oldforms-and-level-raising/rescale-lin.md), for the spanning set of the old subspace
- [Atkin–Lehner matrices $W_Q$](../../../atkin-lehner-involutions/atkin-lehner-datum.md) and [Atkin–Lehner slash](../../../atkin-lehner-involutions/al-slash.md), for $W_p$ and the matrix identities of step 1
- [Petersson inner product of cusp forms](../../../../petersson-inner-product-and-l-functions/petersson-inner-product/petersson.md), for the adjoint and the orthogonal complement in step 3
- [Hecke operator $T_p$ on cusp forms of level $N$](../../../hecke-operators-on-q-expansions/hecke-operator/hecke-tlin.md), for $T_pg$ in step 2
- [$T_p$ and $U_q$ commute](../../../hecke-algebras-and-deformation-rings/the-hecke-algebra-of-cusp-forms-on-n/hecke-tlin-hecke-ulin-comm.md), for $T_\ell U_p=U_pT_\ell$
- [Hecke operator $U_p$, $p \mid N$](../../../hecke-operators-on-q-expansions/hecke-operator/hecke-ulin.md), for $a_1(U_pf)=a_p(f)$

## Sources

- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, Theorem 11.1.10(1), p. 96 (the statement, for every level), https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
- M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Corollary 3.7 and its proof, p. 4 (the argument, for $\Gamma_1(N)$), https://murilocorato.github.io/pdfs/Junior_Seminar_Paper.pdf

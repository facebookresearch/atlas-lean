# Interpersonal comparability invariance classes

Let $N=\{1,\dots,n\}$ and let $F$ be a social welfare functional on a domain $\mathcal{D}$ of utility profiles $u\colon X\to\mathbb{R}^N$, with social orderings $R_u=F(u)$. For $u\in\mathcal{D}$ write $u_i(X)=\{u_i(x) : x\in X\}$ for the range of individual $i$'s utility and $u(X,N)=\{u_i(x) : x\in X,\ i\in N\}$ for the range of the whole profile. The social welfare functional satisfies invariance under:

- *ordinal non-comparability* (ONC) if $R_u=R_v$ for all $u,v\in\mathcal{D}$ such that, for every $i\in N$, there is a strictly increasing function $\varphi_i\colon u_i(X)\to\mathbb{R}$ with $v_i(x)=\varphi_i(u_i(x))$ for all $x\in X$;
- *ordinal level comparability* (OLC) if $R_u=R_v$ for all $u,v\in\mathcal{D}$ such that there is a strictly increasing function $\varphi\colon u(X,N)\to\mathbb{R}$ with $v_i(x)=\varphi(u_i(x))$ for all $x\in X$ and $i\in N$.

In both clauses the transformations need only be defined on the attained utility values, not on all of $\mathbb{R}$.

For the remaining classes, let $\Phi$ be a set of $n$-tuples $\varphi=(\varphi_1,\dots,\varphi_n)$ of strictly increasing functions $\mathbb{R}\to\mathbb{R}$, acting on utility profiles by $(\varphi\circ u)_i=\varphi_i\circ u_i$. The social welfare functional is *$\Phi$-invariant* if $R_{\varphi\circ u}=R_u$ for every $u\in\mathcal{D}$ and every $\varphi\in\Phi$ with $\varphi\circ u\in\mathcal{D}$. It satisfies invariance under:

- *cardinal non-comparability* (CNC) if it is $\Phi$-invariant for $\Phi$ the set of $n$-tuples with $\varphi_i(t)=a_i+b_i t$, $a_i\in\mathbb{R}$ and $b_i>0$;
- *cardinal unit comparability* (CUC) if it is $\Phi$-invariant for $\Phi$ the set of $n$-tuples with $\varphi_i(t)=a_i+b t$, $a_i\in\mathbb{R}$ and a common $b>0$;
- *cardinal full comparability* (CFC) if it is $\Phi$-invariant for $\Phi$ the set of $n$-tuples with $\varphi_i(t)=a+b t$, a common $a\in\mathbb{R}$ and a common $b>0$;
- *common changes of origin* if it is $\Phi$-invariant for $\Phi$ the set of $n$-tuples with $\varphi_i(t)=a+t$ and a common $a\in\mathbb{R}$.

Each of CUC and CFC contains the common changes of origin, so invariance under CUC or CFC implies invariance under common changes of origin.

## Depends on

- [Social welfare functional](social-welfare-functional.md)

## Sources

- [Claude d'Aspremont and Louis Gevers, *Social welfare functionals and interpersonal comparability*, in K. J. Arrow, A. K. Sen and K. Suzumura (eds.), *Handbook of Social Choice and Welfare* 1, Elsevier, 2002, Chapter 10](https://www.di.ens.fr/~aspremon/Claude/PDFs/dAsp02a.pdf), Section 3.2.1: $\mathrm{Inv}(\phi_i(U_i))$, with each $\phi_i$ defined on the image set $U_i(X)$, and $\mathrm{Inv}(\phi(U_i))$, with $\phi$ defined on the range $U(X,N)$ of the whole profile; Section 3.2: $\mathrm{Inv}(a_i+b_iU_i)$, $\mathrm{Inv}(a_i+bU_i)$, $\mathrm{Inv}(a+bU_i)$ and $\mathrm{Inv}(a+U_i)$ (invariance with respect to common changes of origin).
- Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective Choice*, *The Review of Economic Studies* 44(2):199–209, 1977, [doi:10.2307/2297061](https://doi.org/10.2307/2297061) (not read; unverified).
- Kevin W. S. Roberts, *Interpersonal Comparability and Social Choice Theory*, *The Review of Economic Studies* 47(2):421–439, 1980, [doi:10.2307/2297002](https://doi.org/10.2307/2297002), which sets out these comparability conditions (not read; unverified).

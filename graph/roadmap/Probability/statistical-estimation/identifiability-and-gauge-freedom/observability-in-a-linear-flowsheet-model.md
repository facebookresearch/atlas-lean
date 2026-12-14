# Observability in a linear flowsheet model

Let $A:V\to B$ and $H:V\to R$ be real linear maps giving the balances and meter readings, and put $Mx=(Ax,Hx)$. Suppose $Mx_0=d$. The set of all solutions is $x_0+\ker M$. For a real linear functional $\ell$ on $V$, every solution $x$ has $\ell(x)=\ell(x_0)$ if and only if $\ker M\subseteq\ker\ell$. The solution set here is the whole affine fibre, with no nonnegativity constraint.

## Sources

- For background on matrix kernels: J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6 (version 6.11), Appendix A.4.2, the kernel of a matrix, <https://www.jirka.org/diffyqs/>.

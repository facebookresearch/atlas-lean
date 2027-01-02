# Hough-Krishnapur-Peres-Virag: counts of determinantal processes are sums of independent Bernoullis

Under the spectral diagonal hypothesis below, the number of points of a determinantal process in a relatively compact Borel set is distributed as a sum of independent Bernoulli variables with parameters given by the eigenvalues of the restricted kernel.

**Theorem (Hough–Krishnapur–Peres–Virág).** Let $E$ be a locally compact Polish space with a Radon measure $\mu$, and let $\mathcal X$ be a determinantal point process on $E$ whose kernel $K$ defines a self-adjoint, locally trace-class integral operator $\mathcal K$ on $L^2(\mu)$ with $0\le\mathcal K\le I$. For a relatively compact Borel set $D\subseteq E$ the compression $\mathcal K_D$ of $\mathcal K$ to $L^2(D,\mu)$ is trace class; let $\lambda_1,\lambda_2,\dots\in[0,1]$ be its eigenvalues and $\phi_1,\phi_2,\dots$ corresponding orthonormal eigenfunctions. Suppose that $K$ is the spectral version of the kernel also on the diagonal: $K(x,x)=\sum_k\lambda_k|\phi_k(x)|^2$ for $\mu$-almost every $x\in D$. Then

$$\mathcal X(D)\overset{d}{=}\sum_{k}\xi_k,$$

where the $\xi_k$ are independent Bernoulli variables with $\Pr(\xi_k=1)=\lambda_k$, and the restriction of $\mathcal X$ to $D$ is a mixture of determinantal processes with projection kernels onto spans of eigenfunctions of $\mathcal K_D$. If $\mathcal K$ itself is trace class and $K$ is the spectral version on $E$, the same holds with $D=E$: $\mathcal X$ is a mixture of determinantal projection processes and $\mathcal X(E)$ has the law of a sum of independent Bernoulli variables with the eigenvalues of $\mathcal K$ as parameters; in particular, if $\mathcal K$ is a projection of finite rank $n$, then $\mathcal X(E)=n$ almost surely.

## Expansion


Restrict the process to $D$ and use the spectral decomposition of the trace-class compression. The projection-density lemma constructs the conditional process for any nonempty finite set of selected eigenfunctions, and the Bernoulli-averaging lemma computes the mixture's joint intensities for a finite spectrum. For a countable spectrum, use trace summability to show that only finitely many eigenfunctions are selected almost surely, justify passage from finite truncations to the full determinant, and show that the matching joint intensities determine the law. The rank of the chosen projection gives the conditional total count. The same argument applies on all of $E$ when $\mathcal K$ is trace class and $K$ is its spectral version, with equality on the diagonal $\mu$-almost everywhere. Trace class alone is not enough: on $[0,1]$ with Lebesgue measure, $K(x,y)=\mathbf 1\{x=y\}$ defines the zero operator, but its determinants are the intensities of a Poisson process of rate one, not of the empty process.

## Depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)

## Proof depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)
- [Fredholm determinant formula for gap probabilities of determinantal point processes](../determinantal-spectral-processes/fredholm-determinant-gap-probability.md)
- [Determinant density for a finite-rank determinantal projection](finite-rank-determinantal-projection-density.md)
- [Bernoulli averaging of finite-rank determinantal intensities](bernoulli-averaging-determinantal-intensities.md)

## Sources

- J. B. Hough, M. Krishnapur, Y. Peres and B. Virag, Determinantal processes and independence, Probability Surveys 3 (2006), 206-229, Theorem 7, <https://doi.org/10.1214/154957806000000078>.

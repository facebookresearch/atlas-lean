# Hough-Krishnapur-Peres-Virag: counts of determinantal processes are sums of independent Bernoullis

The number of points of a determinantal process in a set is distributed as a sum of independent Bernoulli variables with parameters given by the eigenvalues of the restricted kernel.

**Theorem (Hough–Krishnapur–Peres–Virág).** Let $E$ be a locally compact Polish space with a Radon measure $\mu$, and let $\mathcal X$ be a determinantal point process on $E$ whose kernel $K$ defines a self-adjoint, locally trace-class integral operator $\mathcal K$ on $L^2(\mu)$ with $0\le\mathcal K\le I$. For a relatively compact Borel set $D\subseteq E$ the compression $\mathcal K_D$ of $\mathcal K$ to $L^2(D,\mu)$ is trace class; let $\lambda_1,\lambda_2,\dots\in[0,1]$ be its eigenvalues. Then

$$\mathcal X(D)\overset{d}{=}\sum_{k}\xi_k,$$

where the $\xi_k$ are independent Bernoulli variables with $\Pr(\xi_k=1)=\lambda_k$, and the restriction of $\mathcal X$ to $D$ is a mixture of determinantal processes with projection kernels onto spans of eigenfunctions of $\mathcal K_D$. If $\mathcal K$ itself is trace class, the same holds with $D=E$: $\mathcal X$ is a mixture of determinantal projection processes and $\mathcal X(E)$ has the law of a sum of independent Bernoulli variables with the eigenvalues of $\mathcal K$ as parameters; in particular, if $\mathcal K$ is a projection of finite rank $n$, then $\mathcal X(E)=n$ almost surely.

## Expansion

Note that the restriction of a determinantal process to D is determinantal with kernel the compression, which is trace class because the operator is locally trace class. Write the spectral decomposition of the compression and show that the process with kernel sum of lambda_k phi_k phi_k-bar equals in law the process obtained by first selecting each index k independently with probability lambda_k and then taking the projection determinantal process on the selected eigenfunctions. A projection process of finite rank has exactly that many points, which gives the Bernoulli-sum law of the count; apply the same argument on all of E when the full operator is trace class.

## Depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)

## Proof depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)
- [Fredholm determinant formula for gap probabilities of determinantal point processes](../determinantal-spectral-processes/fredholm-determinant-gap-probability.md)

## Sources

- J. B. Hough, M. Krishnapur, Y. Peres and B. Virag, Determinantal processes and independence, Probability Surveys 3 (2006), 206-229, Theorem 7, <https://doi.org/10.1214/154957806000000078>.

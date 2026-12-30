# Gaussian limit off the Perron direction at urn split times

Let $Z(t)=(X(t),N(t))$ be the [urn branching process with a split counter](urn-branching-process.md), and let $\tau_n$ be the time of split number $n$. Suppose the [urn](generalized-polya-urn.md) has $d\ge 2$ colours and irreducible mean addition matrix $A$ with Perron root $\lambda_1>0$. Order the complex eigenvalues of $A$ with multiplicity by decreasing real part, starting with $\lambda_1,\lambda_2$. Assume $\operatorname{Re}\lambda_2<\lambda_1/2$.

Take positive columns $v,u$ with $v^{\mathsf T}A=\lambda_1v^{\mathsf T}$, $Au=\lambda_1u$, $\sum_i v_i=1$ and $u^{\mathsf T}v=1$. For the augmented population put

$$
w=\begin{pmatrix}v\\ \lambda_1^{-1}\end{pmatrix},\qquad
r=\begin{pmatrix}u\\ 0\end{pmatrix},\qquad
P=I_{d+1}-wr^{\mathsf T},
$$

where $I_{d+1}$ is the identity matrix. Then $n^{-1/2}PZ(\tau_n)$ converges in distribution as $n\to\infty$ to a centered Gaussian vector in $\mathbb R^{d+1}$, allowing a singular covariance.

## Depends on

- [Generalized Pólya urn with random additions](generalized-polya-urn.md)
- [Urn branching process with a split counter](urn-branching-process.md)

## Proof depends on

- [Matrix exponential martingale for the counted urn population](urn-branching-martingale.md)
- [Perron growth of the urn population and its split count](urn-perron-growth.md)
- [Logarithmic asymptotics of urn split times](urn-split-time-asymptotics.md)
- [Doob's maximal inequality for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/doob-l2-maximal-inequality-right-continuous.md)

## Expansion

Separate the quadratic variation estimates from the functional martingale limit theorem. Establish the joint limit of the small-eigenvalue projection and the Perron growth factor before evaluating the limiting process at the random time shift.

## Sources

- S. Janson, [*Functional limit theorems for multitype branching processes and generalized Pólya urns*](https://www2.math.uu.se/~svantejs/papers/sj154_2.pdf), Stochastic Processes and their Applications 110 (2004), 177–245, author's revision of 11 November 2003, §2, (2.2)–(2.7), Theorem 3.15(i) and (3.11), pp. 15–16, and §11, pp. 59–62 (projection in the proof of Corollary 3.16, split counter in (11.7) and spectral condition in the proof of Theorem 3.22). For the functional limit step see Theorem 3.1(i), pp. 9–10, Proposition 9.1 and (9.30)–(9.43), pp. 40–41 and 47–49.

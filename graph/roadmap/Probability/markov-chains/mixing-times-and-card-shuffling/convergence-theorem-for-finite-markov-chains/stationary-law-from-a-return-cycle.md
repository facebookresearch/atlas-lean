# Stationary law from a return cycle

Let $P$ be a stochastic matrix of a finite irreducible Markov chain on a nonempty state set $S$. Fix $y\in S$, start the chain at $y$, and let $R_y=\inf\{n\geq 1:X_n=y\}$. Define

$$v_y(z)=\mathbb E_y\sum_{k=0}^{R_y-1}\mathbf 1_{\{X_k=z\}}\qquad (z\in S).$$

Then $v_yP=v_y$, $v_y(y)=1$, and $\sum_{z\in S}v_y(z)=\mathbb E_y R_y<\infty$. In particular there is a unique stationary probability vector $\pi$ and $\pi(z)>0$ for every $z$. It is $v_y/\mathbb E_yR_y$ for every choice of $y$, so in particular $\pi(y)=1/\mathbb E_yR_y$. These conclusions do not require aperiodicity.

## Depends on

- [Finite-state Markov chain with a given transition matrix](../../stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Geometric return tail for a finite irreducible Markov chain](geometric-return-tail-for-a-finite-irreducible-markov-chain.md)
- [Irreducible stochastic matrix](../../stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Stationary vector](../../stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

- [Harmonic vectors of a finite irreducible stochastic matrix are constant](exists-const-of-mul-vec-eq-self.md)
- [Time reversal with full support](../../stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/time-reversal-of-a-stationary-finite-markov-chai/time-reversal-of-vec-mul-eq-self-of-pos.md)

## Proof

The return time is almost surely finite and integrable by the geometric bound. Since $X_0=y$ and there is no other visit to $y$ before $R_y$, $v_y(y)=1$. Summing over $z$ counts the $R_y$ instants from $0$ through $R_y-1$, yielding the total mass.

For each $z$, use that $\{k<R_y\}$ belongs to the past at time $k$ and condition on that past. Summing the one-step identities gives

$$\sum_x v_y(x)P(x,z)=\mathbb E_y\sum_{k=0}^{R_y-1}\mathbf 1_{\{X_{k+1}=z\}}=v_y(z).$$

The last equality cancels the two endpoint contributions since $X_0=X_{R_y}=y$. The sums of the nonnegative counts can be interchanged with expectation, and both expected counts are finite. Thus the normalized $v_y$ is stationary.

Any stationary probability vector $\pi$ is positive at some state $x$. For any $z$, choose $j$ with $P^j(x,z)>0$; the identity $\pi P^j=\pi$ gives $\pi(z)\geq\pi(x)P^j(x,z)>0$. To prove uniqueness, if $\eta P=\eta$ too, let $R(z,x)=\pi(x)P(x,z)/\pi(z)$. This is stochastic by stationarity of $\pi$, and irreducible because reversing a positive-probability path gives a positive-probability path for $R$. The vector $g(z)=\eta(z)/\pi(z)$ is harmonic for $R$ by stationarity of $\eta$. It is therefore constant, and normalization forces the constant to be $1$. This identifies every normalized cycle vector with the same $\pi$.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, second edition, AMS (2017), [Proposition 1.14, Lemma 1.16 and Corollary 1.17](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf), for the cycle construction, harmonic maximum principle and uniqueness.
- R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press (2019), [Theorem 5.5.11](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), for the reciprocal mean return identity.

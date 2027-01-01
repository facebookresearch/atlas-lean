# Feddersen-Pesendorfer unanimity convicts the innocent

Under strategic voting, a unanimous verdict rule convicts innocent defendants with probability bounded away from zero as juries grow, whereas rules requiring a fixed fraction short of unanimity drive both errors to zero.

**Setting.** A jury of $n$ members decides between conviction and acquittal. The defendant is guilty ($G$) or innocent ($I$) with prior probability $\tfrac12$ each. Each juror observes, independently given the state, a signal $g$ or $i$ with $P(g\mid G)=P(i\mid I)=p\in(\tfrac12,1)$. All jurors share the preference to convict exactly when the posterior probability of guilt is at least a threshold $q\in(0,1)$ (reasonable doubt). The conclusion on unanimity also assumes $q>1-p$: for $q\le1-p$ the signal $i$ alone already leaves the posterior at or above $q$, and the equilibrium does not have the stated form. The defendant is convicted when at least $k_n$ jurors vote to convict. A symmetric strategy is responsive if the vote depends on the signal with positive probability.

**Theorem (Feddersen and Pesendorfer 1998).**

- Unanimity ($k_n=n$), for $q>1-p$: for all large $n$ a responsive symmetric Bayesian Nash equilibrium exists, and along such equilibria

    $$
    \liminf_{n\to\infty} P(\text{convict}\mid I)>0,\qquad \liminf_{n\to\infty} P(\text{acquit}\mid G)>0.
    $$

- Fixed fractions, for every $q\in(0,1)$: if $k_n=\lceil\alpha n\rceil$ with $\alpha\in(0,1)$ fixed, then in responsive symmetric equilibria both $P(\text{convict}\mid I)$ and $P(\text{acquit}\mid G)$ tend to $0$.

**Conventions.** At a posterior equal to the threshold $q$ jurors are indifferent. Under unanimity, in these responsive equilibria for large $n$, jurors with signal $g$ vote to convict while jurors with signal $i$ randomize, because a vote matters only when all others vote to convict, which is strong evidence of guilt.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Write the pivotal event for each rule and the posterior of guilt given that event and one's own signal.
- Let $s$ and $t$ be the probabilities that a juror votes to convict given $G$ and given $I$. For unanimity, solve the indifference condition $(s/t)^{n-1}=\frac{q}{1-q}\cdot\frac{p}{1-p}$ of the $i$-signal jurors for their conviction probability and compute the limiting error probabilities. The right side exceeds $1$ exactly when $q>1-p$, which is where this restriction comes from.
- For a fixed fraction $\alpha<1$, use each juror's comparison given the pivotal event to show that equilibrium vote shares in the two states converge to distinct limits on opposite sides of $\alpha$, and apply the law of large numbers. In a responsive equilibrium jurors with signal $g$ vote to convict more often than jurors with signal $i$, and either jurors with $i$ never do so or jurors with $g$ always do. The pivotal log likelihood ratio $(k_n-1)\log\frac st+(n-k_n)\log\frac{1-s}{1-t}$ lies between two bounds that depend only on $p$ and $q$, one for each signal. So $\alpha\log\frac st+(1-\alpha)\log\frac{1-s}{1-t}$ tends to $0$. In the first case $s/t=p/(1-p)$, which excludes that $s$ and $t$ both tend to $0$ along a subsequence; in the second $(1-s)/(1-t)=(1-p)/p$, which excludes that both tend to $1$. Hence at every limit point $0<t<s<1$ and $\alpha\log\frac st+(1-\alpha)\log\frac{1-s}{1-t}=0$, and this gives $t<\alpha<s$, because $\alpha\log x+(1-\alpha)\log(1-x)$ is strictly concave with its maximum at $x=\alpha$. By compactness $s$ and $t$ stay a fixed distance away from $\alpha$ for large $n$, so both errors vanish.

## Sources

- Feddersen, T., Pesendorfer, W. (1998). [Convicting the Innocent: The Inferiority of Unanimous Jury Verdicts under Strategic Voting](https://doi.org/10.2307/2585926). American Political Science Review 92, 23-35.

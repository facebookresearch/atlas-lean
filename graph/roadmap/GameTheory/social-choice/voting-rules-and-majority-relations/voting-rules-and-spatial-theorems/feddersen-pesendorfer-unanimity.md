# Feddersen-Pesendorfer unanimity convicts the innocent

Under strategic voting, a unanimous verdict rule convicts innocent defendants with probability bounded away from zero as juries grow, whereas rules requiring a fixed fraction short of unanimity drive both errors to zero.

**Setting.** A jury of $n$ members decides between conviction and acquittal. The defendant is guilty ($G$) or innocent ($I$) with prior probability $\tfrac12$ each. Each juror observes, independently given the state, a signal $g$ or $i$ with $P(g\mid G)=P(i\mid I)=p\in(\tfrac12,1)$. All jurors share the preference to convict exactly when the posterior probability of guilt is at least a threshold $q\in(0,1)$ (reasonable doubt). The defendant is convicted when at least $k_n$ jurors vote to convict. A symmetric strategy is responsive if the vote depends on the signal with positive probability.

**Theorem (Feddersen and Pesendorfer 1998).**

- Unanimity ($k_n=n$): for all large $n$ a responsive symmetric Bayesian Nash equilibrium exists, and along such equilibria

    $$
    \liminf_{n\to\infty} P(\text{convict}\mid I)>0,\qquad \liminf_{n\to\infty} P(\text{acquit}\mid G)>0.
    $$

- Fixed fractions: if $k_n=\lceil\alpha n\rceil$ with $\alpha\in(0,1)$ fixed, then in responsive symmetric equilibria both $P(\text{convict}\mid I)$ and $P(\text{acquit}\mid G)$ tend to $0$.

**Conventions.** Under unanimity, jurors with signal $g$ vote to convict while jurors with signal $i$ randomize, because a vote matters only when all others vote to convict, which is strong evidence of guilt.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Write the pivotal event for each rule and the posterior of guilt given that event and one's own signal.
- For unanimity, solve the indifference condition for the conviction probability of $i$-signal jurors and compute the limiting error probabilities.
- For a fixed fraction $\alpha<1$, show that equilibrium vote shares in the two states converge to distinct limits on opposite sides of $\alpha$, and apply the law of large numbers.

## Sources

- Feddersen, T., Pesendorfer, W. (1998). [Convicting the Innocent: The Inferiority of Unanimous Jury Verdicts under Strategic Voting](https://doi.org/10.2307/2585926). American Political Science Review 92, 23-35.

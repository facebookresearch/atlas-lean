# The normalized Brownian bridge is a martingale with unbounded second moments

Let $W$ be standard real Brownian motion with measurable coordinates, and put $Y_t=W_t-tW_1$.
For $0\le t<1$, $M_t=Y_t/(1-t)$ is a martingale in the natural filtration of $Y$. Its law is
$N(0,t/(1-t))$ and $E[M_t^2]=t/(1-t)$, so it is not bounded in $L^2$.

## Sources

- Durrett, *Probability: Theory and Examples*, 5th ed., [§8.4, Exercise 8.4.4, p. 416](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=424), which asks for the martingale property and lack of a uniform $L^2$ bound. The marginal law and exact second moment are made explicit here.

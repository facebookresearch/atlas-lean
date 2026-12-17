# Harmonic and superharmonic tests for a Markov chain

Let $(X_n)$ be a Markov chain
with transition kernel $K$ relative to a filtration $(\mathcal F_n)$ on a probability space.
For a bounded measurable real function $f$ on the state space, put
$Kf(x)=\int f(y)\,K(x,dy)$. If $Kf=f$ at every state, then $(f(X_n))$ is a martingale;
if $Kf\le f$ at every state, then $(f(X_n))$ is a supermartingale. Both conclusions use
$(\mathcal F_n)$.

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed., [Theorem 5.2.3, p. 275](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=283) (the Markov property), and [Exercise 5.3.7, p. 287](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=295), which identifies superharmonic functions on a countable state space with supermartingales $f(X_n)$; the source does not state the harmonic case or the general state space.

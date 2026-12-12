# Martin boundary representation of positive harmonic functions

Every positive harmonic function of an irreducible transient chain on a countable state space is an integral of Martin kernels over the minimal Martin boundary, and the chain converges to a random boundary point.

**Theorem (Martin boundary).** Let $X$ be a countable set and $P$ an irreducible transient stochastic matrix on $X$, with Green function $G(x,y)=\sum_{n\ge0}P^n(x,y)$, which is finite and positive. Fix a reference state $o\in X$ and define the Martin kernel $K(x,y)=G(x,y)/G(o,y)$. Let $\widehat X$ be the Martin compactification, the smallest compactification of the discrete space $X$ to which every function $y\mapsto K(x,y)$ extends continuously, and let $\mathcal M=\widehat X\setminus X$ be the Martin boundary, with minimal part $\mathcal M_{\min}$. Then:

1. for every function $h:X\to(0,\infty)$ with $Ph=h$ there is a unique finite Borel measure $\nu_h$ on $\widehat X$ carried by $\mathcal M_{\min}$ such that $h(x)=\int K(x,\xi)\,\nu_h(d\xi)$ for all $x\in X$;
2. for every starting state, the chain $X_n$ converges almost surely in $\widehat X$ to a random limit $X_\infty\in\mathcal M_{\min}$, whose law under $\mathbb P_o$ is $\nu_{\mathbf 1}$.

## Expansion

Define the Green function, the Martin kernel and the compactification as a closure in a space of functions. Prove that every excessive function is a mixture of kernels by approximation with finitely supported charges and compactness of probability measures on the compactification. Identify minimal harmonic functions with extreme points and prove uniqueness of the representing measure on the minimal boundary. Obtain boundary convergence from Doob's convergence theorem for Martin kernels along the $h$-transformed chain. Martingale convergence of $K(X_n,y)$ alone does not give it: even for $h=1$ the kernel is not harmonic at its pole, since $PK(\cdot,y)(x)=K(x,y)-\mathbf 1\{x=y\}/G(o,y)$.

## Depends on

- [Strong Markov property for everywhere-finite stopping times](../../markov-chains/markov-and-strong-markov-properties/strong-markov-chain.md)

## Proof depends on

- [Strong Markov property for everywhere-finite stopping times](../../markov-chains/markov-and-strong-markov-properties/strong-markov-chain.md)
- [Martingale almost-sure convergence theorem](../../martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md)

## Sources

- W. Woess, Denumerable Markov Chains: Generating Functions, Boundary Theory, Random Walks on Trees, European Mathematical Society (2009), Chapter 7, <https://doi.org/10.4171/071>.
- J. L. Doob, Discrete potential theory and boundaries, Journal of Mathematics and Mechanics 8 (1959), 433-458, <https://doi.org/10.1512/iumj.1959.8.58032>.

# Sharp imbalance bounds for a balancing coin

Assign one of two labels $A,B$ at each step. Let $N_A(n)$ count the assignments to $A$ in the
first $n$ steps and let $D_n=2N_A(n)-n$, so $D_0=0$. Fix $1/2<p<1$ and a tie probability
$t\in[0,1]$. Set $q=1-p$ and $r=q/p$. Given the entire assignment history through step $n$,
let the conditional probability of $A$ at step $n+1$ be

$$
a(D_n),\qquad a(d)=\begin{cases}p&d<0,\\ t&d=0,\\ q&d>0.\end{cases}
$$

Both the signed imbalance $D_n$ and its absolute value $X_n=|D_n|$ are Markov chains with
respect to the assignment history. The signed chain moves from $d$ to $d+1$ with probability
$a(d)$ and to $d-1$ otherwise. The absolute imbalance moves from zero to one with certainty,
and from any $k\ge 1$ to $k-1$ with probability $p$ or to $k+1$ with probability $q$. Its
transition probabilities do not depend on $t$.

For every integer $k\ge 1$ the sharp uniform tail bound is

$$
\sup_{n\ge 0}\mathbb P(X_n\ge k)=r^{k-1}.
$$

The tail probability is nondecreasing along each parity of $n$. Its limit is $r^{k-1}$ when
$n$ has the same parity as $k$, and $r^k$ when the parities differ. In particular,

$$
D_n=O_P(1),\qquad \frac{N_A(n)}{n}-\frac12=O_P(n^{-1})\quad(n\ge 1).
$$

Here $Y_n=O_P(b_n)$ for $b_n>0$ means the laws of $Y_n/b_n$ are tight: for each $\varepsilon>0$
some finite $M$ satisfies $\mathbb P(|Y_n|>Mb_n)\le\varepsilon$ for every $n$ in the sequence.

## Expansion

Isolate the conditional transition law after taking the absolute value, and the monotonicity of
the tail probabilities under a two-step time shift, including the threshold $k=1$. Identify the
two limiting tails and translate the uniform bound into a bound for the allocation proportion.

## Depends on

- [Markov chain with respect to a filtration](../../../markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [Tightness on the real line](../../../convergence-of-measures/tightness-of-probability-measures/is-tight-family-real.md)

## Proof depends on

- [Parity laws of a reflected biased walk](parity-laws-of-a-reflected-biased-walk.md)
- [Chapman–Kolmogorov equations, forward form](../../../markov-chains/chapman-kolmogorov-equations/map-eq-bind-pow.md)

## Sources

- R. Durrett, [*Probability: Theory and Examples*](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), 5th ed., Cambridge University Press (2019), version 5 of January 11, 2019, §5.1, p. 269, for the Markov property and transition probability convention. The result for the allocation rule above is derived here.

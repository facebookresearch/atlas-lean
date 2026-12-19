# The initial-state capacity gap of a binary switching channel

**Lemma (Boche, Schaefer and Poor, proof of Theorem 19).** Consider a finite-state channel with input, output and state alphabets all equal to $\{0,1\}$. Given the current input $x$ and previous state $s$, the current output $y$ and next state $s'$ are conditionally independent, with joint law

$$
p(y,s'\mid x,s)=p(y\mid x,s)\,q(s'\mid s).
$$

In state $0$, the output equals $x$. In state $1$, the output equals $1-x$ with probability $\epsilon$ and equals $x$ otherwise. The next state equals $1-s$ with probability $\lambda$ and equals $s$ otherwise. Assume $0<\epsilon<1/2$ and $0\le\lambda\le 1/2$, with both parameters computable: for each parameter an algorithm, given a positive integer $k$, returns a rational with absolute error less than $2^{-k}$.

Write $C_\lambda(s)$ for the capacity in bits when the initial state is $s$. Then

$$
|C_\lambda(0)-C_\lambda(1)|=\begin{cases}
H_2(\epsilon), & \lambda=0,\\
0, & 0<\lambda\le 1/2,
\end{cases}
$$

where $H_2(\epsilon)$ is the binary entropy in bits at crossover probability $\epsilon$.

At $\lambda=0$, the two initial states give a noiseless binary channel and a binary symmetric channel, with capacities $1$ and $1-H_2(\epsilon)$, respectively. At $\lambda>0$, the finite-state channel is indecomposable, so the initial state does not affect capacity.

## Depends on

- [Finite-state channels and their capacity](finite-state-channels.md)

## Sources

- H. Boche, R. F. Schaefer and H. V. Poor, “Shannon meets Turing: non-computability and non-approximability of the finite state channel capacity,” Communications in Information and Systems 20 (2020), no. 2, 81–116, https://doi.org/10.4310/CIS.2020.v20.n2.a1; arXiv:2008.13270v2, §2.1, (2), pp. 4–5; §3.1, (4), p. 13; §3.3, Definition 16 and (10a)–(10b), pp. 15–16; and §4.1, proof of Theorem 19, pp. 18–19, especially (11)–(13) and the definition of $q_\lambda$.

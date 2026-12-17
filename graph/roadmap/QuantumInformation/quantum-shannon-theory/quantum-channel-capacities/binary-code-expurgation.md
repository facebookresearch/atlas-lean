# Expurgation of half the messages in a binary code

Let $m\ge 1$ be an integer and let $B=\{0,1\}^{m+1}$. For each sent message $b\in B$, let $p(c\mid b)$, indexed by $c\in B$, be nonnegative probabilities summing to one for the decoder output $c$. Set $e_b=1-p(b\mid b)$. Suppose $0<\delta<1$ and

$$
2^{-(m+1)}\sum_{b\in B}e_b<\frac{\delta}{2}.
$$

Then there is a subset $G\subseteq B$ of size $2^m$ with $e_b<\delta$ for every $b\in G$. For any fixed $g_0\in G$, define the new decoder probabilities for $b,c\in G$ by

$$
p'(c\mid b)=\begin{cases}
p(g_0\mid b)+\displaystyle\sum_{d\in B\setminus G}p(d\mid b),&c=g_0,\\
p(c\mid b),&c\ne g_0.
\end{cases}
$$

For each $b\in G$ these probabilities sum to one over $c\in G$, and the maximal decoding error satisfies $\max_{b\in G}(1-p'(b\mid b))<\delta$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Watrous, The Theory of Quantum Information, Cambridge University Press, 2018 (author pre-publication copy), Section 8.1.2, proof of Theorem 8.26, equations (8.125)–(8.128), p. 490. https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf

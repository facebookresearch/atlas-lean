# Effective zero descent for the sparse Skolem set

**Lemma (Luca, Ouaknine and Worrell, Section III-B, Proposition 9).** Let $u=(u(t))_{t\ge 0}$ be an integer sequence whose least-order linear recurrence has order $k\ge 1$ and is given by

$$
u(t+k)=a_1u(t+k-1)+\cdots+a_ku(t)\qquad(t\ge 0),
$$

where the coefficients $a_1,\ldots,a_k$ are integers and $a_k\ne 0$. For positive integers $n$, put $f(n)=\lfloor\sqrt{\log n}\rfloor$, where $\log$ is the natural logarithm, and define $s_0=1$ and $s_n=n!+s_{f(n)}$. From the recurrence and the initial values $u(0),\ldots,u(k-1)$ one can compute a positive integer $N$ such that, for every integer $n\ge N$,

$$
u(s_n)=0\quad\Longrightarrow\quad u(s_{f(n)})=0.
$$

## Proof depends on

- [Growth of the predecessor term in the sparse Skolem construction](sparse-skolem-predecessor-growth.md)

## Sources

- F. Luca, J. Ouaknine and J. Worrell, [*Universal Skolem Sets*](https://doi.org/10.1109/LICS52264.2021.9470513), LICS 2021, Section II-A, equation (2), and Section III-B, Proposition 9 and the proof of Theorem 3.

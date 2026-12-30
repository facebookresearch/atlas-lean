# Urn branching process with a split counter

Use the initial counts $U_0$ and addition vectors $\xi_i$ of the [generalized Pólya urn](generalized-polya-urn.md). In the associated continuous-time Markov branching process, $X(t)$ is the column of counts of the $d$ particle types at time $t\ge 0$, with $X(0)=U_0$. Each type-$i$ particle lives for an exponential time of mean one. At death it splits into a family with count vector distributed as $e_i+\xi_i$, where $e_i$ has a one at coordinate $i$ and zeros elsewhere. Lifetimes and reproduction samples are independent, with the reproduction law determined by the parent's type.

Take right-continuous counts. Let $N(t)$ count splits up to and including $t$, starting at zero. Even a split replacing one particle by just one of its own type counts. Put $\tau_0=0$ and let $\tau_n$ be the time of split number $n$ for $n\ge 1$.

The augmented process $Z(t)=(X(t),N(t))$ records one new inert particle at each split. In column notation its mean change matrix is

$$
B=\begin{pmatrix}A^{\mathsf T}&0\\ \mathbf 1^{\mathsf T}&0\end{pmatrix},
$$

where $A_{ij}=\mathbb E[\xi_{ij}]$ and $\mathbf 1$ is the $d$-dimensional column of ones. The last type never splits.

## Depends on

- [Generalized Pólya urn with random additions](generalized-polya-urn.md)

## Proof depends on

None.

## Sources

- S. Janson, [*Functional limit theorems for multitype branching processes and generalized Pólya urns*](https://www2.math.uu.se/~svantejs/papers/sj154_2.pdf), Stochastic Processes and their Applications 110 (2004), 177–245, author's revision of 11 November 2003, §1, pp. 2–3 (unit activities), §2, (2.1), and §11, proof of Theorem 3.21, pp. 60–61 (counter and block matrix).

# c3-locally testable code families

Let $(N_i)_{i\in\mathbb N}$ be positive integers and, for each $i$, let $C_i \subseteq \mathbb{F}_2^{N_i}$ be a binary [linear code](../linear-codes/linear-code.md). Write $\dim C_i$ for its dimension over $\mathbb F_2$, $\operatorname{dist}(C_i)$ for its minimum distance (the least Hamming weight of a nonzero codeword, and $0$ if there is none), and $\operatorname{dist}(w, C_i)$ for the Hamming distance from a word $w$ to a closest codeword. The following two conditions are equivalent.

1. The family is good, and its codes are locally testable with uniform constants: $N_i \to \infty$, there is $\varepsilon > 0$ with $\dim C_i/N_i \ge \varepsilon$ and $\operatorname{dist}(C_i)/N_i \ge \varepsilon$ for every $i$, and there are $q \in \mathbb{N}$ and $\kappa > 0$ such that every $C_i$ has a tester: a [probability distribution](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the sets $S$ of at most $q$ coordinates, together with a set of allowed values on the coordinates of each $S$, such that the restriction to $S$ of every codeword is allowed, and every word $w \in \mathbb{F}_2^{N_i}$ has a restriction that is not allowed with probability at least $\kappa \cdot \operatorname{dist}(w, C_i)/N_i$.
2. $N_i \to \infty$, and there are $r, \delta > 0$, $q \in \mathbb{N}$ and $\kappa > 0$ such that for every $i$: $\dim C_i \ge r N_i$; $\operatorname{dist}(C_i) \ge \delta N_i$; and $C_i$ is the kernel of a matrix $H$ over $\mathbb F_2$ with $m \ge 1$ rows and $N_i$ columns, each row of Hamming weight at most $q$, with
$$\frac{|Hw|}{m} \ge \kappa \cdot \frac{\operatorname{dist}(w, C_i)}{N_i} \qquad\text{for every } w \in \mathbb{F}_2^{N_i},$$
where $|Hw|$ is the Hamming weight of $Hw$.

A family satisfying these conditions is a **$c^3$-LTC family**.

## Sources

- I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, "Locally testable codes with constant rate, distance, and locality", STOC (2022), arXiv:2111.04808.
- P. Panteleev, G. Kalachev, "Asymptotically good quantum and locally testable classical LDPC codes", STOC (2022), arXiv:2111.03654.
- O. Goldreich, "On the locally testable code of Dinur et al. (2021)", ECCC TR21-175 (2021).

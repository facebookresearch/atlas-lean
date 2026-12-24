# Distributional prefix-free set-separator codes of linear expected length

Let $U$ be a finite set and $\mu$ any distribution over pairs $(A, B)$ of disjoint subsets of $U$. There is a deterministic prefix-free set-separator code $(\mathrm{enc}, \mathrm{sep})$ on $U$ (depending on $\mu$) that separates every disjoint pair and satisfies

$$
\mathbb{E}_{(A,B)\sim\mu}\big[\,|\mathrm{enc}(A,B)|\,\big] \le 2\,\mathbb{E}_{(A,B)\sim\mu}\big[|A| + |B|\big] + 7.
$$

## Sources

- T. Li, J. Liang, H. Yu and R. Zhou, "Tight Cell-Probe Lower Bounds for Dynamic Succinct Dictionaries", 64th IEEE Symposium on Foundations of Computer Science (FOCS), 2023.
- B. Chazelle, J. Kilian, R. Rubinfeld and A. Tal, "The Bloomier Filter: An Efficient Data Structure for Static Support Lookup Tables", Proceedings of the 15th ACM-SIAM Symposium on Discrete Algorithms (SODA), 2004.

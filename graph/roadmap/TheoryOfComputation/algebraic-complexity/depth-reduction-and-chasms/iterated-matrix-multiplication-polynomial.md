# Iterated matrix multiplication polynomial

Fix a commutative semiring $K$ (for example a field) and $n \in \mathbb{N}$, and take the $n^3$ variables $x_{k,i,j}$ for $k, i, j \in \{0, \dots, n-1\}$. For each $k$ let $M_k$ be the $n \times n$ matrix with entries $(M_k)_{i,j} = x_{k,i,j}$. The *iterated matrix multiplication polynomial* $\mathrm{IMM}_n \in K[x_{k,i,j}]$ is the $(0,0)$ entry of the ordered product $M_0 M_1 \cdots M_{n-1}$ when $n \ge 1$, and $0$ when $n = 0$.

## Sources

- OpenAI, [`ComparatorChallenges/DepthFive.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DepthFive.lean#L92-L105), the definitions `immLayer` and `imm` of the challenge statement, at commit `3344da59991e` of the openai/math repository.

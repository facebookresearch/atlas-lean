# Depth-five circuits for iterated matrix multiplication

Fix a commutative semiring $K$ (for example a field) and $n \in \mathbb{N}$, and take the variables $x_{t,i,j}$ for $t, i, j \in \{0, \dots, n-1\}$. For each $t$ let $M_t$ be the $n \times n$ matrix with entries $(M_t)_{i,j} = x_{t,i,j}$. The *iterated matrix multiplication polynomial* $\mathrm{IMM}_n \in K[x_{t,i,j}]$ is the $(0,0)$ entry of the ordered product $M_0 M_1 \cdots M_{n-1}$ when $n \ge 1$, and $0$ when $n = 0$.

A *depth-five circuit* over $K$ in these variables consists of:

1. finitely many *leaves*, each a scalar $a \in K$, of degree $0$, or a variable $x_{t,i,j}$, of degree $1$;
2. *bottom* gates, each a list of pairs (weight $a \in K$, leaf) together with a declared degree $d$, such that every listed leaf has degree $d$, and $d = 0$ when the list is empty; its value is $\sum a \cdot \text{leaf}$;
3. *lower* gates, each a list of bottom gates, repetitions allowed; its value is the product of their values, and its formal degree is the sum of their declared degrees, with repetitions counted;
4. *middle* gates, each a list of pairs (weight, lower gate) together with a declared degree $d$, such that every listed lower gate has formal degree $d$, and $d = 0$ when the list is empty; its value is the weighted sum;
5. *upper* gates, each a list of middle gates, repetitions allowed; its value is the product of their values, and its formal degree is the sum of their declared degrees;
6. one *output*, a list of pairs (weight, upper gate) together with a declared degree $d$, such that every listed upper gate has formal degree $d$, and $d = 0$ when the list is empty.

The degree conditions are required of every listed input, even one with weight $0$. The circuit computes the value of its output, a polynomial in $K[x_{t,i,j}]$, and its *size* is the number of leaves plus the numbers of bottom, lower, middle and upper gates plus $1$ for the output.

## Sources

- OpenAI, [`ComparatorChallenges/DepthFive.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DepthFive.lean#L12-L106), the definitions `D5Leaf`, `Depth5Circuit`, `circuitValue`, `circuitSize`, `immLayer` and `imm` of the challenge statement, at commit `3344da59991e` of the openai/math repository.

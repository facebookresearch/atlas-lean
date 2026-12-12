# Willems–Shtarkov–Tjalkens context-tree weighting

Context-tree weighting mixes Krichevsky–Trofimov estimators over all binary tree sources of bounded depth in linear time, achieving individual-sequence redundancy within an additive constant of the parametric optimum for every such tree source.

**Theorem (Willems–Shtarkov–Tjalkens, 1995).** Fix $D \ge 0$. A binary tree source of depth at most $D$ is given by a complete proper suffix set $\mathcal{S}$ of binary strings of length at most $D$ and parameters $\theta_s \in [0,1]$ for $s \in \mathcal{S}$; the next bit is $1$ with probability $\theta_s$ where $s$ is the suffix of the past in $\mathcal{S}$. Let $P_w$ be the context-tree weighting coding distribution (weights $1/2$ at internal nodes, Krichevsky–Trofimov estimates at the nodes, depth $D$). Then for every $n$, every binary sequence $x_1^n$ with given past $x_{1-D}^0$, every $\mathcal{S}$ and every $\theta$,

$$
\log_2 \frac{P_{\mathcal{S},\theta}(x_1^n \mid x_{1-D}^0)}{P_w(x_1^n \mid x_{1-D}^0)} \le \Gamma_D(\mathcal{S}) + |\mathcal{S}|\,\gamma\!\left(\frac{n}{|\mathcal{S}|}\right),
$$

where $\Gamma_D(\mathcal{S}) = 2|\mathcal{S}| - 1 - |\{s \in \mathcal{S} : |s| = D\}|$ and $\gamma(z) = z$ for $0 \le z < 1$, $\gamma(z) = \tfrac12 \log_2 z + 1$ for $z \ge 1$. With arithmetic coding, the code length exceeds $\log_2 (1/P_{\mathcal{S},\theta})$ by at most this bound plus $2$ bits.

## Expansion

The weighted probability at each node $s$ of the context tree is the average of the Krichevsky–Trofimov probability of the bits seen in context $s$ and the product of the weighted probabilities of its two children. Unfolding the recursion shows that $P_w$ is a mixture over all tree models with prior $2^{-\Gamma_D(\mathcal{S})}$, giving the model cost term. The parameter cost $\tfrac12\log_2 n + 1$ per leaf is the Krichevsky–Trofimov regret bound, applied leafwise and combined by concavity.

Key unstated prerequisites needed before this node is ready for formalization:

- Tree sources, complete proper suffix sets, and context trees of depth $D$.
- The Krichevsky–Trofimov estimator and its individual-sequence regret bound $\tfrac12\log_2 n + 1$.
- Arithmetic coding with code length within two bits of the ideal length.

## Depends on

- [Shannon entropy](../../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [Shannon entropy](../../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Arithmetic coding](../../arithmetic-coding.md)
- [Kraft's inequality for prefix codes](../../kraft-mcmillan-lengths.md)

## Sources

- F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, "The context-tree weighting method: basic properties", *IEEE Transactions on Information Theory* 41(3) (1995), 653–664, [doi:10.1109/18.382012](https://doi.org/10.1109/18.382012) (main redundancy theorem).

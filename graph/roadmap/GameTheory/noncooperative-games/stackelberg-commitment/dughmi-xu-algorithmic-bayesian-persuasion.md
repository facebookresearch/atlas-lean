# Dughmi–Xu: the computational complexity of Bayesian persuasion

For a sender who commits to a signaling scheme recommending one of n actions to a Bayesian receiver, an optimal scheme can be implemented in polynomial time when action payoffs are i.i.d., computing the optimal sender utility is #P-hard for independent actions, and a sampling-based scheme is ε-optimal and ε-incentive compatible.

**Theorem (Dughmi and Xu, 2021).** A receiver chooses one of $n$ actions; a state of nature $\theta$ drawn from a common prior $\lambda$ determines the sender's and receiver's payoffs $s_i(\theta), r_i(\theta)$ for each action $i$. The sender observes $\theta$ and commits in advance to a signaling scheme $\varphi$, a randomized map from states to signals; on signal $\sigma$ the receiver updates to the posterior and picks an action maximizing its expected payoff, breaking ties in favor of the sender. Without loss of generality the scheme is *direct*: signal $\sigma_i$ recommends action $i$, and incentive compatibility requires $\sum_\theta \lambda_\theta \varphi(\theta, \sigma_i) r_i(\theta) \ge \sum_\theta \lambda_\theta \varphi(\theta, \sigma_i) r_j(\theta)$ for all $i, j$. Since the number of states can be exponential, an algorithm *implements* $\varphi$ if, given $\theta$, it samples a signal from $\varphi(\theta)$.

1. (i.i.d. actions.) If each action independently has a type in $[m]$ drawn from an explicitly given distribution $q$, with explicitly given sender and receiver payoffs $\xi_j, \rho_j$ for type $j$, then an optimal incentive-compatible signaling scheme can be implemented in time polynomial in $n$, $m$ and the bit length of $q, \xi, \rho$.
2. (Independent actions.) If the actions' payoff pairs are independent but not identically distributed, each given explicitly, computing the optimal expected sender utility is #P-hard.
3. (Black-box prior.) If $\lambda$ is available only through a sampling oracle and all payoffs lie in $[-1, 1]$, then for every $\varepsilon > 0$ there is an algorithm that draws independent samples from $\lambda$ itself (no conditional or posterior sampling), runs in time polynomial in $n$ and $1/\varepsilon$, and implements a signaling scheme that is $\varepsilon$-incentive compatible (a recommended action is within $\varepsilon$ of the receiver's best expected payoff) and whose expected sender utility, when the receiver follows the recommendations, is at least the optimum over exactly incentive-compatible schemes minus $\varepsilon$, in expectation over the state and the algorithm's samples.
4. (Sampling barriers.) In the black-box model, an algorithm that is exactly incentive compatible and $c$-optimal for some $c < 1$ needs, for every $K$, more than $K$ samples in expectation on some prior with $2$ actions and $2$ states; an algorithm that is optimal and $c$-incentive compatible for some $c < \frac14$ needs, for every $K$, more than $K$ samples on some input with $3$ actions and $3$ states.

## Expansion

For item 1, symmetry reduces the problem to a polynomial-size space of signatures: an optimal scheme can be chosen symmetric, described by two vectors $x, y \in [0, 1]^m$ giving the joint probabilities that the recommended action, respectively a fixed non-recommended action, has each type. Such a pair is realizable exactly when $\|x\|_1 = 1/n$, $x + (n-1)y = q$, and $x/q$ is a realizable symmetric interim allocation rule of a single-item auction with $n$ i.i.d. bidders. Border's characterization makes the optimal signature computable by a linear program solved with the ellipsoid method, and a known algorithm turns the interim rule into a sampling procedure.

Item 2 reduces from computing the Khintchine constant $\mathbb E_{\theta \in \{\pm 1\}^n} |\theta \cdot a|$, which is #P-hard. Computing it reduces to linear optimization over a polytope of two-signal signatures; membership in that polytope reduces to deciding whether a specially built independent persuasion instance has optimal sender utility at least a threshold; and the equivalence of optimization and membership closes the loop. For item 3 the algorithm draws $K = \lceil 256 n^2 \varepsilon^{-4} \log(4n/\varepsilon) \rceil$ samples from the prior, puts the true state at a uniformly random position among them, solves the persuasion linear program with relaxed incentive constraints on this empirical distribution, and sends the signal that the solution assigns to the true state. Item 4 builds pairs of priors that are statistically close but force different behavior.

Key unstated prerequisites needed before this node is ready for formalization:

- Bayesian persuasion with commitment, direct signaling schemes, sender-favoring tie-breaking, and the linear program for the optimal scheme.
- Signatures of signaling schemes, Border's characterization of symmetric interim allocation rules, and the ellipsoid method with a separation oracle.
- The #P-hardness of the Khintchine constant and the polynomial-time equivalence of optimization and membership for well-described polytopes.
- Concentration bounds for the empirical linear program in the black-box model, and the statistical indistinguishability arguments for item 4.

## Depends on

- [Optimal mixed strategy to commit to (two-player normal form)](../optimal-mixed-strategy-to-commit-to.md)

## Proof depends on

- [Optimal mixed strategy to commit to (two-player normal form)](../optimal-mixed-strategy-to-commit-to.md)

## Sources

- Shaddin Dughmi and Haifeng Xu, "Algorithmic Bayesian Persuasion", *SIAM Journal on Computing* 50(3), 2021, STOC16-68–STOC16-97, [https://doi.org/10.1137/16M1098334](https://doi.org/10.1137/16M1098334) (main theorems, stated in the abstract).
- Shaddin Dughmi and Haifeng Xu, "Algorithmic Bayesian Persuasion", arXiv version, [https://arxiv.org/abs/1503.05988v3](https://arxiv.org/abs/1503.05988v3) (Section 2 for the model, linear program (1) and tie-breaking; Theorem 3.2, Theorem 3.4 and Lemmas 3.5–3.7; Theorem 4.1 and its proof sketch; Theorem 5.1 with Algorithm 2 and Lemmas 5.2–5.4; Theorem 5.5).

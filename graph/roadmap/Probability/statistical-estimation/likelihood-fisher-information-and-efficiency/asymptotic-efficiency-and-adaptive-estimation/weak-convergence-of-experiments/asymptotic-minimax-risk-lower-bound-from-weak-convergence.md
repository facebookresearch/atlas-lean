# Asymptotic minimax risk lower bound from weak convergence of experiments

If $\mathcal{E}_n \to \mathcal{E}$ weakly on $\Theta$ and $W : \Theta \times D \to [0, \infty)$ is lower semicontinuous and level-compact on a Polish decision space $D$, then for every sequence of randomized rules $\rho_n$ in $\mathcal{E}_n$ and every finite nonempty $I \subseteq \Theta$, $\liminf_n \sup_{\theta \in I} R_n(\theta, \rho_n) \ge \inf_\rho \sup_{\theta \in I} R(\theta, \rho)$.

Let $\Theta$ be nonempty, let $\mathcal{E}_n = (\mathcal{X}_n, \mathcal{A}_n, \{P_{n,\theta} : \theta \in \Theta\})$ converge weakly to an experiment $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ (no global domination of $\mathcal{E}$ is required, since every finite sub-experiment $\mathcal{E}_I$ is automatically dominated by $\sum_{\theta \in I} P_\theta$), and let $D$ be a Polish space with its Borel $\sigma$-algebra $\mathcal{B}(D)$. Let $W : \Theta \times D \to [0, \infty)$ be a nonnegative loss function such that for every $\theta \in \Theta$:

- $a \mapsto W(\theta, a)$ is lower semicontinuous on $D$; and
- $W(\theta, \cdot)$ is *level-compact* (subcompact): for every real number $c < \sup_{a \in D} W(\theta, a)$, the sublevel set $\{a \in D : W(\theta, a) \le c\}$ is compact in $D$.

Then for every finite nonempty subset $I \subseteq \Theta$ and every sequence of randomized decision rules $\rho_n$ in $\mathcal{E}_n$,

$$
\liminf_{n \to \infty} \sup_{\theta \in I} \int_{\mathcal{X}_n} \int_D W(\theta, a)\,\rho_n(x, da)\,P_{n,\theta}(dx) \ge \inf_{\rho} \sup_{\theta \in I} \int_{\mathcal{X}} \int_D W(\theta, a)\,\rho(x, da)\,P_\theta(dx),
$$

where the infimum on the right runs over all randomized decision rules $\rho$ in the limit experiment $\mathcal{E}$ (with both sides taking values in $[0, \infty]$).

## Proof sketch

Fix a finite nonempty $I \subseteq \Theta$ and extract a subsequence along which $\sup_{\theta \in I} R_n(\theta, \rho_n)$ attains its $\liminf$. Embed the Polish space $D$ into a compact metrizable space $D^*$ (for instance the one-point compactification $D \cup \{\infty\}$ when $D$ is locally compact, or a metrizable compactification $\bar{D}$ with $W^*(\theta, a) = \sup_{b \in D} W(\theta, b)$ for $a \in D^* \setminus D$); level-compactness guarantees that $W^*(\theta, \cdot)$ is lower semicontinuous on $D^*$ for every $\theta \in I$.

Since $D^*$ is compact metrizable and $I$ is finite, passing to a further subsequence ensures that $\rho_n P_{n,\theta}$ converges weakly on $D^*$ to a probability measure $L_\theta^*$ for every $\theta \in I$. By Le Cam's asymptotic representation theorem applied to the dominated experiment $\mathcal{E}_I$ and compact Polish space $D^*$, there exists a Markov kernel $\rho^* : \mathcal{X} \times \mathcal{B}(D^*) \to [0, 1]$ with $\rho^* P_\theta = L_\theta^*$ for all $\theta \in I$. By the Portmanteau lemma for nonnegative lower semicontinuous functions on $D^*$, $\liminf R_n(\theta, \rho_n) \ge \int_{D^*} W^*(\theta, a)\,L_\theta^*(da)$ for each $\theta \in I$. Fix any $a_0 \in D$ and define a Markov kernel $\rho$ into $D$ by reassigning any mass $\rho^*(x, D^* \setminus D)$ to $\delta_{a_0}$; because $W(\theta, a_0) \le \sup_{b \in D} W(\theta, b) = W^*(\theta, a)$ for $a \in D^* \setminus D$, we obtain $R(\theta, \rho) \le \int_{D^*} W^*(\theta, a)\,L_\theta^*(da) \le \liminf R_n(\theta, \rho_n)$ for all $\theta \in I$.

## Depends on

- [Weak convergence of statistical experiments](weak-convergence-of-experiments.md)
- [Randomized decision rule, Bayes risk, and minimax risk](../../../minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/randomized-decision-rule-and-risk.md)

## Proof depends on

- [Le Cam's asymptotic representation theorem](asymptotic-representation-theorem.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Sources

- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 62.5, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Section 9.1 and Theorem 7.12, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 6.5, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).

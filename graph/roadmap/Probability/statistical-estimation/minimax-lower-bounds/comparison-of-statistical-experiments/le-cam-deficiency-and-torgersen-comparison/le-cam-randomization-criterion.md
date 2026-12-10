# Le Cam's randomization criterion for epsilon-deficiency

For any $\varepsilon \ge 0$ and dominated experiment $\mathcal{E}$, one-sided deficiency satisfies $\delta(\mathcal{E}, \mathcal{F}) \le \varepsilon$ (in $L^1$-norm units) if and only if every finite decision problem with loss in $[0, 1]$ can be matched in $\mathcal{E}$ within uniform risk error $\varepsilon/2$.

Let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ and $\mathcal{F} = (\mathcal{Y}, \mathcal{B}, \{Q_\theta : \theta \in \Theta\})$ be statistical experiments with a common nonempty parameter set $\Theta$, and let $\varepsilon \ge 0$. Under the $L^1$-norm convention $\delta(\mathcal{E}, \mathcal{F}) = \inf_T \sup_{\theta \in \Theta} \|T P_\theta - Q_\theta\|_1$, conditions (1), (3), and (4) are equivalent for arbitrary $\mathcal{E}$ and $\mathcal{F}$, and when $\mathcal{E}$ is *dominated* all four conditions (1)–(4) are equivalent:

1. $\delta(\mathcal{E}, \mathcal{F}) \le \varepsilon$, and the infimum is attained by an abstract transition $T : L(\mathcal{E}) \to L(\mathcal{F})$ with $\sup_{\theta \in \Theta} \|T P_\theta - Q_\theta\|_1 \le \varepsilon$.
2. For every finite nonempty decision space $D$, every loss function $W : \Theta \times D \to [0, 1]$, and every randomized decision rule $\sigma$ in $\mathcal{F}$, there exists a randomized decision rule $\rho$ in $\mathcal{E}$ such that

$$
R(\theta, \rho) \le R(\theta, \sigma) + \frac{\varepsilon}{2} \qquad \text{for every } \theta \in \Theta.
$$

3. For every finite nonempty decision space $D$, every bounded loss function $W : \Theta \times D \to \mathbb{R}$, and every finitely supported prior $\pi$ on $\Theta$,

$$
r_\pi(\mathcal{E}, W) \le r_\pi(\mathcal{F}, W) + \frac{\varepsilon}{2} \sum_{\theta \in \Theta} \pi(\theta)\,\operatorname{osc}(W(\theta, \cdot)),
$$

where $\operatorname{osc}(g) = \sup_{a \in D} g(a) - \inf_{a \in D} g(a)$.
4. For every finite nonempty subset $I \subseteq \Theta$, the restricted experiments satisfy $\delta(\mathcal{E}_I, \mathcal{F}_I) \le \varepsilon$.

When $\mathcal{E}$ is dominated and $(\mathcal{Y}, \mathcal{B})$ is a standard Borel space, the attaining transition $T$ in (1) can be chosen as a Markov kernel $K : \mathcal{X} \times \mathcal{B} \to [0, 1]$. For general undominated $\mathcal{E}$, condition (2) remains equivalent to (1), (3), and (4) when $\rho$ ranges over Le Cam's generalized decision procedures (transitions from $L(\mathcal{E})$ to $\mathrm{ca}(D, 2^D)$), whereas ordinary Markov kernels can fail even when $\Delta(\mathcal{E}, \mathcal{F}) = 0$.

## Proof sketch

$(1) \implies (2)$ (for dominated $\mathcal{E}$): Given a transition $T : L(\mathcal{E}) \to L(\mathcal{F})$ with $\sup_\theta \|T P_\theta - Q_\theta\|_1 \le \varepsilon$ and a rule $\sigma$ in $\mathcal{F}$, the composed transition $S_\rho(\mu)(B) = \int_{\mathcal{Y}} \sigma(y, B)\,(T\mu)(dy)$ maps $L(\mathcal{E})$ into $\mathrm{ca}(D, 2^D)$. Because $\mathcal{E}$ is dominated and the finite space $(D, 2^D)$ is standard Borel, realization of transitions by Markov kernels represents $S_\rho$ by a Markov kernel $\rho : \mathcal{X} \times 2^D \to [0, 1]$. Since $0 \le W(\theta, a) \le 1$, shifting by $1/2$ gives $|W(\theta, a) - 1/2| \le 1/2$, whence $|R(\theta, \rho) - R(\theta, \sigma)| \le \frac{1}{2}\|T P_\theta - Q_\theta\|_1 \le \varepsilon/2$.

$(2) \implies (3)$ follows by averaging over the finite support of $\pi$ and normalizing each $W(\theta, \cdot)$ into $[0, 1]$ by affine rescaling. $(3) \implies (1)$ and $(4) \implies (1)$: Consider the convex set $\widetilde{\mathcal{T}}$ of positive norm-preserving linear maps $\tilde{T} : L(\mathcal{E}) \to L(\mathcal{F})''$ into the bidual Banach lattice $L(\mathcal{F})''$ (the dual of $L(\mathcal{F})'$). By the Banach–Alaoglu–Bourbaki theorem, $\widetilde{\mathcal{T}}$ is compact in the weak-$*$ operator topology $\sigma(\widetilde{\mathcal{T}}, L(\mathcal{E}) \otimes L(\mathcal{F})')$. Expressing $\sup_{\theta \in I} \|\tilde{T} P_\theta - Q_\theta\|_1$ over a finite subset $I \subseteq \Theta$ as the supremum of the bilinear pairing $\sum_{\theta \in I} \pi(\theta)\langle \tilde{T} P_\theta - Q_\theta, f_\theta \rangle$ over probability weights $\pi$ on $I$ and $f_\theta$ in the unit ball of $L(\mathcal{F})'$ (approximated by finite-valued step functions), Sion's minimax theorem exchanges $\inf_{\tilde{T} \in \widetilde{\mathcal{T}}}$ and $\sup_{\pi, (f_\theta)}$, reducing the minimax value to the Bayes-risk gap (3). Weak-$*$ compactness of $\widetilde{\mathcal{T}}$ gives a global $\tilde{T} \in \widetilde{\mathcal{T}}$ satisfying $\sup_{\theta \in \Theta} \|\tilde{T} P_\theta - Q_\theta\|_1 \le \varepsilon$. Finally, since $L(\mathcal{F})$ is a projection band in $L(\mathcal{F})''$ with canonical band projection $P_{L(\mathcal{F})} : L(\mathcal{F})'' \to L(\mathcal{F})$, fix any $\theta_0 \in \Theta$ and define $T : L(\mathcal{E}) \to L(\mathcal{F})$ on $L(\mathcal{E})_+$ by

$$
T(\mu) = P_{L(\mathcal{F})}(\tilde{T}\mu) + \bigl(\|\mu\|_1 - \|P_{L(\mathcal{F})}(\tilde{T}\mu)\|_1\bigr)\, Q_{\theta_0}
$$

(extended linearly to $L(\mathcal{E})$). Writing $\tilde{T} P_\theta = \alpha_\theta + \beta_\theta$ with $\alpha_\theta = P_{L(\mathcal{F})}(\tilde{T} P_\theta) \in L(\mathcal{F})_+$ and $\beta_\theta \perp L(\mathcal{F})$ nonnegative, disjointness from $Q_\theta \in L(\mathcal{F})$ yields $\|\tilde{T} P_\theta - Q_\theta\|_1 = \|\alpha_\theta - Q_\theta\|_1 + \|\beta_\theta\|_1$, whereas $T P_\theta = \alpha_\theta + \|\beta_\theta\|_1 Q_{\theta_0}$ satisfies $\|T P_\theta - Q_\theta\|_1 \le \|\alpha_\theta - Q_\theta\|_1 + \|\beta_\theta\|_1 \|Q_{\theta_0}\|_1 = \|\tilde{T} P_\theta - Q_\theta\|_1 \le \varepsilon$. Thus $T$ is a transition into $L(\mathcal{F})$ attaining (1), and when $\mathcal{E}$ is dominated and $(\mathcal{Y}, \mathcal{B})$ is standard Borel, $T$ is realized by a Markov kernel $K$.

## Depends on

- [One-sided Le Cam deficiency](le-cam-deficiency.md)
- [Randomized decision rule, Bayes risk, and minimax risk](../statistical-experiments-and-decision-risk/randomized-decision-rule-and-risk.md)
- [Realization of abstract transitions by Markov kernels](../statistical-experiments-and-decision-risk/transition-realization-by-markov-kernel.md)

## Proof depends on

- [One-sided Le Cam deficiency](le-cam-deficiency.md)
- [Randomized decision rule, Bayes risk, and minimax risk](../statistical-experiments-and-decision-risk/randomized-decision-rule-and-risk.md)
- [Realization of abstract transitions by Markov kernels](../statistical-experiments-and-decision-risk/transition-realization-by-markov-kernel.md)
- [Banach–Alaoglu–Bourbaki theorem](../../../../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Sources

- L. Le Cam, "Sufficiency and approximate sufficiency", *Annals of Mathematical Statistics* 35(4) (1964), 1419–1455, Theorem 1, [DOI:10.1214/aoms/1177700372](https://doi.org/10.1214/aoms/1177700372).
- L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*, Springer, 1986, Chapter 2, Theorem 1, [DOI:10.1007/978-1-4612-4946-7](https://doi.org/10.1007/978-1-4612-4946-7).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Theorem 6.2.2, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 55.9, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).

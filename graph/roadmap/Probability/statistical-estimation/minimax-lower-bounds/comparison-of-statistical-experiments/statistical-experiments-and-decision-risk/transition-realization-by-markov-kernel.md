# Realization of abstract transitions by Markov kernels

When $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ is dominated and $(\mathcal{Y}, \mathcal{B})$ is a standard Borel space, every abstract Le Cam transition $T : L(\mathcal{E}) \to L(\mathcal{F})$ is realized on $L(\mathcal{E})$ by a Markov kernel $K : \mathcal{X} \times \mathcal{B} \to [0, 1]$.

Let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ be a *dominated* statistical experiment, let $\mathcal{F} = (\mathcal{Y}, \mathcal{B}, \{Q_\theta : \theta \in \Theta\})$ be a statistical experiment whose sample space $(\mathcal{Y}, \mathcal{B})$ is a *standard Borel space* (Borel isomorphic to a Polish space with its Borel $\sigma$-algebra), and let $T : L(\mathcal{E}) \to L(\mathcal{F})$ be an abstract Le Cam transition. Then there exists a Markov kernel $K : \mathcal{X} \times \mathcal{B} \to [0, 1]$ such that

$$
(T\mu)(B) = (K\mu)(B) = \int_{\mathcal{X}} K(x, B)\,\mu(dx) \qquad \text{for every } \mu \in L(\mathcal{E}) \text{ and every } B \in \mathcal{B}.
$$

In particular, $T P_\theta = K P_\theta$ for every $\theta \in \Theta$, and the kernel $K$ is uniquely determined up to a null set of any probability measure $\bar{P}$ equivalent to $\{P_\theta : \theta \in \Theta\}$.

## Proof sketch

Apply the Halmos–Savage countable domination lemma to obtain a probability measure $\bar{P} = \sum_{j \in J} c_j P_{\theta_j}$ equivalent to $\{P_\theta : \theta \in \Theta\}$, so $L(\mathcal{E}) \cong L^1(\mathcal{X}, \mathcal{A}, \bar{P})$. For each $A \in \mathcal{A}$ and $B \in \mathcal{B}$, define the bilinear set function $\gamma(A \times B) = (T(\mathbf{1}_A \cdot \bar{P}))(B)$. Since $T$ is positive and preserves total mass on $L(\mathcal{E})_+$, $A \mapsto \gamma(A \times B)$ is countably additive and bounded by $\bar{P}(A)$, while $B \mapsto \gamma(A \times B)$ is a finite measure bounded by $(T\bar{P})(B)$. Extending $\gamma$ to a joint probability measure on $(\mathcal{X} \times \mathcal{Y}, \mathcal{A} \otimes \mathcal{B})$ with first marginal $\bar{P}$ and disintegrating on the standard Borel space $(\mathcal{Y}, \mathcal{B})$ yields a Markov kernel $K : \mathcal{X} \times \mathcal{B} \to [0, 1]$ with $\gamma(A \times B) = \int_A K(x, B)\,\bar{P}(dx)$ for all $A \in \mathcal{A}, B \in \mathcal{B}$. By linearity and $L^1$-continuity of both $T$ and $K$, $(T(f \cdot \bar{P}))(B) = \int_{\mathcal{X}} K(x, B) f(x)\,\bar{P}(dx)$ holds for all $f \in L^1(\bar{P})$, hence $T\mu = K\mu$ for every $\mu \in L(\mathcal{E})$.

## Depends on

- [Statistical experiment and dominated experiment](statistical-experiment.md)
- [Markov kernel randomization and abstract Le Cam transition](markov-kernel-randomization-and-transition.md)

## Proof depends on

- [Halmos–Savage countable domination lemma](dominated-experiment-countable-domination.md)
- [Existence of regular conditional distributions (kernel form)](../../../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)

## Sources

- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 55.6, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Theorem 6.2.1 and Section 1.3, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*, Springer, 1986, Chapter 2, [DOI:10.1007/978-1-4612-4946-7](https://doi.org/10.1007/978-1-4612-4946-7).

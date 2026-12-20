# Blackwell–Sherman–Stein randomization theorem

For finite-parameter experiments $\mathcal{E}$ and $\mathcal{F}$ with a standard Borel target space, Blackwell informativeness $\mathcal{E} \succeq \mathcal{F}$ is equivalent to Bayes-risk dominance, to existence of a Markov kernel $K$ with $K P_i = Q_i$, and to dilation ordering of their standard measures on $\Delta_{k-1}$.

Let $k \ge 1$, $\Theta = \{1, \dots, k\}$, and let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_1, \dots, P_k\})$ and $\mathcal{F} = (\mathcal{Y}, \mathcal{B}, \{Q_1, \dots, Q_k\})$ be statistical experiments with standard measures $\mu_{\mathcal{E}}, \mu_{\mathcal{F}}$ on $\Delta_{k-1}$. Assume $(\mathcal{Y}, \mathcal{B})$ is a standard Borel space. Then the following four conditions are equivalent:

1. *Decision-theoretic dominance:* $\mathcal{E} \succeq \mathcal{F}$, i.e. for every finite nonempty decision space $D$, every loss $W : \Theta \times D \to [0, 1]$, and every randomized decision rule $\sigma$ in $\mathcal{F}$, there exists a randomized decision rule $\rho$ in $\mathcal{E}$ with $R(i, \rho) \le R(i, \sigma)$ for all $i \in \{1, \dots, k\}$.
2. *Bayes-risk dominance:* for every finite nonempty $D$, every loss $W : \Theta \times D \to [0, 1]$, and every prior $\pi$ on $\{1, \dots, k\}$, $r_\pi(\mathcal{E}, W) \le r_\pi(\mathcal{F}, W)$.
3. *Randomization (garbling):* there exists a Markov kernel $K : \mathcal{X} \times \mathcal{B} \to [0, 1]$ such that

$$
K P_i = Q_i \qquad \text{for every } i \in \{1, \dots, k\}.
$$

4. *Dilation / concave-functional ordering:* $\mu_{\mathcal{E}} \succeq_{\mathrm{cx}} \mu_{\mathcal{F}}$, i.e. $\int_{\Delta_{k-1}} \psi\,d\mu_{\mathcal{E}} \le \int_{\Delta_{k-1}} \psi\,d\mu_{\mathcal{F}}$ for every continuous concave $\psi : \Delta_{k-1} \to \mathbb{R}$ (equivalently $\mu_{\mathcal{E}} = D \mu_{\mathcal{F}}$ for a Markov dilation $D$ on $\Delta_{k-1}$).

Without the standard Borel hypothesis on $(\mathcal{Y}, \mathcal{B})$, conditions (1), (2), and (4) remain equivalent to the existence of an abstract Le Cam transition $T : L(\mathcal{E}) \to L(\mathcal{F})$ satisfying $T P_i = Q_i$ for all $i \in \{1, \dots, k\}$.

## Proof sketch

$(3) \implies (1)$: Given any decision rule $\sigma$ in $\mathcal{F}$, the composed kernel $\rho = \sigma \circ K$ in $\mathcal{E}$ satisfies $R(i, \rho) = R(i, \sigma)$ for all $i$. $(1) \implies (2)$ is immediate by integrating against $\pi$.

$(2) \implies (4)$: Every continuous concave function $\psi : \Delta_{k-1} \to \mathbb{R}$ can be uniformly approximated from above by a finite minimum of affine functions $\psi_m(z) = \min_{a \in D} \sum_{i=1}^k c(i, a) z_i$, which after shifting and scaling corresponds to a bounded loss $W(i, a) \in [0, 1]$ on the finite decision space $D$. Under the uniform prior $\pi_0 = (1/k, \dots, 1/k)$, the Bayes risk of an experiment equals $\int_{\Delta_{k-1}} \min_{a \in D} \sum_{i=1}^k W(i, a) z_i\,\mu(dz)$, because $\sum_{i=1}^k \frac{1}{k} R(i, \rho) = \int_{\Delta_{k-1}} \sum_{i=1}^k z_i \int_D W(i, a)\,\rho(z, da)\,\mu(dz)$. Hence (2) gives $\int \psi_m\,d\mu_{\mathcal{E}} \le \int \psi_m\,d\mu_{\mathcal{F}}$, and passing to the uniform limit gives (4).

$(4) \implies (3)$: By the Cartier–Fell–Meyer–Strassen dilation theorem, $\mu_{\mathcal{E}} \succeq_{\mathrm{cx}} \mu_{\mathcal{F}}$ yields a Markov dilation $D$ on $\Delta_{k-1}$ with $\mu_{\mathcal{E}} = D \mu_{\mathcal{F}}$. Disintegrating the joint law $\gamma(dw, dz) = D(z, dw)\,\mu_{\mathcal{F}}(dz)$ in the opposite direction gives a Markov kernel $M(w, dz)$ on $\Delta_{k-1}$ satisfying $M \tilde{P}_i = \tilde{Q}_i$ for all $i$ (since $\int w_i D(z, dw) = z_i$ ensures the coordinate-weighted marginals match). Composing the likelihood-ratio map $f_{\mathcal{E}} : \mathcal{X} \to \Delta_{k-1}$ with $M$ and the sufficiency recovery kernel from $\tilde{\mathcal{F}}$ back to $\mathcal{F}$ (guaranteed because $(\mathcal{Y}, \mathcal{B})$ is standard Borel and $f_{\mathcal{F}}$ is sufficient for $\mathcal{F}$, or directly via realization of transitions by Markov kernels) produces a Markov kernel $K : \mathcal{X} \times \mathcal{B} \to [0, 1]$ with $K P_i = Q_i$ for all $i$.

## Depends on

- [Blackwell informativeness preorder](blackwell-informativeness-preorder.md)
- [Markov kernel randomization and abstract Le Cam transition](../statistical-experiments-and-decision-risk/markov-kernel-randomization-and-transition.md)
- [Standard experiment and likelihood-ratio law](standard-experiment-and-likelihood-ratio-law.md)
- [Markov dilation and concave-functional ordering](../../../../correlation-inequalities/markov-dilation/dilation-notions.md)

## Proof depends on

- [Cartier–Fell–Meyer–Strassen dilation theorem](cartier-fell-meyer-strassen-dilation-theorem.md)
- [Sufficiency as exact randomization equivalence](../statistical-experiments-and-decision-risk/sufficiency-as-exact-randomization-equivalence.md)
- [Realization of abstract transitions by Markov kernels](../statistical-experiments-and-decision-risk/transition-realization-by-markov-kernel.md)

## Sources

- D. Blackwell, "Equivalent comparisons of experiments", *Annals of Mathematical Statistics* 24(2) (1953), 265–272, Theorem 10, [DOI:10.1214/aoms/1177729032](https://doi.org/10.1214/aoms/1177729032).
- S. Sherman, "On a theorem of Hardy, Littlewood, Pólya, and Blackwell", *Proceedings of the National Academy of Sciences* 37(12) (1951), 826–831, [DOI:10.1073/pnas.37.12.826](https://doi.org/10.1073/pnas.37.12.826).
- C. Stein, "Notes on a seminar on theoretical statistics. I. Comparison of experiments", University of Chicago, 1951; see E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Theorem 6.2.4 and Section 6.3, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 53.6, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).

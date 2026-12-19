# Sen's operator as the derivative of the Γ-action

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $C$ the completion of $\bar K$, $G = G_K$, $K_\infty/K$ a fixed totally ramified $\mathbb{Z}_p$-extension with $\Gamma = \operatorname{Gal}(K_\infty/K)$ and $\gamma$ as on [Tate's normalized traces](tate-normalized-traces.md), $W$ a $C$-representation of $G$, and $\Theta = \Theta_W$ its Sen operator on $W_\infty$ and on $W$, with $\log \sigma \in \mathbb{Z}_p$ for $\sigma \in \Gamma$, as on [Sen's operator of a C-representation](sen-operator.md). For $\omega \in W_\infty$ and $\sigma \in \Gamma$, $\sigma \ne 1$, with $t \in \mathbb{Z}_p$ tending to $0$ $p$-adically,

$$\Theta(\omega) = \frac{1}{\log \sigma}\lim_{t \to 0} \frac{\sigma^t(\omega) - \omega}{t} = \lim_{t \to 0} \frac{\gamma^t(\omega) - \omega}{t}. \qquad (4.18)$$

Thus $\Gamma$ commutes with $\Theta$ on $W_\infty$, and $G$ commutes with $\Theta$ on $W$.

## Depends on

- [Sen's operator of a C-representation](sen-operator.md), for $\Theta$, $W_\infty$ and $\log \sigma$
- [Tate's normalized traces](tate-normalized-traces.md), for $\Gamma$ and $\gamma$

## Proof depends on

- [Sen's operator of a C-representation](sen-operator.md), for (4.17): as $\log(\sigma^t) = t \log \sigma$, $\sigma^t(\omega) = \exp\bigl(t\log(\sigma)\Theta\bigr)(\omega)$ once $\sigma^t \in \Gamma_\omega$
- the $p$-adic exponential series on matrices: $\bigl(\exp(tA) - 1\bigr)/t \to A$ as $t \to 0$ $p$-adically; and, as $W_\infty$ is fixed by $\operatorname{Gal}(\bar K/K_\infty)$ and $W = C \otimes_{K_\infty} W_\infty$ with $\Theta$ extended $C$-linearly, commuting with $\Gamma$ on $W_\infty$ gives commuting with $G$ on $W$

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §15.1, the formula (15.1.2) of Theorem 15.1.7 (p. 261), and $\log(U_\gamma) = \log(\psi(\gamma)) \cdot \Theta_{\mathrm{Sen}, D}$ with the limit formula (15.1.3) (p. 263). Brinon–Conrad normalize the operator by $\log\psi(\gamma)$ for the character $\psi$ that cuts out $K_\infty$ ((15.1.2), (15.1.3)); theirs is the operator here divided by the nonzero constant $\log\psi(\gamma)$, with $\gamma$ the fixed generator of $\Gamma$ (derived here), the kind of constant rescaling they note after (15.1.3) when $\psi$ changes.
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.3.4, Corollary 4.34 ((4.18), written for $\sigma \in \Gamma$, where $\sigma = 1$ must be excluded since $\log 1 = 0$, and "Thus Γ commutes with Θ on W∞, and G commutes with Θ on W"), deduced there from (4.17), p. 103.

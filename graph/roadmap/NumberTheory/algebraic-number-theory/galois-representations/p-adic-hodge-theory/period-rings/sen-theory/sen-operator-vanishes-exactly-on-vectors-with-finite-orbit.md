# Sen's operator vanishes on a vector exactly when its Γ-orbit is finite

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $C$ the completion of $\bar K$, $G = G_K$, $K_\infty/K$ a fixed totally ramified $\mathbb{Z}_p$-extension with $\Gamma = \operatorname{Gal}(K_\infty/K)$ as on [Tate's normalized traces](tate-normalized-traces.md), $W$ a $C$-representation of $G$, and $\Theta = \Theta_W$ its Sen operator on $W_\infty$, as on [Sen's operator of a C-representation](sen-operator.md). For $\omega \in W_\infty$, $\Theta(\omega) = 0$ if and only if the $\Gamma$-orbit of $\omega$ is finite, equivalently, the stabilizer of $\omega$ is an open subgroup of $\Gamma$.

See also: [`B_HT^{G_K} = K`, elementwise](../../forall-hodge-tate-action-eq-self-iff.md).

## Depends on

- [Sen's operator of a C-representation](sen-operator.md), for $\Theta$ and $W_\infty$
- [Tate's normalized traces](tate-normalized-traces.md), for $\Gamma$

## Proof depends on

- [Sen's operator of a C-representation](sen-operator.md), for (4.17): if $\Theta(\omega) = 0$, then $\sigma(\omega) = \omega$ for all $\sigma$ in the open subgroup $\Gamma_\omega$
- [Sen's operator as the derivative of the Γ-action](sen-operator-as-a-derivative.md), for (4.18): if the stabilizer of $\omega$ is open, then $\gamma^t(\omega) = \omega$ for all $t$ close enough to $0$, so $\Theta(\omega) = 0$
- an open subgroup of the compact group $\Gamma$ has finite index, and the stabilizer of $\omega$, which is closed as $\Gamma$ acts continuously, is open once it has finite index

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §15.1, Corollary 15.1.10(2) with its proof (the kernel of the Sen operator is $K_\infty \otimes_K D^\Gamma$, the vectors with finite $\Gamma$-orbit, pp. 263–264), applied to $D = D_{\mathrm{Sen}}(W)$ from Theorem 15.1.2 (p. 257) and Corollary 15.1.6 (p. 261). Brinon–Conrad normalize the operator by $\log\psi(\gamma)$ for the character $\psi$ that cuts out $K_\infty$ ((15.1.2), (15.1.3)); theirs is the operator here divided by the nonzero constant $\log\psi(\gamma)$, with $\gamma$ the fixed generator of $\Gamma$ (derived here), the kind of constant rescaling they note after (15.1.3) when $\psi$ changes; this does not change the statement here.
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.3.4, Corollary 4.35 with its proof ("This follows easily from (4.17) and (4.18)"), p. 103.

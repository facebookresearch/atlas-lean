# Sen's operator of a C-representation

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $C$ the completion of $\bar K$, $G = G_K$, $K_\infty/K$ a fixed totally ramified $\mathbb{Z}_p$-extension with $\Gamma$, $\Gamma_r$, $K_r$, $\gamma$, $\gamma_r$ as on [Tate's normalized traces](tate-normalized-traces.md), and $W$ a $C$-representation of $G$ of dimension $d$. Let $W_r$, $W_\infty = K_\infty \otimes_{K_r} W_r$ and the basis $e_1, \dots, e_d$ be as on [Sen's almost étale descent and decompletion](sen-decompletion.md), with cocycle $\sigma \mapsto U_\sigma$, $U_\sigma \in \mathrm{GL}_d(K_r)$ and $v(U_\sigma - 1) > c_1 + c_2$ for $\sigma \in \Gamma_r$. For $\sigma \in \Gamma_r$ the series $\log U_\sigma = \sum_{k \ge 1} (-1)^{k-1}(U_\sigma - 1)^k/k$ converges in $\mathrm{M}_d(K_r)$. For $\sigma \in \Gamma$ let $\log \sigma \in \mathbb{Z}_p$ be the unique $a$ with $\sigma = \gamma^a$, and for $g \in G$ let $\log g = \log(g|_{K_\infty})$. **Sen's operator** $\Theta = \Theta_W$ is the endomorphism of $W_r$ whose matrix in $e_1, \dots, e_d$ is

$$\Theta = \frac{\log U_{\gamma_r}}{\log(\gamma_r)} = \frac{\log U_\sigma}{\log \sigma} \qquad (\sigma \in \Gamma_r,\ \sigma \ne 1),$$

extended by linearity to $W_\infty$ and to $W = C \otimes_{K_\infty} W_\infty$. Then $\Theta$ is the unique $K_\infty$-linear endomorphism of $W_\infty$ such that, for every $\omega \in W_\infty$, there is an open subgroup $\Gamma_\omega$ of $\Gamma$ with

$$\sigma(\omega) = \exp\bigl(\log(\sigma)\Theta\bigr)(\omega) \qquad \text{for all } \sigma \in \Gamma_\omega. \qquad (4.17)$$

In particular $\Theta$ on $W_\infty$ (and on $W$) does not depend on the choice of $r$ and $W_r$.

## Depends on

- [Sen's almost étale descent and decompletion](sen-decompletion.md), for $W_r$, $W_\infty$, the basis and the cocycle $U$
- [Tate's normalized traces](tate-normalized-traces.md), for $K_\infty$, $\Gamma$, $\gamma$ and $\Gamma_r$

## Proof depends on

- [Sen's almost étale descent and decompletion](sen-decompletion.md), for the existence of the basis with $U_\sigma \in \mathrm{GL}_d(K_r)$ near $1$ on $\Gamma_r$, which defines $\Theta$, and for $W_\infty = K_\infty \otimes_{K_r} W_r$ and $C \otimes_{K_\infty} W_\infty = W$, which extend $\Theta$
- the $p$-adic logarithm and exponential series on matrices: $U_{\gamma_r^a} = U_{\gamma_r}^a$ gives $\log U_\sigma/\log\sigma = \log U_{\gamma_r}/\log\gamma_r$ on $\Gamma_r$ (4.15), and $\exp(\log U) = U$ for $U$ close enough to $1$, applied to $U_\sigma$ for $\sigma \in \Gamma_\omega \subseteq \Gamma_r$ in the proof of (4.17) and of uniqueness (Fontaine–Ouyang work on $\Gamma_r$, where only $v(U_\sigma - 1) > c_1 + c_2$ is recorded, so $\Gamma_\omega$ may have to be shrunk)

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §15.1, Theorem 15.1.7 (Sen, p. 261) and Remark 15.1.8 after it (pp. 261–262), and its proof, which constructs the operator as $\log(U_\gamma)/\log(\psi(\gamma))$ on a small open subgroup (pp. 262–263). Brinon–Conrad normalize the operator by $\log\psi(\gamma)$ for the character $\psi$ that cuts out $K_\infty$ ((15.1.2), (15.1.3)); theirs is the operator here divided by the nonzero constant $\log\psi(\gamma)$, with $\gamma$ the fixed generator of $\Gamma$ (derived here), the kind of constant rescaling they note after (15.1.3) when $\psi$ changes.
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.3.4: the logarithm (4.14), p. 101; Definition 4.30 and (4.15), Definition 4.31 ((4.16), written "for any $\sigma \in \Gamma_r$", where $\sigma = 1$ must be excluded since $\log 1 = 0$), Remark 4.32 (for the cyclotomic $\mathbb{Z}_p$-extension $\log$ may be replaced by $\log \chi$), and Theorem 4.33 with its proof, p. 102; the sentence after Theorem 4.33 ("Sen's operator Θ on W∞ (and on W) does not depend on the choice of r and Wr") and Example 4.37 ($\Theta$ is multiplication by $i$ on a one-dimensional representation with $\sigma(e) = \chi(\sigma)^i e$), p. 103.

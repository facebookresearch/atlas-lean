# Alicki–Fannes–Winter tight continuity bound for conditional entropy

If two bipartite states $\rho_{AB}, \sigma_{AB}$ on $\mathcal{H}_A \otimes \mathcal{H}_B$ satisfy $\frac{1}{2}\|\rho_{AB} - \sigma_{AB}\|_1 \le \varepsilon \in [0, 1]$, their conditional entropies $S(A|B)$ (in bits) differ by at most $2\varepsilon \log_2 d_A + (1 + \varepsilon) h_2\bigl(\frac{\varepsilon}{1 + \varepsilon}\bigr)$, depending only on $\dim \mathcal{H}_A$ and independent of $\dim \mathcal{H}_B$.

Let $\mathcal{H}_A, \mathcal{H}_B$ be positive finite-dimensional complex Hilbert spaces ($d_A = \dim \mathcal{H}_A \ge 1$), let $S(A|B)_\rho = S(\rho_{AB}) - S(\rho_B)$ denote conditional von Neumann entropy in bits, and let $\rho_{AB}, \sigma_{AB}$ be density operators on $\mathcal{H}_A \otimes \mathcal{H}_B$ with $\frac{1}{2}\|\rho_{AB} - \sigma_{AB}\|_1 \le \varepsilon \in [0, 1]$, and write $h_2(p) = -p\log_2 p - (1 - p)\log_2(1 - p)$ for binary Shannon entropy (with $0\log_2 0 = 0$) and $g(x) = (1 + x)\log_2(1 + x) - x\log_2 x = (1 + x) h_2\bigl(\frac{x}{1 + x}\bigr)$ for $x \ge 0$.

**(1) General quantum states.** (Winter 2016, Lemma 2; Wilde 2017, Theorem 11.10.3)

$$
\bigl|S(A|B)_\rho - S(A|B)_\sigma\bigr| \le 2\varepsilon \log_2 d_A + (1 + \varepsilon)\, h_2\!\left(\frac{\varepsilon}{1 + \varepsilon}\right).
$$

**(2) Classical-register tightening.** (Winter 2016, Lemma 2) If $\rho_{AB}$ and $\sigma_{AB}$ are both [classical-quantum](../classical-quantum-information/classical-quantum-state.md) states classical on $A$ in a common basis ($\sum_a p_a |a\rangle\langle a|_A \otimes \rho_B^{(a)}$), or both quantum-classical states classical on $B$ in a common basis ($\sum_b q_b \rho_A^{(b)} \otimes |b\rangle\langle b|_B$), the dimension factor improves by $2$:

$$
\bigl|S(A|B)_\rho - S(A|B)_\sigma\bigr| \le \varepsilon \log_2 d_A + (1 + \varepsilon)\, h_2\!\left(\frac{\varepsilon}{1 + \varepsilon}\right).
$$

Both bounds are asymptotically tight as $d_A \to \infty$ (Winter 2016, Remark 3).

## Proof sketch

Let $\delta = \frac{1}{2}\|\rho - \sigma\|_1 \le \varepsilon$. If $\delta = 0$, both sides vanish. For $\delta > 0$, split $\rho - \sigma = \delta(\tau_+ - \tau_-)$ into orthogonal normalized positive and negative parts $\tau_+, \tau_-$, and set $\omega = \frac{1}{1 + \delta}\rho + \frac{\delta}{1 + \delta}\tau_- = \frac{1}{1 + \delta}\sigma + \frac{\delta}{1 + \delta}\tau_+$. Concavity of conditional entropy bounds $S(A|B)_\omega$ below, while the mixing inequality $S(A|B)_{\sum_x p_x \omega_x} \le \sum_x p_x S(A|B)_{\omega_x} + H(p)$ bounds it above by $\frac{1}{1 + \delta} S(A|B)_\sigma + \frac{\delta}{1 + \delta} S(A|B)_{\tau_+} + h_2\bigl(\frac{\delta}{1 + \delta}\bigr)$. Combining and using $|S(A|B)_{\tau_+} - S(A|B)_{\tau_-}| \le 2\log_2 d_A$ (or $\log_2 d_A$ when $A$ is classical) and monotonicity of $g(\delta)$ yields the theorem.

## Depends on

- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Trace norm and trace distance](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)
- [Classical-quantum state](../classical-quantum-information/classical-quantum-state.md)

## Proof depends on

- [Concavity of quantum conditional entropy](concavity-of-quantum-conditional-entropy.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../classical-quantum-information/von-neumann-entropy-properties.md)

## Sources

- A. Winter, *Tight uniform continuity bounds for quantum entropies: conditional entropy, relative entropy distance and energy constraints*, Commun. Math. Phys. 347 (2016), 291–313, Lemma 2. <https://doi.org/10.1007/s00220-016-2609-8>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Theorem 11.10.3. <https://doi.org/10.1017/9781316809976>

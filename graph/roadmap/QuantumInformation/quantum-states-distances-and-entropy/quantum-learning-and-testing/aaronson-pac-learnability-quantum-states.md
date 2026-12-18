# Aaronson: quantum states are PAC-learnable from linearly many measurements

Aaronson showed that an $n$-qubit state can be learned in the PAC sense from a number of sampled two-outcome measurement statistics growing only linearly in $n$: any hypothesis state matching the training data to accuracy $\eta$ generalizes, provided $\gamma\varepsilon \ge 7\eta$.

**Theorem (Aaronson, 2007).** Let $\rho$ be an $n$-qubit mixed state and $\mathcal{D}$ a probability distribution over two-outcome measurements $\{E, I - E\}$ ($0 \le E \le I$) on $n$ qubits. Let $\mathcal{E} = (E_1, \dots, E_m)$ be a training set of $m$ measurements drawn independently from $\mathcal{D}$. Fix $\varepsilon, \gamma \in (0, 1)$, $\delta \in (0, 1)$ and $\eta > 0$ with

$$
\gamma \varepsilon \ge 7 \eta .
$$

Call $\mathcal{E}$ good if every state $\sigma$ with $|\mathrm{tr}(E_i \sigma) - \mathrm{tr}(E_i \rho)| \le \eta$ for all $i$ also satisfies $\Pr_{E \sim \mathcal{D}}[|\mathrm{tr}(E\sigma) - \mathrm{tr}(E\rho)| > \gamma] \le \varepsilon$. There is an absolute constant $K > 0$ such that $\mathcal{E}$ is good with probability at least $1 - \delta$ whenever

$$
m \ge \frac{K}{\gamma^2 \varepsilon^2}\Bigl(\frac{n}{\gamma^2 \varepsilon^2}\log^2 \frac{1}{\gamma\varepsilon} + \log\frac{1}{\delta}\Bigr).
$$

## Expansion

Learning the real-valued functions $E \mapsto \mathrm{tr}(E\rho)$ is governed by the fat-shattering dimension of this function class. If $k$ measurements are $\gamma$-fat-shattered by $n$-qubit states, these states form a quantum random access code encoding $k$ bits into $n$ qubits with bias depending on $\gamma$, and Nayak's bound gives $k = O(n/\gamma^2)$. A generalization bound for function classes of bounded fat-shattering dimension (Bartlett–Long, Anthony–Bartlett), applied at a scale proportional to $\gamma\varepsilon$ with training tolerance $\eta \le \gamma\varepsilon/7$, then gives the stated sample size. The tolerance condition $\gamma\varepsilon \ge 7\eta$ couples the training accuracy to the failure fraction $\varepsilon$: the theorem does not assert generalization from training accuracy proportional to $\gamma$ alone uniformly in $\varepsilon$.

Key unstated prerequisites needed before this node is ready for formalization:

- Fat-shattering dimension and generalization bounds for real-valued function classes (Bartlett–Long, Anthony–Bartlett).
- Quantum random access codes and Nayak's bound.
- The correspondence between fat-shattered measurement sets and random access codes.

## Depends on

- [Nayak's bound for quantum random access codes](../../quantum-shannon-theory/nayak-s-bound-for-quantum-random-access-codes.md)

## Proof depends on

- [Nayak's bound for quantum random access codes](../../quantum-shannon-theory/nayak-s-bound-for-quantum-random-access-codes.md)

## Sources

- S. Aaronson, “The learnability of quantum states”, *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 463(2088) (2007), 3089–3114, [doi:10.1098/rspa.2007.0113](https://doi.org/10.1098/rspa.2007.0113) (Theorem 1.1, the quantum Occam's razor theorem, with the condition $\gamma\varepsilon \ge 7\eta$; arXiv version [quant-ph/0608142](https://arxiv.org/abs/quant-ph/0608142)).

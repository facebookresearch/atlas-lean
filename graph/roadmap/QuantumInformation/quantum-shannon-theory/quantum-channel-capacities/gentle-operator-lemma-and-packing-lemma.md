# Gentle operator lemma and quantum packing lemma

If a measurement effect $0 \le \Lambda \le I$ satisfies $\operatorname{Tr}(\Lambda \rho) \ge 1 - \varepsilon$, then $\|\rho - \sqrt{\Lambda}\rho\sqrt{\Lambda}\|_1 \le 2\sqrt{\varepsilon}$; combined with the Hayashi–Nagaoka inequality, this yields the quantum packing lemma with average decoding error $O(\varepsilon + \sqrt{\varepsilon} + |M|d/D)$.

Let $\mathcal{H}$ be a positive finite-dimensional complex Hilbert space.

**(1) Gentle operator lemma.** (Winter 1999, Lemma 9; Ogawa–Nagaoka 2007, Lemma 5; Wilde 2017, Lemma 9.4.2) Let $\rho$ be a density operator on $\mathcal{H}$, let $0 \le \Lambda \le I$, and suppose $\operatorname{Tr}(\Lambda \rho) \ge 1 - \varepsilon$ for $\varepsilon \in [0, 1]$. Then

$$
\bigl\|\rho - \sqrt{\Lambda}\, \rho\, \sqrt{\Lambda}\bigr\|_1 \le 2\sqrt{\varepsilon}
$$

(improving Winter's original $\sqrt{8\varepsilon}$ constant to $2\sqrt{\varepsilon}$, Ogawa–Nagaoka 2007).

**(2) Quantum packing lemma.** (Hsieh–Devetak–Winter 2008, Lemma 2; Wilde 2017, Lemma 16.3.1) Let $\{(p_x, \sigma_x)\}_{x \in X}$ be a finite ensemble of density operators with average $\sigma = \sum_x p_x \sigma_x$, and suppose there exist projectors $\Pi$ and $\Pi_x$ on $\mathcal{H}$ and positive constants $\varepsilon \in (0, 1)$ and $d, D > 0$ such that: (a) $\operatorname{Tr}(\Pi \sigma_x) \ge 1 - \varepsilon$ and $\operatorname{Tr}(\Pi_x \sigma_x) \ge 1 - \varepsilon$ for all $x$; (b) $\operatorname{Tr}(\Pi_x) \le d$ for all $x$; and (c) $\Pi \sigma \Pi \le D^{-1} \Pi$. Then for every integer $|M| \ge 1$, there exists a deterministic codebook $(c_1, \dots, c_{|M|}) \in X^{|M|}$ and a POVM $\{\Lambda_m\}_{m=1}^{|M|}$ on $\mathcal{H}$, namely the square-root measurement $\Lambda_m = \Upsilon^{-1/2} \Upsilon_m \Upsilon^{-1/2}$ with $\Upsilon_m = \Pi \Pi_{c_m} \Pi$, $\Upsilon = \sum_k \Upsilon_k$ and $\Upsilon^{-1/2}$ the inverse square root on the support of $\Upsilon$, completed by adding the projector $I - P$ onto the complement of that support to $\Lambda_1$, whose average decoding error satisfies

$$
\frac{1}{|M|} \sum_{m=1}^{|M|} \operatorname{Tr}\bigl((I - \Lambda_m)\,\sigma_{c_m}\bigr) \le 2\bigl(\varepsilon + 2\sqrt{\varepsilon}\bigr) + 4\,|M|\,\frac{d}{D}.
$$

## Proof sketch

For (1), let $|\psi\rangle$ purify $\rho$ and set $|\phi\rangle = (\sqrt{\Lambda} \otimes I)|\psi\rangle$; by monotonicity of trace norm under partial trace and the rank-$2$ trace-norm identity for pure vectors, $\|\rho - \sqrt{\Lambda}\rho\sqrt{\Lambda}\|_1 \le \||\psi\rangle\langle\psi| - |\phi\rangle\langle\phi|\|_1 \le 2\sqrt{1 - \operatorname{Tr}(\Lambda\rho)} \le 2\sqrt{\varepsilon}$ (Ogawa–Nagaoka 2007, Lemma 5). For (2), draw codewords $C_1, \dots, C_{|M|}$ i.i.d. from $(p_x)$ and define the square-root effects $\Lambda_m = \bigl(\sum_k \Upsilon_k\bigr)^{-1/2} \Upsilon_m \bigl(\sum_k \Upsilon_k\bigr)^{-1/2}$ with $\Upsilon_m = \Pi \Pi_{C_m} \Pi$ (inverse on the support); they sum to the support projector $P$ of $\sum_k \Upsilon_k$, so adding $I - P$ to one outcome gives a POVM, and this does not increase the average error. Applying the Hayashi–Nagaoka inequality $I - (S+T)^{-1/2} S (S+T)^{-1/2} \le (1 + c)(I - S) + (2 + c + c^{-1}) T$ with $c = 1$ yields error at most $2\operatorname{Tr}((I - \Upsilon_m)\sigma_{C_m}) + 4\sum_{k \neq m} \operatorname{Tr}(\Upsilon_k \sigma_{C_m})$; the gentle operator lemma bounds the first expectation by $2(\varepsilon + 2\sqrt{\varepsilon})$, while independence and (b)–(c) bound each cross-term expectation by $d/D$.

## Depends on

- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Trace norm and trace distance](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Trace norm and trace distance](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Sources

- A. Winter, *Coding theorem and strong converse for quantum channels*, IEEE Trans. Inform. Theory 45 (1999), 2481–2485, Lemma 9. <https://doi.org/10.1109/18.796385>
- T. Ogawa and H. Nagaoka, *Making good codes for classical-quantum channel coding via quantum hypothesis testing*, IEEE Trans. Inform. Theory 53 (2007), 2261–2266, Lemma 5. <https://doi.org/10.1109/TIT.2007.896874>
- M.-H. Hsieh, I. Devetak and A. Winter, *Entanglement-assisted capacity of quantum multiple-access channels*, IEEE Trans. Inform. Theory 54 (2008), 3078–3090, Lemma 2. <https://doi.org/10.1109/TIT.2008.924726>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Lemmas 9.4.2 and 16.3.1. <https://doi.org/10.1017/9781316809976>

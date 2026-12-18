# Devetak and Cai–Winter–Yeung: the private classical capacity of a quantum channel

Devetak, and independently Cai, Winter and Yeung, characterized the private classical capacity of a memoryless quantum channel as the regularized maximum, over classical-quantum input ensembles, of the Holevo information to the receiver minus that to the environment.

**Theorem (Devetak, 2005; Cai–Winter–Yeung, 2004).** Let $\mathcal{N}_{A \to B}$ be a quantum channel between finite-dimensional systems, used memorylessly as $\mathcal{N}^{\otimes n}$, with Stinespring isometry $V : A \to B \otimes E$ and complementary channel $\mathcal{N}^c_{A \to E}$. For a finite ensemble $\{p_x, \rho_x\}$ of states on $A$, let $\sigma_{XBE} = \sum_x p_x |x\rangle\langle x| \otimes V\rho_x V^{\dagger}$, and define the private information $P^{(1)}(\mathcal{N}) = \sup_{\{p_x, \rho_x\}} \bigl(I(X : B)_\sigma - I(X : E)_\sigma\bigr)$, in bits. An $(n, M, \varepsilon)$ private code consists of states $\rho_m$ on $A^n$ for messages $m \in [M]$, a decoding measurement $\{\Lambda_m\}$ on $B^n$, and a state $\omega_{E^n}$ such that for every $m$:

- (Error.) $\mathrm{tr}\bigl(\Lambda_m \mathcal{N}^{\otimes n}(\rho_m)\bigr) \ge 1 - \varepsilon$.
- (Leakage.) $\bigl\|(\mathcal{N}^c)^{\otimes n}(\rho_m) - \omega_{E^n}\bigr\|_1 \le \varepsilon$, so the environment's state is nearly independent of the message.

A rate $R$ is achievable if for every $\varepsilon > 0$ and all sufficiently large $n$ there is an $(n, \lceil 2^{nR} \rceil, \varepsilon)$ private code. The private classical capacity $P(\mathcal{N})$, the supremum of achievable rates, equals

$$
P(\mathcal{N}) = \lim_{n \to \infty} \frac{1}{n} P^{(1)}\bigl(\mathcal{N}^{\otimes n}\bigr).
$$

## Expansion

Achievability uses random codes for the classical-quantum channel $x \mapsto \mathcal{N}(\rho_x)$ at rate about $I(X:B)$. The codewords are partitioned into subcodes of rate about $I(X:E)$, so that averaging over a subcode makes the environment's state nearly independent of the message. This uses the covering lemma, a form of privacy amplification against quantum side information, while Bob decodes with the packing lemma. The converse combines Fano's inequality, the leakage condition, continuity of entropy and data processing. Regularization is needed because $P^{(1)}$ is not additive in general. Devetak's coherent version of these private codes gives one proof of the achievability part of the quantum capacity theorem. That theorem is the linked Lloyd–Shor–Devetak page and is not a claim of this node.

Key unstated prerequisites needed before this node is ready for formalization:

- Classical-quantum states, Holevo information and the packing lemma.
- The quantum covering lemma and privacy amplification against quantum side information.
- Complementary channels, the weak converse via Fano's inequality, and continuity of entropy for the leakage term.

## Depends on

- [Complementary channel and coherent-information representation](coherent-information-and-complementary-channel.md)
- [Mutual information of a classical-quantum state](../classical-quantum-information/classical-quantum-mutual-information.md)
- [Lloyd–Shor–Devetak (LSD) quantum capacity theorem](lloyd-shor-devetak-quantum-capacity-theorem.md)

## Proof depends on

- [Complementary channel and coherent-information representation](coherent-information-and-complementary-channel.md)
- [Mutual information of a classical-quantum state](../classical-quantum-information/classical-quantum-mutual-information.md)
- [Gentle operator lemma and quantum packing lemma](gentle-operator-lemma-and-packing-lemma.md)

## Sources

- I. Devetak, “The Private Classical Capacity and Quantum Capacity of a Quantum Channel”, *IEEE Transactions on Information Theory* 51(1) (2005), 44–55, [doi:10.1109/tit.2004.839515](https://doi.org/10.1109/tit.2004.839515) (the private capacity theorem with its random-coding achievability and converse, and its coherent version for the quantum capacity).
- N. Cai, A. Winter and R. W. Yeung, “Quantum privacy and quantum wiretap channels”, *Problems of Information Transmission* 40(4) (2004), 318–336, [doi:10.1007/s11122-005-0002-x](https://doi.org/10.1007/s11122-005-0002-x) (the independent capacity theorem for the quantum wiretap channel, which gives the private capacity formula).

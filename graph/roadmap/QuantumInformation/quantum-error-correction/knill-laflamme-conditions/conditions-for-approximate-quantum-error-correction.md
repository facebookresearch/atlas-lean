# Conditions for approximate quantum error correction

Let $P$ be the orthogonal projector onto a code in a finite-dimensional complex Hilbert space $H$, given by an isometry $V$ from a nonzero finite-dimensional complex Hilbert space $L$ of logical states with $VV^{*} = P$, let $\mathcal E(\tau) = V\tau V^{*}$ be the encoding channel, and let $\mathcal N(\rho) = \sum_i E_i\rho E_i^{*}$ be a noise [channel](../../quantum-operations/quantum-channel.md) on $H$ with finitely many Kraus operators $E_i$; let $(|i\rangle)$ be an orthonormal basis of a finite-dimensional complex Hilbert space $K$ with one vector for each Kraus operator. The code is *$\varepsilon$-correctable* under $\mathcal N$ if some recovery channel $\mathcal R$ from operators on $H$ to operators on $L$ has $d(\mathcal R\mathcal N\mathcal E,\mathrm{id}_L)\le\varepsilon$, with $d$ the [worst-case Bures distance](entanglement-fidelity-and-bures-distance-between-channels.md).

**Theorem.**

1. The code is $\varepsilon$-correctable under $\mathcal N$ if and only if there are a density operator $\lambda = (\lambda_{ij})$ and operators $B_{ij}$ on $H$ with $P E_i^{*} E_j P = \lambda_{ij} P + P B_{ij} P$ for all $i, j$ and $d(\Lambda+\mathcal B,\Lambda)\le\varepsilon$, where, for operators $\tau$ on $L$, $\Lambda(\tau) = \sum_{i,j}\lambda_{ij}\operatorname{Tr}(\tau)\,|j\rangle\langle i|$ and $(\Lambda+\mathcal B)(\tau) = \Lambda(\tau) + \sum_{i,j}\operatorname{Tr}(V\tau V^{*}B_{ij})\,|j\rangle\langle i|$.
2. For $\varepsilon = 0$ the condition of item 1 is $P E_i^{*}E_jP = \lambda_{ij}P$ for all $i, j$, the [Knill–Laflamme conditions](is-correctable-iff-knill-laflamme.md).
3. For every state $\sigma$ on $L$, the coefficients $\lambda_{ij} = \operatorname{Tr}(V\sigma V^{*}E_i^{*}E_j)$, with $B_{ij} = PE_i^{*}E_jP - \lambda_{ij}P$, give a value of $d(\Lambda+\mathcal B,\Lambda)$ at most twice the least $\varepsilon$ for which the code is $\varepsilon$-correctable.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Finite-family Kraus linear map](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/kraus/kraus-linear-map.md)
- [Entanglement fidelity and Bures distance between quantum channels](entanglement-fidelity-and-bures-distance-between-channels.md)
- [The Knill–Laflamme conditions](is-correctable-iff-knill-laflamme.md)

## Proof depends on

- [Complementary channel and coherent-information representation](../../quantum-shannon-theory/quantum-channel-capacities/coherent-information-and-complementary-channel.md)
- [Kraus form of a complementary channel](kraus-form-of-a-complementary-channel.md)
- [Optimal recovery and the complementary channels](optimal-recovery-and-the-complementary-channels.md)
- [Recovery within twice the distance of the complementary channel to its projection](recovery-within-twice-the-complementary-distance.md)
- [Extremal values and multiplicativity of fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/fidelity-extremal-values-and-multiplicativity.md)
- [Linear equivalence between matrix maps and Choi matrices](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/choi/choi-matrix-equiv.md)

## Expansion

A good expansion adds pages, with locators where the source gives them, for the reformulation of $\varepsilon$-correctability through the complementary channel of the encoded noise, by which the code is $\varepsilon$-correctable exactly when $d(\widehat{\mathcal N\mathcal E}, \tau \mapsto \operatorname{Tr}(\tau)\,\sigma') \le \varepsilon$ for some state $\sigma'$ on the environment (the proof of Corollary 2, p. 3), for the identification of $\Lambda+\mathcal B$ with that complementary channel on $L$, and for the concavity of the fidelity in its second argument.

## Sources

- Cédric Bény and Ognyan Oreshkov, "General conditions for approximate quantum error correction and near-optimal recovery channels", *Physical Review Letters* 104, 120501 (2010), doi:[10.1103/PhysRevLett.104.120501](https://doi.org/10.1103/PhysRevLett.104.120501) (not read; unverified); read in arXiv:0907.5391v4, <https://arxiv.org/abs/0907.5391v4>, whose equation numbers and page numbers are used: p. 3, Definition 1, Corollary 2 with Eq. (6) and its proof, the paragraph on the Knill–Laflamme conditions, and the guesses $\lambda_{ij} = \operatorname{Tr}(\sigma E_i^{\dagger} E_j)$ after Corollary 2. The source supplies the base statement; the order $|j\rangle\langle i|$ of the outer products in $\Lambda$ and $\Lambda+\mathcal B$, where the source writes $|i\rangle\langle j|$, and the encoded state $V\sigma V^{*}$ in item 3 are derived here.

# Bennett–Devetak–Harrow–Shor–Winter: the quantum reverse Shannon theorem

The quantum reverse Shannon theorem states that a quantum channel can be simulated on arbitrary inputs, with vanishing diamond-norm error, by forward classical communication at its entanglement-assisted classical capacity, given entanglement of a suitable form; on a fixed i.i.d. source, ebits suffice.

**Theorem (Bennett–Devetak–Harrow–Shor–Winter, 2014).** Let $\mathcal{N} : L(\mathcal{H}_A) \to L(\mathcal{H}_B)$ be a quantum channel between finite-dimensional systems. For a state $\rho$ on $A$ with purification $\phi_\rho$ on $A'A$, write $I(\rho, \mathcal{N}) = I(A' : B)$ evaluated on $(\mathrm{id}_{A'} \otimes \mathcal{N})(\phi_\rho)$, in bits. The entanglement-assisted classical capacity is $C_E(\mathcal{N}) = \max_\rho I(\rho, \mathcal{N})$. Rates count bits of forward classical communication per channel use.

1. (Arbitrary inputs.) For every $R > C_E(\mathcal{N})$ and $\varepsilon > 0$, for all sufficiently large $n$ there is a protocol in which the sender and receiver share an entanglement resource (in general an entanglement-embezzling state, or another resource supplying sufficient entanglement spread), the sender sends $\lceil nR \rceil$ classical bits, and the resulting channel $\mathcal{S}_n$ from $A^n$ to $B^n$ satisfies $\|\mathcal{S}_n - \mathcal{N}^{\otimes n}\|_\diamond \le \varepsilon$. Conversely, for $R < C_E(\mathcal{N})$ no such protocols exist with $\varepsilon \to 0$, whatever the shared entanglement.
2. (Fixed i.i.d. source.) Fix a state $\rho$ on $A$. For every $R > I(\rho, \mathcal{N})$ and $\varepsilon > 0$, for all sufficiently large $n$ there is a protocol using $\lceil nR \rceil$ classical bits and a sufficient number, linear in $n$, of maximally entangled qubit pairs (ebits) such that the simulated channel $\mathcal{S}_n$ satisfies $\bigl\|(\mathrm{id}_{A'^n} \otimes \mathcal{S}_n)(\phi_\rho^{\otimes n}) - (\mathrm{id}_{A'^n} \otimes \mathcal{N}^{\otimes n})(\phi_\rho^{\otimes n})\bigr\|_1 \le \varepsilon$. This guarantee concerns the single input $\phi_\rho^{\otimes n}$ and is not a diamond-norm guarantee.

## Expansion

For a fixed i.i.d. source, the channel's Stinespring dilation is simulated by entanglement-assisted state splitting combined with measurement compression. The sender applies the isometry locally and transfers the output share to the receiver using classical communication at rate $I(A':B)$ and ebits. For arbitrary inputs, a post-selection (de Finetti) argument reduces the diamond-norm error on all inputs to the error on a universal input, up to a polynomial factor. But the inputs that are not i.i.d. need entanglement spread across many Schmidt spectra at once, which maximally entangled states do not provide; embezzling states supply it. The converse follows from the BSST theorem: a simulation at rate $R$ together with entanglement-assisted coding over the simulated channel would send classical information at rate above $R$ through $R$ bits of communication with entanglement.

Key unstated prerequisites needed before this node is ready for formalization:

- The diamond norm on channels, and fidelity or trace-distance guarantees on a fixed purified input.
- Entanglement-assisted classical capacity (the BSST theorem) and quantum mutual information.
- Quantum state splitting and measurement compression for i.i.d. sources.
- Post-selection (de Finetti) reductions for permutation-covariant channels, and embezzling states.

## Depends on

- [Bennett–Shor–Smolin–Thapliyal (BSST) entanglement-assisted capacity theorem](bennett-shor-smolin-thapliyal-entanglement-assisted-capacity.md)
- [Diamond norm (completely bounded trace norm) of linear superoperators](diamond-norm-of-linear-maps.md)

## Proof depends on

- [Bennett–Shor–Smolin–Thapliyal (BSST) entanglement-assisted capacity theorem](bennett-shor-smolin-thapliyal-entanglement-assisted-capacity.md)
- [Diamond norm (completely bounded trace norm) of linear superoperators](diamond-norm-of-linear-maps.md)

## Sources

- C. H. Bennett, I. Devetak, A. W. Harrow, P. W. Shor and A. Winter, “The Quantum Reverse Shannon Theorem and Resource Tradeoffs for Simulating Quantum Channels”, *IEEE Transactions on Information Theory* 60(5) (2014), 2926–2959, [doi:10.1109/tit.2014.2309968](https://doi.org/10.1109/tit.2014.2309968) (the quantum reverse Shannon theorem for arbitrary inputs with embezzling-state assistance, and its tensor-power-source version with maximally entangled assistance, stated in the introduction and proved in the body).

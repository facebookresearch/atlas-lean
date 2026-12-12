# Asymptotic reversibility of pure-state entanglement under LOCC (BBPS theorem)

For every bipartite pure state $|\psi\rangle \in \mathcal{H}_A \otimes \mathcal{H}_B$, entanglement distillation and entanglement dilution are asymptotically reversible under LOCC with common optimal rate equal to the von Neumann entropy of the reduced state: $E_D(|\psi\rangle\langle\psi|) = E_C(|\psi\rangle\langle\psi|) = S(\rho_A^\psi)$.

Let $\mathcal{H}_A, \mathcal{H}_B$ be finite-dimensional complex Hilbert spaces of positive dimensions and let $|\psi\rangle \in \mathcal{H}_A \otimes \mathcal{H}_B$ be a unit vector with reduced density operator $\rho_A^\psi = \operatorname{Tr}_B(|\psi\rangle\langle\psi|)$.

(Bennett–Bernstein–Popescu–Schumacher 1996; Nielsen–Chuang 2010, Section 12.5.2; Wilde 2017, Section 19.4, Theorem 19.4.1)

$$
E_D\bigl(|\psi\rangle\langle\psi|\bigr) = E_C\bigl(|\psi\rangle\langle\psi|\bigr) = S\bigl(\rho_A^\psi\bigr)
$$

(in ebits per copy, base-$2$ logarithm). Thus pure bipartite entanglement is asymptotically quantified by a single scalar functional $S(\rho_A^\psi)$: $n$ copies of $|\psi\rangle$ can be converted reversibly by LOCC into $n S(\rho_A^\psi) \pm o(n)$ ebits with vanishing trace-distance error, and consequently into $n (S(\rho_A^\psi)/S(\rho_A^\phi)) \pm o(n)$ copies of any other entangled pure state $|\phi\rangle$ with $S(\rho_A^\phi) > 0$.

## Proof sketch

For concentration ($E_D(|\psi\rangle\langle\psi|) \ge S(\rho_A^\psi)$), project $|\psi\rangle^{\otimes n}$ onto the type-class subspaces of its Schmidt basis (each type class of empirical distribution $t$ has uniform Schmidt coefficients within the class, yielding an exact maximally entangled state of dimension equal to the multinomial coefficient $|T_t| = 2^{n H(t) - O(\log n)}$); by the law of large numbers, typical types occur with total probability $1 - o(1)$ and entropy $H(t) \ge S(\rho_A^\psi) - \delta$. For dilution ($E_C(|\psi\rangle\langle\psi|) \le S(\rho_A^\psi)$), project $|\psi\rangle^{\otimes n}$ onto its $\delta$-typical Schmidt subspace of dimension at most $2^{n(S(\rho_A^\psi)+\delta)}$ (which retains overlap $1 - o(1)$) and apply Nielsen's majorization theorem to convert $\Phi_{2^{\lceil n(S+\delta) \rceil}}$ deterministically into the normalized typical-subspace truncation. Finally, $E_D \le E_{\mathrm{sq}} \le E_C$ with $E_{\mathrm{sq}}(|\psi\rangle\langle\psi|) = S(\rho_A^\psi)$ forces $E_D = E_C = S(\rho_A^\psi)$.

## Depends on

- [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)

## Proof depends on

- [Typical subspace](../typical-subspace.md)
- [Nielsen's majorization theorem for pure-state LOCC transformations](nielsen-majorization-theorem-for-pure-state-locc.md)
- [Squashed entanglement: additivity, monogamy and faithfulness](squashed-entanglement.md)

## Sources

- C. H. Bennett, H. J. Bernstein, S. Popescu and B. Schumacher, *Concentrating partial entanglement by local operations*, Phys. Rev. A 53 (1996), 2046–2052, Section III. <https://doi.org/10.1103/PhysRevA.53.2046>
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (10th anniversary ed.), Cambridge University Press, 2010, Section 12.5.2.
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Section 19.4, Theorem 19.4.1. <https://doi.org/10.1017/9781316809976>

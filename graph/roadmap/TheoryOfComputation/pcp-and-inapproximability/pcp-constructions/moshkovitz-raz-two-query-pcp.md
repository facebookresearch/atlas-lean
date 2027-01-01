# Moshkovitz–Raz theorem: two-query projection PCPs with subconstant error and near-linear length

The $\mathsf{NP}$-complete language $\mathrm{3SAT}$ admits a two-query projection PCP verifier with subconstant soundness error and proof length almost linear in the formula size, yielding near-linear reductions from $\mathrm{3SAT}$ to projection Label Cover with vanishing error.

**Theorem (Moshkovitz and Raz, 2008/2010).** There exists a universal constant $\beta > 0$ such that for every error parameter $\varepsilon = \varepsilon(n) \ge (\log n)^{-\beta}$ (in particular, $\varepsilon(n)=(\log n)^{-a}$ for $0<a\le\beta$), $\mathrm{3SAT}$ on formulas of size $n$ admits a two-query projection PCP verifier (equivalently, a polynomial-time reduction mapping a $\mathrm{3SAT}$ formula of size $n$ to a projection Label Cover instance) with:

- completeness $1$ and soundness error at most $\varepsilon(n)$;
- alphabet $\Sigma$ of size $|\Sigma| = 2^{\mathrm{poly}(1/\varepsilon)}$ (answer size $\mathrm{poly}(1/\varepsilon)$ bits, so $|\Sigma| \le \mathrm{poly}(n)$ whenever $\varepsilon \ge (\log n)^{-\beta}$);
- proof size $n^{1 + o(1)} \cdot \mathrm{poly}(1/\varepsilon)$ (randomness $(1 + o(1))\log_2 n + O(\log(1/\varepsilon))$).

For an arbitrary language $L \in \mathsf{NP}$, the same two-query projection PCP parameters hold with $n$ denoting the size of the reduced $\mathrm{3SAT}$ instance (rather than the input length of $L$, since the Cook–Levin reduction incurs a polynomial blowup).

## Depends on

- [Probabilistically checkable proofs](../../complexity-classes/time-and-space-complexity-classes/pcp.md)
- [Label Cover (projection games)](../two-prover-games-and-parallel-repetition/label-cover-projection-games.md)

## Proof depends on

None.

## Expansion

Here $n$ denotes the size of the input $\mathrm{3SAT}$ formula. Formalize decodable PCPs (dPCPs) and two-query projection PCP verifiers parameterized by completeness, soundness $\varepsilon$, randomness $r$, and alphabet size $|\Sigma|$. Construct the Moshkovitz–Raz algebraic pipeline: (1) robust low-degree tests (plane-versus-point and manifold-versus-point tests over $\mathbb{F}_q^m$) and almost-linear-size dPCPs with subconstant soundness error; (2) the low-error algebraic composition theorem composing an outer projection PCP with an inner constant-size dPCP while preserving near-linear size and two queries; and (3) final alphabet reduction and degree-regularization yielding proof length $n^{1+o(1)} \mathrm{poly}(1/\varepsilon)$ and soundness $\varepsilon$.

## Sources

- D. Moshkovitz and R. Raz, "Two-query PCP with subconstant error", *Journal of the ACM* 57(5) (2010), Article 29, Section 1 (conference version: *FOCS 2008*, 314–323); preprint ECCC TR08-071, Section 1.4.

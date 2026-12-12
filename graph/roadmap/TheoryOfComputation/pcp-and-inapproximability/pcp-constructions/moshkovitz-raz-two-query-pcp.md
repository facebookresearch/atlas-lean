# Moshkovitz–Raz theorem: two-query projection PCPs with subconstant error and near-linear length

Every language in $\mathsf{NP}$ has a two-query projection PCP verifier with subconstant soundness error and proof length almost linear in the instance size, yielding near-linear reductions to Label Cover with vanishing error.

**Theorem (Moshkovitz and Raz, 2008/2010).** There exists a universal constant $\beta > 0$ such that for every language $L \in \mathsf{NP}$ and every error parameter $\varepsilon = \varepsilon(n) \ge (\log n)^{-\beta}$ (in particular, $\varepsilon(n) = 1/\mathrm{polylog}(n)$), $L$ admits a two-query projection PCP verifier (equivalently, a polynomial-time reduction from $3$-SAT of size $n$ to Label Cover / projection games) with:

- completeness $1$ and soundness error at most $\varepsilon(n)$;
- alphabet size $\Sigma$ satisfying $|\Sigma| = 2^{\mathrm{poly}(1/\varepsilon)}$ (which remains polynomial in $n$ for $\varepsilon \ge (\log n)^{-\beta}$);
- proof size $n^{1 + o(1)} \cdot \mathrm{poly}(1/\varepsilon)$ (randomness $(1 + o(1))\log_2 n + O(\log(1/\varepsilon))$).

## Depends on

- [The PCP theorem: NP = PCP(O(log n), O(1))](../pcp-theorem.md)
- [Gap 3SAT is NP-hard](gap-3sat-is-np-hard.md)
- [Incidence reduction from binary CSPs to Label Cover](../two-prover-games-and-parallel-repetition/incidence-reduction-from-binary-csps-to-label-cover.md)

## Proof depends on

- [The PCP theorem: NP = PCP(O(log n), O(1))](../pcp-theorem.md)
- [Incidence reduction from binary CSPs to Label Cover](../two-prover-games-and-parallel-repetition/incidence-reduction-from-binary-csps-to-label-cover.md)

## Expansion

Formalize two-query projection PCP verifiers (equivalently, Label Cover instances with projection constraints) parameterized by completeness, soundness $\varepsilon$, randomness $r$, and alphabet size $|\Sigma|$. Construct the Moshkovitz–Raz pipeline: (1) decodable PCPs (dPCPs) and robust low-degree tests (plane-versus-point and manifold-versus-point tests over $\mathbb{F}_q^m$) with subconstant soundness error; (2) the low-error algebraic composition theorem composing an outer projection PCP with an inner constant-size dPCP while preserving near-linear size and two queries; and (3) final alphabet reduction and degree-regularization yielding proof length $n^{1+o(1)} \mathrm{poly}(1/\varepsilon)$ and soundness $\varepsilon$.

## Sources

- D. Moshkovitz and R. Raz, "Two-query PCP with subconstant error", *Journal of the ACM* 57(5) (2010), Article 29 (conference version: *FOCS 2008*, 314–323).

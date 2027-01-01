# Chen–Lyu–Williams: almost-everywhere ACC0 lower bounds for E^NP

There is a function $f \in \mathrm{E}^{\mathrm{NP}} = \mathrm{DTIME}^{\mathrm{NP}}[2^{O(n)}]$ such that for every $d, m$, every sufficiently large input length $n$, and every $\varepsilon = o(1)$, no $\mathrm{AC}^0[m]$ circuit of depth $d$ and size $2^{n^{\varepsilon}}$ agrees with $f$ on more than a $\frac{1}{2} + 2^{-n^{\varepsilon}}$ fraction of inputs. In particular $\mathrm{E}^{\mathrm{NP}} \not\subseteq \mathrm{i.o.}\text{-}\mathrm{ACC}^0$. More generally, Chen–Lyu–Williams prove two general transfers for typical circuit classes $\mathcal{C}$:

1. **Almost-everywhere worst-case hardness (Theorem 1.1):** There are universal constants $\varepsilon \in (0, 1)$ and $K \ge 1$ such that for every nondecreasing time-constructible function $s(n)$ with $n \le s(n) \le 2^{\varepsilon n}$ for all $n$, if $\mathrm{Gap\text{-}UNSAT}$ on $\mathrm{AND} \circ \mathrm{OR} \circ \mathcal{C}$ circuits of size $s(n)^K$ can be solved deterministically in $2^n / n^{\omega(1)}$ time, then there is a function in $\mathrm{E}^{\mathrm{NP}}$ that has no $\mathcal{C}$-circuits of size $s(n/2)$ for every sufficiently large $n$.
2. **Almost-everywhere average-case hardness (Theorem 1.2):** If there exists $\varepsilon > 0$ such that $\mathrm{CAPP}$ on $2^{n^\varepsilon}$-size $\mathrm{AND}_4 \circ \mathcal{C}$ circuits can be solved deterministically in $2^{n - n^\varepsilon}$ time, then there exist $L \in \mathrm{E}^{\mathrm{NP}}$ and a constant $\delta > 0$ such that for every sufficiently large $n$, $L_n$ cannot be $(1/2 + 2^{-n^{\delta}})$-approximated by $\mathcal{C}$-circuits of size $2^{n^{\delta}}$.

The two problems are those of §1.1 of the source. **Gap-UNSAT**: tell a circuit on $n$ inputs that accepts nothing from one that accepts at least one third of the $2^n$ assignments; the page linked below treats the threshold one half. **CAPP**: for a circuit $C$ of size $S$, approximate the accepted fraction of all assignments with additive tolerance $1/S$.

## Proof sketch

Replace diagonalization against nondeterministic time by a constructive version of the Fortnow-Santhanam nondeterministic time hierarchy: for every weak nondeterministic algorithm (with smaller running time and short witnesses), a refuter algorithm constructs, at every large input length, inputs on which it fails to decide the hard language. Combining this refuter with the non-trivial derandomization (to check guessed succinct witnesses) yields an almost-everywhere worst-case hard function in $\mathrm{E}^{\mathrm{NP}}$; an XOR lemma based on approximate linear sums, together with PCPs of proximity, extends the bound to the average case.

## Depends on

- [Infinitely-often versus almost-everywhere circuit lower bounds](almost-everywhere-lower-bound.md)
- [Exact non-trivial SAT implies half-density Gap-UNSAT](nontrivial-circuit-analysis.md)

## Proof depends on

- [Murray–Williams: NQP is not contained in ACC0](murray-williams-nqp-acc.md)

## Sources

- L. Chen, X. Lyu, R. Williams, "Almost-everywhere circuit lower bounds from non-trivial derandomization", FOCS (2020), [ECCC TR20-150](https://eccc.weizmann.ac.il/report/2020/150/), §1.1.
- L. Chen, R. Williams, "Stronger connections between circuit analysis and circuit lower bounds, via PCPs of proximity", CCC (2019).
- L. Chen, H. Ren, "Strong average-case circuit lower bounds from non-trivial derandomization", STOC (2020); SIAM Journal on Computing 51 (2022).
- L. Fortnow, R. Santhanam, "New non-uniform lower bounds for uniform classes", CCC (2016).

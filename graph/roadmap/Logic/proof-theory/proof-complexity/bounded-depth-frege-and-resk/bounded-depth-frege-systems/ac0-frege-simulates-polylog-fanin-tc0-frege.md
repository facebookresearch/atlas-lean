# AC$^0$-Frege simulation of TC$^0$-Frege proofs with polylogarithmic fan-in

Work in the $\mathrm{TC}^0$-Frege and $\mathrm{AC}^0$-Frege sequent calculi of Bonet, Domingo, Gavaldà, Maciel, and Pitassi and their [$\mathrm{AC}^0$ translation](ac0-translation-of-polylog-fanin-tc0-formulas.md).

**Theorem.** Let $\{(\Gamma_n \to \Delta_n) : n \in \mathbb{N}\}$ be a family of sequents parameterized by $n$. Suppose there exist constants $c$, $d$, and $k$ such that for all sufficiently large $n$, the sequent $\Gamma_n \to \Delta_n$ has a $\mathrm{TC}^0$-Frege proof $P_n$ of depth at most $d$ and size $O(n^c)$ (polynomial in $n$) in which every threshold connective $\mathrm{Th}_t$ and every parity connective $\oplus_b$ occurring in $P_n$ has fan-in $O((\log n)^k)$ (polylogarithmic in $n$). Then for every family of $\mathrm{AC}^0$ translations $\Gamma'_n \to \Delta'_n$ of $\Gamma_n \to \Delta_n$ (using the counting formulas $\mathrm{TH}_t$ and $\mathrm{PARITY}_b$ parameterized by $n$), there exist constants $c'$ and $d'$ such that for all sufficiently large $n$, the sequent $\Gamma'_n \to \Delta'_n$ has an $\mathrm{AC}^0$-Frege proof of depth at most $d'$ and size $O(n^{c'})$ (polynomial in $n$).

## Remarks

The source's claims beyond the statement above.

- If a $\mathrm{TC}^0$ formula $A$ has size polynomial in $n$ and all of its threshold and parity connectives have fan-in $\operatorname{polylog} n$, then every $\mathrm{AC}^0$ translation $A'$ of $A$ has size polynomial in $n$ (Bonet et al. 2004, Section 6, p. 59).
- The argument for Theorem 6.1 inspects the concrete circuits defining $\mathrm{TH}_t$ and $\mathrm{PARITY}_b$ solely while establishing Lemma 6.2; consequently, any alternative substitution replacing threshold and parity connectives of fan-in $O((\log n)^k)$ by constant-depth $\mathrm{AC}^0$ formulas that compute the same threshold and parity functions, have size polynomial in $n$ (preserving polynomial size under translation), and admit the constant-depth polynomial-size permutation proofs of Lemma 6.2 yields the same simulation (Bonet et al. 2004, Section 6, pp. 59–62).

## Expansion

Break down the inductive proof of Theorem 6.1 in Sections 5 and 6 of Bonet, Domingo, Gavaldà, Maciel, and Pitassi (2004) into its component lemmas:

- Section 5 (pp. 57–59): $\mathrm{AC}^0$-Frege equivalence substitution (Lemma 5.1), constant case split (Lemma 5.2), binary case analysis (Lemma 5.3), derivation of a tautological $\mathrm{AC}^0$-Frege formula from at most $n^2$ permutation sequents (Lemma 5.4), and truth-table proofs of size $cn^2 2^m$ for tautologies on at most $m$ variables or substituted formulas (Lemmas 5.5 and 5.6).
- Section 6 (pp. 60–65): permutation invariance of $\mathrm{TH}_t$ and $\mathrm{PARITY}_b$ for fan-in $m = (\log n)^k$ via $O(\log n)$ metavariables along two paths in the $\mathrm{SUM}$ tree (Lemma 6.2), equivalence $A' \to A''$ of any two $\mathrm{AC}^0$ translations of the same $\mathrm{TC}^0$ formula (Lemma 6.3), the four threshold-rule simulation sequents for $\mathrm{TH}_t$ (Lemma 6.4), the four parity-rule simulation sequents for $\mathrm{PARITY}_b$ (Lemma 6.5), and the line-by-line simulation of initial sequents and inference rules (pp. 63–64).

## Depends on

- [AC$^0$ translation of polylogarithmic-fan-in TC$^0$ formulas](ac0-translation-of-polylog-fanin-tc0-formulas.md)
- [TC$^0$-Frege (threshold logic)](tc0-frege-systems.md)
- [Bounded-depth Frege proofs](bounded-depth-frege-proofs.md)

## Proof depends on

- Preliminary $\mathrm{AC}^0$-Frege substitution, case-analysis, permutation-derivation, and small-variable truth-table lemmas (Bonet et al. 2004, Section 5, Lemmas 5.1–5.6, pp. 57–59).
- Permutation invariance of $\mathrm{TH}_t$ and $\mathrm{PARITY}_b$, equivalence of $\mathrm{AC}^0$ translations $A' \to A''$, and simulation sequents for the threshold and parity introduction rules (Bonet et al. 2004, Section 6, Lemmas 6.2–6.5, pp. 60–65).

## Sources

- M. L. Bonet, C. Domingo, R. Gavaldà, A. Maciel, T. Pitassi, ["Non-automatizability of bounded-depth Frege proofs"](https://www.cs.upc.edu/~bonet/revistas/computational_complexity2.pdf), *Computational Complexity* 13 (2004), 47–68, doi:10.1007/s00037-004-0183-5 (author's copy of the published article): Section 3, Definitions 3.2–3.3, p. 54; Section 5, Lemmas 5.1–5.6, pp. 57–59; Section 6, Theorem 6.1, Lemmas 6.2–6.5 and proof, pp. 59–65. Note that Theorem 6.1 parameterizes both the proof-size bounds and the polylogarithmic fan-in bound by the family parameter $n$, rather than by $\operatorname{size}(\Gamma_n \to \Delta_n)$ as in Definition 3.2, and that the statement above makes explicit that the asymptotic bounds apply for sufficiently large $n$ (as in Lemma 6.2, p. 62).

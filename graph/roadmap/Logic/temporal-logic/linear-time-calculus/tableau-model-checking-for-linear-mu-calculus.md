# Soundness, completeness and complexity of tableau model checking for the linear-time μ-calculus

Let $\mathcal{T} = (\mathcal{S}, \to)$ be a finite transition system with $n = |\mathcal{S}| \ge 1$ states and valuation $\mathcal{W}$, let $s_0 \in \mathcal{S}$, and let $\varphi_0$ be a closed, uniquely bound, guarded linear-time μ-calculus formula in positive normal form of syntactic size $m \ge 1$ with strong and weak nexttime operators $\bigcirc, \odot$ (on a total transition system every maximal run is infinite, $\bigcirc$ and $\odot$ coincide, and $s_0 \models \varphi_0$ agrees with [linear μ-calculus model checking on a finite Kripke structure](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-the-linear/linear-mu-model-check.md)). Under the [tableau system for local model checking of the linear-time μ-calculus](tableau-system-for-linear-mu-model-checking.md):

1. (*Uniqueness and finiteness.*) There is a unique tableau rooted at $s_0 \vdash \varphi_0$, and it is finite; every root-to-leaf path has length $O(n \cdot 2^{m^3})$ (with at most $n \cdot 2^m$ distinct sequents and at most $2^{m^3}$ distinct $\mathit{Int}$ relations).
2. (*Soundness and completeness.*) Every maximal run of $\mathcal{T}$ starting at $s_0$ satisfies $\varphi_0$ ($s_0 \models \varphi_0$) if and only if the unique tableau rooted at $s_0 \vdash \varphi_0$ is successful.
3. (*Space complexity.*) Deciding whether $s_0 \not\models \varphi_0$ by nondeterministically guessing a path to an unsuccessful terminal and maintaining only the current sequent and, from the companion onward, the highest unfolded variable for each formula pair in $\mathit{Int}$ runs in nondeterministic space $O(m^3 + \log n)$ (or $O(m^4 + \log n)$ storing the full $\mathit{Int}$ relation).

Degenerate cases are included: when $s_0$ has no $\to$-successor, the sole maximal run from $s_0$ has length $1$ and termination occurs directly at terminal types (i)-(iv); when $\mathcal{T}$ is total, terminal types (ii) and (iii) never arise.

## Depends on

- [Tableau system for local model checking of the linear-time μ-calculus](tableau-system-for-linear-mu-model-checking.md)
- [Linear μ-calculus model checking on a finite Kripke structure](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-the-linear/linear-mu-model-check.md)

## Proof depends on

- [The μ unfolding](sat-mu-unfold.md)
- [The ν unfolding](sat-nu-unfold.md)
- [Closed formulas do not depend on the environment](sat-closed-env.md)

## Remarks

The source's claims beyond the statement above. Bradfield, Esparza and Mader state in Section 6 (p. 108) that additional optimizations from R. Kaivola, *A simple decision method for the linear time mu-calculus*, STRICT 1995 (not read; unverified), reduce the nondeterministic space bound further to $O(m^2 \log m + \log n)$, giving deterministic algorithms in $2^{O(m^2 \log m + \log n)}$ space and time, or $O(f)$ space and $O(2^f)$ time for $f \in O((m^2 \log m + \log n)^2)$.

## Sources

- J. Bradfield, J. Esparza and A. Mader, "An effective tableau system for the linear time μ-calculus", in *Automata, Languages and Programming (ICALP 1996)*, Lecture Notes in Computer Science 1099, Springer, 1996, pp. 98-109, [doi:10.1007/3-540-61440-0_120](https://doi.org/10.1007/3-540-61440-0_120); read in the [institutional open copy](https://ris.utwente.nl/ws/files/22118053/effective_Bradfield.pdf), Lemma 3 (p. 101), Proposition 6 (p. 103), Definitions 7 and 9 and Proposition 8 (pp. 105, 107), Theorems 10, 11 and 12 (p. 107; Theorems 11 and 12 are presented with proof sketches, with full proofs deferred to the technical report version of the paper (not read; unverified)), and Section 6 (p. 108).

# Fishburn's characterization of approval voting

Approval voting is the only choice correspondence on approval ballots that is neutral, consistent across electorates, faithful on single voters, and returns every alternative when approvals cancel out.

**Setting.** Let $A$ be finite with $m=|A|\ge 2$. A ballot is a nonempty subset $B\subseteq A$. A profile is a vector $\mathbf{n}=(n_B)_B$ of nonnegative integers, not all zero, indexed by ballots. The approval score is $\mathrm{ap}(a;\mathbf{n})=\sum_{B\ni a}n_B$. A correspondence $f$ maps each profile to a nonempty subset of $A$.

- Neutrality: relabeling alternatives relabels the output.
- Consistency: if $f(\mathbf{n})\cap f(\mathbf{n}')\neq\emptyset$ then $f(\mathbf{n}+\mathbf{n}')=f(\mathbf{n})\cap f(\mathbf{n}')$.
- Faithfulness: if the profile consists of one voter with ballot $B$, then $f=B$.
- Cancellation: if $\mathrm{ap}(a;\mathbf{n})=\mathrm{ap}(b;\mathbf{n})$ for all $a,b\in A$, then $f(\mathbf{n})=A$.

**Theorem (Fishburn 1978).** A correspondence $f$ satisfies neutrality, consistency, faithfulness and cancellation if and only if

$$
f(\mathbf{n})=\arg\max_{a\in A}\mathrm{ap}(a;\mathbf{n})\quad\text{for every profile }\mathbf{n}.
$$

**Conventions.** Cancellation is equivalent to requiring $f=A$ whenever, for every pair $a,b$, the number of ballots containing $a$ but not $b$ equals the number containing $b$ but not $a$. Later work showed that neutrality is implied by the other three axioms.

## Depends on

None.

## Proof depends on

None.

## Sources

- Fishburn, P. C. (1978). Axioms for approval voting: direct proof. Journal of Economic Theory 19, 180-185 (original source; no verified link available).
- Related record on consistency-based characterizations of scoring-type rules: [Social Choice Scoring Functions (Young, SIAM J. Appl. Math. 1975)](https://doi.org/10.1137/0128067).

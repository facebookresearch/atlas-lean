# Muller–Satterthwaite Theorem

On strict preferences over at least three alternatives, every onto and Maskin monotonic social choice function is a dictatorship.

## Statement

Let $A$ be a finite set of alternatives with $\lvert A\rvert\ge 3$, let $N=\{1,\dots,n\}$ with $n\ge 1$, and let $f\colon\mathcal{L}(A)^N\to A$ be a social choice function on strict preference profiles. If $f$ is onto and Maskin monotonic (strongly positively associated), then $f$ is dictatorial: there is an agent $d$ such that $f(P)$ is the top alternative of $P_d$ for every profile $P$.

Conversely, every dictatorial rule is onto and Maskin monotonic, so on the full domain of strict preferences with at least three alternatives these two properties characterize dictatorships.

**Proof sketch.** The argument has two steps.

1. *Maskin monotonicity implies strategy-proofness.* Suppose agent $i$ manipulates at $P$: $f(P)=a$, $f(P_i',P_{-i})=b$ and $b\,P_i\,a$. Let $P_i''$ rank $b$ first, $a$ second and the remaining alternatives in any order. From $(P_i',P_{-i})$ to $(P_i'',P_{-i})$, agent $i$'s lower contour set of $b$ grows to all of $A$ and the other agents are unchanged, so monotonicity gives $f(P_i'',P_{-i})=b$. From $P$ to $(P_i'',P_{-i})$, agent $i$'s lower contour set of $a$ is contained in $A\setminus\{b\}$ before (because $b\,P_i\,a$) and equals $A\setminus\{b\}$ after, so monotonicity gives $f(P_i'',P_{-i})=a$. This contradicts $a\ne b$, so $f$ is strategy-proof.
2. *Apply the Gibbard–Satterthwaite theorem.* The rule $f$ is strategy-proof and onto, and its range $A$ has at least three elements, so it is dictatorial.

## Depends on

- [Nash Implementation and Maskin Monotonicity](nash-implementation-and-maskin-monotonicity.md)

## Proof depends on

- [Nash Implementation and Maskin Monotonicity](nash-implementation-and-maskin-monotonicity.md)
- [Gibbard–Satterthwaite Theorem](../../gibbard-satterthwaite-theorem/gibbard-satterthwaite-general.md)
- [Maskin Monotonicity and Single-Voter Monotonicity](../../monotonicity-and-the-gibbard-satterthwaite-reduction/maskin-monotonicity-and-single-voter-monotonicity.md)

## Sources

- Eitan Muller and Mark A. Satterthwaite, "The equivalence of strong positive association and strategy-proofness", *Journal of Economic Theory* 14(2):412–418, 1977, [doi:10.1016/0022-0531(77)90140-5](https://doi.org/10.1016/0022-0531(77)90140-5).

# PR₀ clauses and the PR₀ rule

A syntactic condition modeled on propagation redundancy: each clause of the set, restricted by the witness and weakened by the redundant
clause, is already in the set.

**Definition.** Let $\Gamma$ be a set of clauses, with restrictions $\Gamma|_\tau$ and satisfaction $\tau\vDash C$ as on
[the redundancy page](propagation-and-substitution-redundancy.md). A clause $C$ is *PR₀* with respect to $\Gamma$ when some partial
assignment $\tau$ satisfies $C$, assigns every variable of $C$, and has $C\vee D\in\Gamma$ for every clause $D$ of
$\Gamma|_\tau$; in short, $C\vee\Gamma|_\tau\subseteq\Gamma$. The
*PR₀ rule* derives $\Gamma\cup\{C\}$ from $\Gamma$ when $C$ is PR₀ with respect to $\Gamma$.

## Depends on

- [Blocked, RAT, propagation-redundant and substitution-redundant clauses](propagation-and-substitution-redundancy.md)

## Proof depends on

None.

## Sources

- Sam Buss and Neil Thapen, "DRAT and propagation redundancy proofs without new variables", *Logical Methods in Computer Science* 17(2):12, 2021, doi:10.23638/LMCS-17(2:12)2021, arXiv:1909.00520v6, read in this version, whose page labels 12:N are used here: §3.1, the definition of PR₀ clauses and the PR₀ inference rule, condition (3.1), p. 12:16.

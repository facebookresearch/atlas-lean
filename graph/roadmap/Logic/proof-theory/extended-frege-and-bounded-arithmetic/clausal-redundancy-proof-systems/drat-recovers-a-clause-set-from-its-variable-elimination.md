# DRAT recovers a clause set from its elimination of a variable

A clause set can be recovered from the result of resolving out one of its variables by a short DRAT derivation that uses no
new variables.

**Lemma.** Let $\Gamma$ be a set of clauses, let $x$ be a variable, and let $\Gamma^{(x)}$ be
[the elimination of $x$ from $\Gamma$](eliminating-a-variable-from-a-clause-set.md). Then there is a DRAT derivation of $\Gamma$
from $\Gamma^{(x)}$, that is, a sequence $\Gamma_0=\Gamma^{(x)},\dots,\Gamma_m=\Gamma$ each step of which adds a clause by the
RUP or RAT rule or deletes a clause, as in
[DRAT, PR and related clausal proof systems](drat-and-pr-proof-systems.md), of size polynomial in the size of $\Gamma$, that
uses only variables of $\Gamma$.

## Depends on

- [Eliminating a variable from a clause set by resolution](eliminating-a-variable-from-a-clause-set.md)
- [DRAT, PR and related clausal proof systems](drat-and-pr-proof-systems.md)

## Proof depends on

- [Blocked, RAT, propagation-redundant and substitution-redundant clauses](propagation-and-substitution-redundancy.md)

## Expansion

- Add every clause of $\Gamma$ of the form $E\vee x$, with $x$ not in $E$, by RAT on $x$, which holds because $x$ does not
  occur yet (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1, proof of Lemma 3.6, p. 12:15).
- Then add every clause of $\Gamma$ of the form $F\vee\bar x$, with $\bar x$ not in $F$, by RAT on $\bar x$: the only clauses
  it can be resolved with are the clauses $E\vee x$ just added, and for each of them either $E\cup F$ is tautological or
  $E\vee F\in\Gamma^{(x)}$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1, proof of Lemma 3.6, pp. 12:15–12:16).
- Finally delete every clause that is not in $\Gamma$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1, proof of Lemma 3.6,
  p. 12:16).

## Sources

- Sam Buss and Neil Thapen, "DRAT and propagation redundancy proofs without new variables", *Logical Methods in Computer Science* 17(2):12, 2021, doi:10.23638/LMCS-17(2:12)2021, arXiv:1909.00520v6, read in this version, whose page labels 12:N are used here: §3.1, Lemma 3.6 with its proof, pp. 12:15–12:16.

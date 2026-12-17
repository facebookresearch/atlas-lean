# Eliminating a variable from a clause set by resolution

Resolving a clause set on one variable in every possible way and dropping the clauses that mention that variable gives a
clause set without it.

**Definition.** Let $\Gamma$ be a set of clauses, in the sense of [the redundancy page](propagation-and-substitution-redundancy.md),
and let $x$ be a variable. Then $\Gamma^{(x)}$ consists of the clauses of $\Gamma$ in which neither $x$ nor $\bar x$ occurs,
and of the clauses $E\vee F$ obtained by resolving on $x$ a clause $x\vee E$ of $\Gamma$, where $x\notin E$, with a clause
$\bar x\vee F$ of $\Gamma$, where $\bar x\notin F$.

## Depends on

- [Blocked, RAT, propagation-redundant and substitution-redundant clauses](propagation-and-substitution-redundancy.md)

## Proof depends on

None.

## Sources

- Sam Buss and Neil Thapen, "DRAT and propagation redundancy proofs without new variables", *Logical Methods in Computer Science* 17(2):12, 2021, doi:10.23638/LMCS-17(2:12)2021, arXiv:1909.00520v6, read in this version, whose page labels 12:N are used here: §3.1, Definition 3.5, p. 12:15.

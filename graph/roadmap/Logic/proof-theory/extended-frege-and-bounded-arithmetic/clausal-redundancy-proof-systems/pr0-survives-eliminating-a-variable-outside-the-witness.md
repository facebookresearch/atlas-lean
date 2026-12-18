# PR₀ survives eliminating a variable outside the witness

Resolving out a variable that the witness of a PR₀ clause does not set keeps the clause PR₀.

**Lemma.** Let $\tau$ be a partial assignment showing that a clause $C$ is [PR₀](pr0-clauses.md) with respect to a set of
clauses $\Gamma$, and let $x$ be a variable that $\tau$ does not assign. Then $C$ is PR₀ with respect to
[$\Gamma^{(x)}$](eliminating-a-variable-from-a-clause-set.md).

## Depends on

- [PR₀ clauses and the PR₀ rule](pr0-clauses.md)
- [Eliminating a variable from a clause set by resolution](eliminating-a-variable-from-a-clause-set.md)

## Proof depends on

None.

## Expansion

- The variable $x$ does not occur in $C$, since every variable of $C$ is in $\mathrm{dom}(\tau)$; it remains to show
  $C\vee\Gamma^{(x)}|_\tau\subseteq\Gamma^{(x)}$, so let $D\in\Gamma^{(x)}$ with $\tau\nvDash D$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1, proof of Lemma 3.8, p. 12:16).
- A clause $D$ of $\Gamma^{(x)}$ that is already a clause of $\Gamma$, free of $x$: the hypothesis on $\Gamma$ puts $C\vee D|_\tau$
  in $\Gamma$, and as neither $C$ nor $D$ mentions $x$, it is also in $\Gamma^{(x)}$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1, proof of Lemma 3.8, p. 12:16).
- A resolvent $D=E\vee F$ of clauses $x\vee E$ and $\bar x\vee F$ of $\Gamma$: the hypothesis on $\Gamma$, applied to the two
  parents, puts $C\vee E|_\tau\vee x$ and $C\vee F|_\tau\vee\bar x$ in $\Gamma$, and resolving them on $x$ gives
  $C\vee E|_\tau\vee F|_\tau=C\vee D|_\tau$, a clause of $\Gamma^{(x)}$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1, proof of Lemma 3.8, p. 12:16).

## Sources

- Sam Buss and Neil Thapen, "DRAT and propagation redundancy proofs without new variables", *Logical Methods in Computer Science* 17(2):12, 2021, doi:10.23638/LMCS-17(2:12)2021, arXiv:1909.00520v6, read in this version, whose page labels 12:N are used here: §3.1, Lemma 3.8 with its proof, p. 12:16.

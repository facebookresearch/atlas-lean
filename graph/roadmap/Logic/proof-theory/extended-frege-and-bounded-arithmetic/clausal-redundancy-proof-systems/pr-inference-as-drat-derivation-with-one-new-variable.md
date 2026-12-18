# A PR inference as a DRAT derivation with one new variable

A clause that is propagation redundant with respect to a clause set can be added to it by a short DRAT derivation that uses a
single extra variable.

**Lemma.** Let $\Gamma$ be a set of clauses and let $C$ be a clause that is propagation redundant with respect to $\Gamma$, in
the sense of [the redundancy page](propagation-and-substitution-redundancy.md), witnessed by the partial assignment $\tau$. Then
there is a DRAT derivation of $\Gamma\cup\{C\}$ from $\Gamma$, that is, a sequence $\Gamma_0=\Gamma,\dots,\Gamma_m=\Gamma\cup\{C\}$
each step of which adds a clause by the RUP or RAT rule or deletes a clause, as in
[DRAT, PR and related clausal proof systems](drat-and-pr-proof-systems.md), of size polynomial in the sizes of $\Gamma$, $C$ and
$\tau$, in which at most one variable occurs that is absent from both $\Gamma$ and $C$.

## Depends on

- [Blocked, RAT, propagation-redundant and substitution-redundant clauses](propagation-and-substitution-redundancy.md)
- [DRAT, PR and related clausal proof systems](drat-and-pr-proof-systems.md)

## Proof depends on

None.

## Expansion

- Restricting $\tau$ to the variables of $\Gamma$ and $C$ changes neither $\tau\vDash C$ nor $\Gamma|_\tau$, so assume that $\tau$
  assigns only variables of $\Gamma$ and $C$.
- Let $\alpha$ be the assignment that falsifies $C$, so that $\Gamma|_\alpha\vdash_1\Gamma|_\tau$ and $\tau\vDash C$, and let
  $x$ be a variable that occurs in neither $\Gamma$ nor $C$, so $x\notin\mathrm{dom}(\tau)$. For each clause $D\in\Gamma$ that
  $\tau$ does not satisfy, add $D|_\tau\vee\bar x$ by RAT on $\bar x$, which holds because $x$ occurs nowhere yet (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1,
  proof of Lemma 3.4, Step 1, p. 12:15).
- Add $C\vee x$ by RAT on $x$: so far $\bar x$ occurs only in the clauses $D|_\tau\vee\bar x$ of the previous step, and for each
  of them Lemma 1.5 of the source (§1.1, p. 12:6), applied to $\Gamma|_\alpha\vdash_1\Gamma|_\tau$, gives
  $\Gamma\vdash_1 D|_\tau\vee C$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1, proof of Lemma 3.4, Step 2, p. 12:15).
- Replace each clause $E$ of $\Gamma$ that $\tau$ satisfies by its weakening $E\vee x$, added by a $\vdash_1$ step before $E$ is
  deleted (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1, proof of Lemma 3.4, Step 3, p. 12:15).
- For each literal $p$ of $\tau$, add $\bar x\vee p$ by RAT on $p$. A clause $G=G'\vee\bar p$ that $\tau$ satisfies now
  contains $x$, by the third and fourth steps, so its resolvent $G'\cup\{\bar x\}$ with $\bar x\vee p$ is tautological; a
  clause $G$ that $\tau$ does not satisfy is a clause $D\in\Gamma$ or a clause $D|_\tau\vee\bar x$ of the second step, and the
  clause $G|_\tau\vee\bar x$, added in the second step, is contained in the resolvent $G'\vee\bar x$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1, proof of
  Lemma 3.4, Step 4, p. 12:15).
- Every clause $E\vee x$ of the third and fourth steps has $\tau\vDash E$, so some literal $p$ of $\tau$ lies in $E$, and $E$ is
  the resolvent of $E\vee x$ with $\bar x\vee p$; add each such $E$ by a $\vdash_1$ step, which recovers $C$ and the clauses
  deleted in the fourth step, and then delete every clause introduced along the way except $C$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1, proof of Lemma 3.4,
  Step 5, p. 12:15).

## Sources

- Sam Buss and Neil Thapen, "DRAT and propagation redundancy proofs without new variables", *Logical Methods in Computer Science* 17(2):12, 2021, doi:10.23638/LMCS-17(2:12)2021, arXiv:1909.00520v6, read in this version, whose page labels 12:N are used here: §3.1, Lemma 3.4 with its proof, p. 12:15, which the source attributes to Heule and Biere and proves for completeness.

# PR inferences reduce to PR₀ inferences

Every inference that adds a propagation-redundant clause can be replaced by one PR₀ inference together with unit-propagation
steps and deletions, without new variables.

**Lemma.** Let $C$ be a clause that is propagation redundant with respect to a set of clauses $\Gamma$, in the sense of
[the redundancy page](propagation-and-substitution-redundancy.md), witnessed by the partial assignment $\tau$. Then
$\Gamma\cup\{C\}$ can be derived from $\Gamma$ by a sequence of steps, polynomially many in the sizes of $\Gamma$, $C$ and
$\tau$, each of which adds a clause $D$ with $\Gamma_i\vdash_1 D$ to the current set $\Gamma_i$ or deletes a clause, except for one
step that applies [the PR₀ rule](pr0-clauses.md), and which uses only variables of $\Gamma$ and $C$.

## Depends on

- [Blocked, RAT, propagation-redundant and substitution-redundant clauses](propagation-and-substitution-redundancy.md)
- [PR₀ clauses and the PR₀ rule](pr0-clauses.md)

## Proof depends on

None.

## Expansion

- Let $\alpha$ be the assignment that falsifies $C$. By Lemma 1.21 of the source (§1.5, p. 12:11), $\tau$ may be replaced by a
  witness whose domain contains $\mathrm{dom}(\alpha)$, so assume that every variable of $C$ is in $\mathrm{dom}(\tau)$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1,
  proof of Lemma 3.7, p. 12:16).
- Put $\Delta=C\vee\Gamma|_\tau$ and $\Gamma^*=\Gamma\cup\Delta$. Every clause of $\Delta$ contains $C$, which $\tau$ satisfies,
  so restricting $\Gamma^*$ by $\tau$ gives only $\Gamma|_\tau$; hence $C\vee\Gamma^*|_\tau=C\vee\Gamma|_\tau\subseteq\Gamma^*$,
  and with the first step $C$ is PR₀ with respect to $\Gamma^*$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1, proof of Lemma 3.7, p. 12:16).
- Each clause $C\vee D$ of $\Delta$ has $D\in\Gamma|_\tau$, so $\Gamma|_\alpha\vdash_1 D$, and Lemma 1.5 of the source (§1.1,
  p. 12:6) turns this into $\Gamma\vdash_1 C\vee D$: the clauses of $\Delta$ can be added to $\Gamma$ one at a time by $\vdash_1$
  steps (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1, proof of Lemma 3.7, p. 12:16).
- After adding $C$ to $\Gamma^*$ by the PR₀ rule, delete the clauses of $\Delta$ that are not in $\Gamma\cup\{C\}$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §3.1,
  proof of Lemma 3.7, p. 12:16).

## Sources

- Sam Buss and Neil Thapen, "DRAT and propagation redundancy proofs without new variables", *Logical Methods in Computer Science* 17(2):12, 2021, doi:10.23638/LMCS-17(2:12)2021, arXiv:1909.00520v6, read in this version, whose page labels 12:N are used here: §3.1, Lemma 3.7 with its proof, p. 12:16.

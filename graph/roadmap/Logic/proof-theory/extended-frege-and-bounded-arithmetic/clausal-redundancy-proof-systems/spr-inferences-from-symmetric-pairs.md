# SPR inferences from symmetric pairs of assignments

A sequence of clauses can be added by subset propagation redundancy, one after another and without deletion, when each comes
with a second assignment on the same variables that leaves the clause set looking the same and is compatible with the clauses
added before it.

**Lemma.** Let $\Gamma$ be a set of [clauses](../../resolution-tradeoffs-lifting-and-qbf/variable-and-total-space-of-resolution-refutatio/clause.md), which as in the source never contain a variable with both
signs, with restrictions $\Gamma|_\alpha$ and satisfaction as on
[the redundancy page](propagation-and-substitution-redundancy.md). For a partial assignment $\alpha$ write $\overline{\alpha}$
for the clause that holds exactly when $\alpha$ fails, so that $\alpha$ is the assignment falsifying $\overline{\alpha}$; call two
partial assignments *disjoint* if their domains are disjoint and *contradictory* if they give some variable different values.
Let $(\alpha_0, \tau_0), \dots, (\alpha_m, \tau_m)$ be a list of pairs of partial assignments satisfying, for every $i$:

1. $\Gamma|_{\alpha_i} = \Gamma|_{\tau_i}$;
2. $\alpha_i$ and $\tau_i$ have the same domain and are contradictory;
3. each earlier $\alpha_j$ (with $j < i$) is disjoint from $\tau_i$ or contradicts it.

Then $\Gamma \cup \{\overline{\alpha_0}, \dots, \overline{\alpha_m}\}$ can be derived from $\Gamma$ by adding
$\overline{\alpha_0}, \dots, \overline{\alpha_m}$ in turn, each by an SPR inference.

## Depends on

- [Blocked, RAT, propagation-redundant and substitution-redundant clauses](propagation-and-substitution-redundancy.md)
- [Clause](../../resolution-tradeoffs-lifting-and-qbf/variable-and-total-space-of-resolution-refutatio/clause.md)

## Proof depends on

None.

## Expansion

- Write $C_i$ for $\overline{\alpha_i}$ and $\Gamma_i$ for $\Gamma \cup \{C_0, \dots, C_{i-1}\}$. By condition 2, $\tau_i$ satisfies $C_i$
  and has the domain of $\alpha_i$, so $C_i$ is SPR with respect to $\Gamma_i$, witnessed by $\tau_i$, as soon as every clause of
  $\Gamma_i|_{\tau_i}$ is a clause of $\Gamma_i|_{\alpha_i}$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §4, proof of Lemma 4.2,
  p. 12:18).
- Every clause of $\Gamma_i|_{\tau_i}$ is indeed one of $\Gamma_i|_{\alpha_i}$: $\Gamma|_{\alpha_i} = \Gamma|_{\tau_i}$ by condition 1, and for $j < i$, if $\alpha_j$ and $\tau_i$ are
  disjoint then neither restriction touches $C_j$, whose variables lie outside the common domain of $\alpha_i$ and $\tau_i$,
  while if they are contradictory then $\tau_i$ satisfies $C_j$, which therefore does not occur in $\Gamma_i|_{\tau_i}$ (Buss and
  Thapen, 2021, arXiv:1909.00520v6, §4, proof of Lemma 4.2, p. 12:18).

## Sources

- Sam Buss and Neil Thapen, "DRAT and propagation redundancy proofs without new variables", *Logical Methods in Computer Science* 17(2):12, 2021, doi:10.23638/LMCS-17(2:12)2021, arXiv:1909.00520v6, read in this version, which carries the journal's header and page labels 12:N: §4, Lemma 4.2 with its proof and the notation before it, p. 12:18.

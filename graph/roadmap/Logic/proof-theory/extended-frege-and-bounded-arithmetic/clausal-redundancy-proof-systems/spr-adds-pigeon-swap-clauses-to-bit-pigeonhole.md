# SPR inferences add the pigeon-swap clauses to the bit pigeonhole principle

The clauses ruling out that pigeon $m$ sits in a later hole while a later pigeon sits in hole $m$ can all be added to the bit pigeonhole
principle by subset propagation redundancy, since swapping two pigeons is a symmetry of the principle.

**Lemma.** Let $k \ge 1$ and $n = 2^k$. Clauses, as in the source, never contain a variable with both signs. Read the strings $y \in \{0,1\}^k$ as the holes $0, \dots, n-1$ and the numbers
$0, \dots, n$ as the pigeons. In the bit pigeonhole principle $\mathrm{BPHP}_n$, pigeon $x$ has variables $p^x_1, \dots, p^x_k$
that spell out its hole, $(x \not\to y)$ is the [clause](../../resolution-tradeoffs-lifting-and-qbf/variable-and-total-space-of-resolution-refutatio/clause.md) $\bigvee_i (p^x_i \ne y_i)$ saying that $x$ is not in hole $y$ (the literal
$p^x_i \ne y_i$ is $p^x_i$ when $y_i = 0$ and $\overline{p^x_i}$ when $y_i = 1$), and $\mathrm{BPHP}_n$ has one clause
$(x \not\to y) \vee (x' \not\to y)$ for each hole $y$ and each pair of different pigeons $x \ne x'$. For $m < n-1$, a pigeon $x > m$ and a hole $y > m$
(the numbers $x$ and $y$ may be equal), let $C_{m,x,y} = (m \not\to y) \vee (x \not\to m)$. Then $\mathrm{BPHP}_n$ together with all the clauses
$C_{m,x,y}$ can be derived from $\mathrm{BPHP}_n$ by [SPR inferences](propagation-and-substitution-redundancy.md).

This is the part of the proof of Theorem 4.4 of the source that introduces these clauses.

## Depends on

- [Blocked, RAT, propagation-redundant and substitution-redundant clauses](propagation-and-substitution-redundancy.md)
- [Clause](../../resolution-tradeoffs-lifting-and-qbf/variable-and-total-space-of-resolution-refutatio/clause.md)

## Proof depends on

- [SPR inferences from symmetric pairs of assignments](spr-inferences-from-symmetric-pairs.md)

## Expansion

- Let $\alpha_{m,x,y}$ send pigeon $m$ to hole $y$ and pigeon $x$ to hole $m$, and $\tau_{m,x,y}$ send pigeon $m$ to hole $m$
  and pigeon $x$ to hole $y$. Then $C_{m,x,y}$ is the clause that holds exactly when $\alpha_{m,x,y}$ fails, and $\tau_{m,x,y}$
  is $\alpha_{m,x,y} \circ \pi$, where the [substitution](propagation-and-substitution-redundancy.md) $\pi$, applied first, exchanges the variables of pigeons $m$ and $x$
  and maps $\mathrm{BPHP}_n$ onto itself, so $\mathrm{BPHP}_n|_{\alpha_{m,x,y}} = \mathrm{BPHP}_n|_{\tau_{m,x,y}}$ (Buss and Thapen,
  2021, arXiv:1909.00520v6, §4.2, proof of Theorem 4.4, p. 12:20, with Definition 4.1 and the remark after it, p. 12:18).
- Each $\alpha_{m,x,y}$ and $\tau_{m,x',y'}$ are contradictory, since they send pigeon $m$ to different holes (Buss and Thapen,
  2021, arXiv:1909.00520v6, §4.2, proof of Theorem 4.4, p. 12:20).
- If $m < m'$ and $\alpha_{m,x,y}$ and $\tau_{m',x',y'}$ are not disjoint, they mention a common pigeon, so $m' = x$ or
  $x' = x$; in the first case $\tau_{m',x',y'}$ sends $x$ to hole $m'$ and in the second to hole $y' > m'$, so in both cases it
  contradicts $\alpha_{m,x,y}$, which sends $x$ to hole $m$ (Buss and Thapen, 2021, arXiv:1909.00520v6, §4.2, proof of
  Theorem 4.4, p. 12:20).
- Listing the pairs $(\alpha_{m,x,y}, \tau_{m,x,y})$ in order of increasing $m$ therefore meets the conditions of
  [the lemma on symmetric pairs](spr-inferences-from-symmetric-pairs.md), which adds every $C_{m,x,y}$ by an SPR inference
  (Buss and Thapen, 2021, arXiv:1909.00520v6, §4.2, proof of Theorem 4.4, p. 12:20).

## Sources

- Sam Buss and Neil Thapen, "DRAT and propagation redundancy proofs without new variables", *Logical Methods in Computer Science* 17(2):12, 2021, doi:10.23638/LMCS-17(2:12)2021, arXiv:1909.00520v6, read in this version, which carries the journal's header and page labels 12:N: §4, Definition 4.1 and the remark after it, p. 12:18; §4.2, the clauses $\mathrm{BPHP}_n$, pp. 12:19–12:20, and the proof of Theorem 4.4, the introduction of the clauses $C_{m,x,y}$, p. 12:20.

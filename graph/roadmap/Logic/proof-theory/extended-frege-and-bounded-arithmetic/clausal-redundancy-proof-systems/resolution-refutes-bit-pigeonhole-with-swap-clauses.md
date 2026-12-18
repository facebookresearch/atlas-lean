# The bit pigeonhole principle with the pigeon-swap clauses has polynomial-size resolution refutations

Once the pigeon-swap clauses $C_{m,x,y}$ are present, the bit pigeonhole principle is refuted by a short
resolution argument that fills the holes in order.

**Lemma.** Let $k \ge 1$ and $n = 2^k$. Clauses, as in the source, never contain a variable with both signs. Read the strings $y \in \{0,1\}^k$ as the holes $0, \dots, n-1$ and the numbers
$0, \dots, n$ as the pigeons. In the bit pigeonhole principle $\mathrm{BPHP}_n$, pigeon $x$ has variables $p^x_1, \dots, p^x_k$
that spell out its hole, $(x \not\to y)$ is the [clause](../../resolution-tradeoffs-lifting-and-qbf/variable-and-total-space-of-resolution-refutatio/clause.md) $\bigvee_i (p^x_i \ne y_i)$ saying that $x$ is not in hole $y$ (the literal
$p^x_i \ne y_i$ is $p^x_i$ when $y_i = 0$ and $\overline{p^x_i}$ when $y_i = 1$), and $\mathrm{BPHP}_n$ has one clause
$(x \not\to y) \vee (x' \not\to y)$ for each hole $y$ and each pair of different pigeons $x \ne x'$. For $m < n-1$, a pigeon $x > m$ and a hole $y > m$
(the numbers $x$ and $y$ may be equal), let $C_{m,x,y} = (m \not\to y) \vee (x \not\to m)$. Then $\mathrm{BPHP}_n$ together with all the clauses
$C_{m,x,y}$ has a [resolution refutation](../../../propositional-logic/resolution-size-and-width/is-resolution-refutation.md) with a
number of steps polynomial in $n$.

## Depends on

- [Resolution refutation](../../../propositional-logic/resolution-size-and-width/is-resolution-refutation.md)
- [Clause](../../resolution-tradeoffs-lifting-and-qbf/variable-and-total-space-of-resolution-refutatio/clause.md)

## Proof depends on

- [Resolution derivation](../../../propositional-logic/resolution-size-and-width/is-resolution-derivation.md)

## Expansion

- By induction on $m = 0, 1, \dots, n-1$, derive $(x \not\to m)$ for every pigeon $x > m$: at stage $m$, the clauses $C_{m,x,y}$
  for holes $y > m$, the axiom $(m \not\to m) \vee (x \not\to m)$ and the clauses $(m \not\to m')$ for $m' < m$ from earlier
  stages resolve to $(x \not\to m)$ by a [resolution derivation](../../../propositional-logic/resolution-size-and-width/is-resolution-derivation.md) (Buss and Thapen, 2021, arXiv:1909.00520v6, §4.2, proof of Lemma 4.5, p. 12:20).
- Taking $x = n$, the stages give $(n \not\to m)$ for every hole $m < n$, and these $n$ clauses resolve to the empty clause
  (Buss and Thapen, 2021, arXiv:1909.00520v6, §4.2, proof of Lemma 4.5, p. 12:20).

## Sources

- Sam Buss and Neil Thapen, "DRAT and propagation redundancy proofs without new variables", *Logical Methods in Computer Science* 17(2):12, 2021, doi:10.23638/LMCS-17(2:12)2021, arXiv:1909.00520v6, read in this version, which carries the journal's header and page labels 12:N: §4.2, the clauses $\mathrm{BPHP}_n$ and the remark after them, pp. 12:19–12:20, and Lemma 4.5 with its proof, p. 12:20.

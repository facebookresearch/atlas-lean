# Recognizing and decoding synchronized one-proposition trace blocks

Enumerate a finite set $P$ of atomic propositions as $a_1,\ldots,a_r$ without repetition. Let $AP$ be a nonempty finite set of atomic propositions and choose $p\in AP$. A [trace](../hyperltl.md) over $P$ is a sequence in $(2^P)^\omega$, indexed from zero. Write $1$ for $\{p\}$ and $0$ for $\emptyset$ in $2^{AP}$.

Define $e:(2^P)^\omega\to(2^{AP})^\omega$ by replacing each letter $A\subseteq P$ by the block of length $d=2r+3$ given by

$$
1\,1\,0\ \beta_1\,0\ \beta_2\,0\ \cdots\ \beta_r\,0,
\qquad \beta_i=1\ \text{if }a_i\in A,\quad \beta_i=0\ \text{otherwise}.
$$

For $r=0$ the block is just $110$. In [linear temporal logic](../../linear-temporal-logic/formula.md), put $M=p\land\mathbf X p$ and

$$
D=M\land\mathbf G\left(M\to
\left(\mathbf X^d M\land\bigwedge_{j=1}^{r+1}\mathbf X^{2j}\neg p\right)\right)
\land\bigwedge_{q\in AP\setminus\{p\}}\mathbf G\neg q.
$$

Here $\mathbf X^j$ denotes $j$ successive next operators, $\mathbf G$ means always, and an empty conjunction is true. At each time the true propositions are the members of the current letter.

The range of $e$ is exactly the [language](../../linear-temporal-logic/language.md) of $D$. On every trace in the range, $M$ holds precisely at the times $dn$ for $n\in\mathbb N$. The map $e$ is injective, with decoding rule

$$
a_i\in t(n)\quad\Longleftrightarrow\quad p\in e(t)(dn+2i+1)
\qquad(1\le i\le r).
$$

A trace $t$ is [ultimately periodic](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md) if and only if $e(t)$ is.

## Depends on

- [HyperLTL](../hyperltl.md)
- [Formulas of linear temporal logic](../../linear-temporal-logic/formula.md)
- [The always operator of LTL](../../linear-temporal-logic/always.md)
- [Satisfaction of LTL formulas on ω-words](../../linear-temporal-logic/satisfies.md)
- [Language of an LTL formula](../../linear-temporal-logic/language.md)
- [Ultimately periodic sequences](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md)

## Proof depends on

- [Period and preperiod of an eventually periodic sequence](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/witness-spec.md)
- [Explicit period and preperiod give eventual periodicity](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/of-witness.md)

## Expansion

Separate recognition of the block boundaries and recovery of the data bits from the transfer of periods in both directions.

## Sources

The code and its properties are derived here.

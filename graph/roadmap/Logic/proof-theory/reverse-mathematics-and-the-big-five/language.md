# The two sorts of second-order arithmetic

The language $L_2$ has number variables $m,n,\ldots$ and set variables $X,Y,\ldots$.
The number terms are generated from number variables and the constants $0,1$ by binary
addition and multiplication. The only terms of set sort are the set variables.

For number terms $s,t$ and a set variable $X$, the atomic formulas are
$s=t$, $s<t$ and $s\in X$. Formulas are generated from these atoms by
$\neg,\land,\lor,\to,\leftrightarrow$ and by $\forall$ and $\exists$ binding a variable
of either sort. A sentence has no free variables. Universal closure binds all remaining
free variables universally, each in its own sort.

Here successor is written $t+1$, and $s\le t$ abbreviates $s<t\lor s=t$.
For the presentation with a successor symbol and the full intended interpretation, see
[Second-order arithmetic and its standard model](../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/second-order-arithmetic-standard-model.md).

## Depends on

None.

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, §I.2, pp. 2–3
  (Definition I.2.1 and abbreviations) and p. 5 (universal closures).

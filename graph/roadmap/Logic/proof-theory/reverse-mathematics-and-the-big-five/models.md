# Structures and satisfaction in second-order arithmetic

An $L_2$-structure consists of a nonempty number domain $D$, a nonempty family
$\mathcal S\subseteq\mathcal P(D)$ of subsets of $D$, two binary operations $+,\cdot$
on $D$, two elements $0,1$ of $D$ and a binary relation $<$ on $D$. The two domains are
taken disjointly. The symbols need not yet satisfy any arithmetic axioms.

An assignment gives number variables values in $D$ and set variables values in
$\mathcal S$. Evaluate number terms using the specified constants and operations.
Interpret $=$ by identity on $D$, $<$ by the specified relation and $\in$ by actual
membership. Use classical truth tables and quantify over the corresponding domain:
for instance $\exists X\,\varphi$ holds when some $A\in\mathcal S$ makes $\varphi$
true with $X$ assigned $A$ and the other assignments unchanged. A structure models a
set of sentences when each sentence is true in it.

An *$\omega$-model* has the ordinary natural numbers and their usual arithmetic and order.
Only its set domain may vary. The [full standard model](../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/second-order-arithmetic-standard-model.md)
takes all subsets; neither fullness nor standard numbers are required of a general structure.

## Depends on

- [The two sorts of second-order arithmetic](language.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Definitions I.2.2–I.2.3
  and §I.2, pp. 4–6 (intended model, $\omega$-models and models of a theory).

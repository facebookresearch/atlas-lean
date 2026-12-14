# A shared third data value makes every 2-view the whole structure

Giving every node of a structure with two data values the same third value puts all nodes within distance 2 of each other, so a sentence holds in some structure with two data values exactly when its radius-2 localization holds somewhere in some structure with three.

**Lemma (Bollig, Sangnier and Stietel).** Let $\varphi$ be a sentence of $\mathrm{dFO}[2, \Sigma, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$ ([first-order logic with data](local-first-order-logic-with-data.md)). There is a nonempty finite $2$-data structure $\mathfrak A$ over $\Sigma$ with $\mathfrak A \models \varphi$ if and only if there is a nonempty finite $3$-data structure $\mathfrak B$ over $\Sigma$ with $\mathfrak B \models \exists x.\langle\!\langle \varphi \rangle\!\rangle^2_x$, a sentence of $\exists$-$2$-$\mathrm{Loc}$-$\mathrm{dFO}[3, \Sigma, \{{}_1{\sim}_1, {}_2{\sim}_2, {}_3{\sim}_3\}]$.

## Depends on

- [Local first-order logic with data](local-first-order-logic-with-data.md)

## Proof depends on

None.

## Proof sketch

A $2$-data structure satisfying $\varphi$ is extended to a $3$-data structure by giving every node the same third value $0$; in the data graph, each third-coordinate position is linked to all third-coordinate positions, and each position at a node is linked to that node’s third position. Thus from any chosen node’s third position one can reach every data position in at most two steps, so its $2$-view is the whole structure, and $\varphi$ does not mention the third values. Conversely, if $\exists x.\langle\!\langle \varphi \rangle\!\rangle^2_x$ holds, the $2$-view of a witness, with the third coordinate dropped at each node, is a nonempty finite $2$-data structure satisfying $\varphi$. The published proof writes `$\mathrm{Data}[3,\Sigma]$` at that last step, but dropping the third coordinate gives `$\mathrm{Data}[2,\Sigma]$`, as the lemma states.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; published version, <https://lmcs.episciences.org/13860/pdf>: Section 4.3.2, Lemma 4.14 and its proof.

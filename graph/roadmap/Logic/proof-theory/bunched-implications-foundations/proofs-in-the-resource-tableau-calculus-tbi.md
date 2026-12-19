# Proofs in the resource tableau calculus TBI

**Definition (Galmiche, Méry and Pym, Definition 3.9, §3.4, p. 17).** A TBI proof of a BI formula $\theta$ is the final tableau of a finite sequence that starts with the single node $\mathsf F\theta:1$, applies one TBI expansion per step, and ends in a tableau that is both closed and admissible. TBI provability means existence of such a proof.

A tableau is a binary tree with signed formulas and label constraints as node entries. In the expansion rules below, $\mathsf T$ and $\mathsf F$ are the two signs, $\phi$ and $\psi$ are formulas, $I$ is the multiplicative unit formula, and $x,y,z$ are resource labels. The unit label is $1$, and $xy$ denotes label composition. Write $\land$, $\lor$ and $\to$ for additive conjunction, disjunction and implication, and $\ast$ and $\multimap$ for multiplicative conjunction and implication. In the table, entries separated by commas go on one continuation; “or” denotes a split into two continuations, both of which are retained. An assertion is added to the branch; a requirement must already follow from the assertions.

| Signed formula | Expansion (Figure 2) |
| --- | --- |
| $\mathsf F(\phi\lor\psi):x$ | $\mathsf F\phi:x$, $\mathsf F\psi:x$ |
| $\mathsf T(\phi\lor\psi):x$ | $\mathsf T\phi:x$ or $\mathsf T\psi:x$ |
| $\mathsf T(\phi\land\psi):x$ | $\mathsf T\phi:x$, $\mathsf T\psi:x$ |
| $\mathsf F(\phi\land\psi):x$ | $\mathsf F\phi:x$ or $\mathsf F\psi:x$ |
| $\mathsf F(\phi\to\psi):x$ | For a constant $c$ fresh to the branch, assert $x\le c$ and add $\mathsf T\phi:c$, $\mathsf F\psi:c$. |
| $\mathsf T(\phi\ast\psi):x$ | For distinct constants $c,d$ fresh to the branch, assert $cd\le x$ and add $\mathsf T\phi:c$, $\mathsf T\psi:d$. |
| $\mathsf F(\phi\multimap\psi):x$ | For a constant $c$ fresh to the branch, add $\mathsf T\phi:c$, $\mathsf F\psi:xc$ and record the reflexive assertion $xc\le xc$. |
| $\mathsf T I:x$ | Assert $1\le x$. |
| $\mathsf T(\phi\to\psi):x$ | Require $x\le y$; split into $\mathsf F\phi:y$ or $\mathsf T\psi:y$. |
| $\mathsf F(\phi\ast\psi):x$ | Require $yz\le x$; split into $\mathsf F\phi:y$ or $\mathsf F\psi:z$. |
| $\mathsf T(\phi\multimap\psi):x$ | Require $xy$ to be already in the branch domain, equivalently $xy\le xy$ in the assertion closure; split into $\mathsf F\phi:y$ or $\mathsf T\psi:xy$. |

A constant is fresh to the branch if it has not occurred on that branch before the expansion. Figure 2 does not print a separate assertion box for the negative multiplicative implication rule. The reflexive entry in that row records the availability of the new product label, as shown by $c_4c_6$ in Figure 3 at Step 4.

The branch domain consists of the sublabels of the constraints in the closure of its assertions. The rules that reuse labels draw them from this domain. Admissibility is checked separately for every requirement on every branch: the requirement must belong to the closure of the assertions available before it was introduced. An assertion added later cannot justify an earlier requirement. Closure uses the four tests for [closed branches](closed-branches-in-tbi.md).

## Depends on

- [Closed branches in TBI](closed-branches-in-tbi.md)

## Sources

- D. Galmiche, D. Méry and D. Pym, “The semantics of BI and resource tableaux”, *Mathematical Structures in Computer Science* 15(6) (2005), 1033–1088, <https://doi.org/10.1017/S0960129505004858>; [author copy](https://www.cantab.net/users/david.pym/sem-res-tab.pdf), §3.1, Definition 3.3 (p. 13); §3.2, Definitions 3.4–3.5 and Figure 2 (pp. 13–14); §3.3, Figure 3, Steps 4 and 6, branch domains and Definition 3.6 (pp. 14–16); §3.4, Definitions 3.8–3.9 (p. 17).

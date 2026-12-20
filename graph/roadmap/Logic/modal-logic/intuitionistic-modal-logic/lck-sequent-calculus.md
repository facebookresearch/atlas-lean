# The sequent calculus LCK

A *sequent* is an expression $\Gamma\Rightarrow A$, where $\Gamma$ is a finite set of formulas of $\mathcal L$ and $A$ is a single formula of $\mathcal L$; its *formula translation* is $\bigwedge\Gamma\to A$. Write $\Gamma,\Delta$ for $\Gamma\cup\Delta$, $\Gamma,A$ for $\Gamma\cup\{A\}$, and $\Box\Gamma$ for $\{\Box B : B\in\Gamma\}$. The calculus LCK derives sequents from the following axioms and rules, where $i\in\{0,1\}$; it has no cut rule.

- **Axioms:**

    $$
    A\Rightarrow A\qquad\qquad \bot\Rightarrow A
    $$

- **Weakening:** from $\Gamma\Rightarrow A$ infer $\Gamma,\Gamma'\Rightarrow A$.
- **Modal rules:** from $\Gamma\Rightarrow A$ infer $\Box\Gamma\Rightarrow\Box A$; from $\Gamma,A\Rightarrow B$ infer $\Box\Gamma,\Diamond A\Rightarrow\Diamond B$.
- **Left rules:** from $\Gamma,A\Rightarrow C$ and $\Gamma,B\Rightarrow C$ infer $\Gamma,A\vee B\Rightarrow C$; from $\Gamma,A_i\Rightarrow B$ infer $\Gamma,A_0\wedge A_1\Rightarrow B$; from $\Gamma\Rightarrow A$ and $\Gamma,B\Rightarrow C$ infer $\Gamma,A\to B\Rightarrow C$.
- **Right rules:** from $\Gamma\Rightarrow A_i$ infer $\Gamma\Rightarrow A_0\vee A_1$; from $\Gamma\Rightarrow A$ and $\Gamma\Rightarrow B$ infer $\Gamma\Rightarrow A\wedge B$; from $\Gamma,A\Rightarrow B$ infer $\Gamma\Rightarrow A\to B$.

Every sequent has exactly one formula on the right: LCK is the sequent calculus for classical modal logic K with this intuitionistic restriction.

## Depends on

- [Intuitionistic modal formulas](formula.md)

## Sources

- A. Das and S. Marin, [*On Intuitionistic Diamonds (and Lack Thereof)*](https://doi.org/10.1007/978-3-031-43513-3_16), TABLEAUX 2023, LNAI 14278, pp. 283–301: Fig. 3 (p. 286) gives the rules; the paragraphs before Theorem 5 (p. 286) describe sequents, cedents and the formula translation, and LCK as the single-conclusion restriction of the calculus for K.

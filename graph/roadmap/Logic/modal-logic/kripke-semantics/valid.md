# Global validity in a Kripke model

Fix a [model](kripke-model.md) $M=(W,R,V)$. A [formula](formula.md) $\varphi$ is globally valid in $M$ if $M,w\models\varphi$ for every world $w\in W$. Both the frame and its valuation are fixed in this judgment; only the world varies.

This differs from validity on the **frame** $(W,R)$, which requires global validity in $(W,R,V)$ for every valuation $V$. Neither judgment asks whether $\varphi$ follows from a theory of premises.

## Sources

- Open Logic Project, [*Syntax and Semantics*](https://builds.openlogicproject.org/content/normal-modal-logic/syntax-and-semantics/syntax-and-semantics.pdf), Definition syn.8 (truth in a model); [*Frame Definability*](https://builds.openlogicproject.org/content/normal-modal-logic/frame-definability/frame-definability.pdf), Definition frd.4 (validity on a frame). Both chapters: revision 17052d6 (2026).

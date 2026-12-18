# Quasi-tree model property over Γ₂

Let $\varphi$ be a unimodal formula globally satisfiable over $\mathcal K_{\Gamma_2}$. Then there is a nonempty Kripke model whose frame satisfies $\Gamma_2$ and is a quasi-tree, and in which $\varphi$ holds at every world.

## Depends on

- [The universal frame sentence Γ₂](gamma-two-frame-condition.md)
- [Quasi-tree frame](quasi-tree-frame.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)

## Proof depends on


- [Ramified completion of a rooted unravelling](ramified-unravelling-completion.md)
- [Ramified unravelling completion preserves the Γ₂ frame condition](ramified-completion-preserves-gamma-two.md)
- [Ramified unravelling completion preserves global modal truth over Γ₂](ramified-completion-preserves-global-truth.md)

## Expansion

The proof dependencies give the ramified completion of the rooted unravelling and show that it satisfies the frame sentence and the modal formula globally. The root sequence $(r)$ makes the completion nonempty. The remaining step in the proof of Lemma 11 (§5.3, p. 152) is to show that the completed frame is a [quasi-tree](quasi-tree-frame.md). Use the immediate-child relation of the unravelling as the underlying tree. A world with at least seven children retains them, while a world with fewer than seven children gains no successors. Thus the ramified worlds are exactly the same before and after completion, so the added edges are precisely the edges from those worlds to their strict descendants beyond their immediate children.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: §5.3 (p. 152, the first part of the proof of Lemma 11).

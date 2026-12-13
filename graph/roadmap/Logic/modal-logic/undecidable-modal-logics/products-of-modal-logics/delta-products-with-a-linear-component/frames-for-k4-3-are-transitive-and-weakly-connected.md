# Every frame for a Kripke complete logic containing K4.3 with ⟨ω, <⟩ among its frames is transitive and weakly connected

Let $L_h$ be a Kripke complete unimodal logic such that $L_h$ contains $\mathbf{K4.3}$ and $\langle\omega, < \rangle$ is a frame for $L_h$. Then the relation $R$ of every frame $\langle W, R\rangle$ for $L_h$ is transitive and weakly connected: for all $x, y, z \in W$, if $x \mathrel{R} y$ and $x \mathrel{R} z$, then $y = z$, $y \mathrel{R} z$ or $z \mathrel{R} y$.

Here $\mathbf{K4.3}$ is the source's name for [the unimodal logic of strict linear orders](logic-of-strict-linear-orders.md), $\langle\omega, < \rangle$ is the set of natural numbers with its strict order, and Kripke complete logics and the frames for a logic are as on the page on [δ-products](../delta-products-of-modal-logics.md): a frame is a frame for $L_h$ when every formula of $L_h$ is valid in it.

## Remarks

The source states, in the proof of Theorem 4: "Let $\mathfrak M$ be a model based on the δ-product of a frame $\mathfrak F_h = \langle W_h, R_h\rangle$ for $L_h$ (so $R_h$ is transitive and weakly connected²), and some frame $\mathfrak F_v = \langle W_v, R_v\rangle$ for $L_v$." (p. 475), with the footnote "²A relation $R$ is called *weakly connected* if $\forall x, y, z\,\bigl(xRy \wedge xRz \to (y = z \vee yRz \vee zRy)\bigr)$." (p. 475). The hypotheses on $L_h$ are those of Theorem 4 (p. 475). The source gives no proof of the parenthetical claim.

## Depends on

- [The unimodal logic of strict linear orders](logic-of-strict-linear-orders.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 2, p. 461, frames for a logic and Kripke complete logics; Section 6, p. 475, Theorem 4, the claim on the frames for $L_h$ and its footnote 2.

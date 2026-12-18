# Bull's theorem on normal extensions of S4.3

Every normal modal logic containing S4.3, the logic of reflexive, transitive and connected frames, has the finite model property; together with Fine's finite axiomatizability theorem, every such logic is decidable.

**Theorem (Bull, 1966; Fine, 1971).** Let $\mathbf{S4.3}$ be the smallest normal modal logic containing the axioms of $\mathbf{S4}$ together with $\Box(\Box p \rightarrow q) \vee \Box(\Box q \rightarrow p)$; it is sound and complete for the class of reflexive, transitive and connected Kripke frames (frames in which any two worlds are comparable). Every normal modal logic $L \supseteq \mathbf{S4.3}$ has the finite model property: every formula that is not a theorem of $L$ is refuted in some finite Kripke frame validating $L$ (Bull). Moreover every normal extension of $\mathbf{S4.3}$ is finitely axiomatizable (Fine). Consequently every normal modal logic containing $\mathbf{S4.3}$ is decidable.

## Expansion

Bull's original proof works with the algebraic semantics of normal extensions of $\mathbf{S4.3}$, showing that each of them is determined by its finite algebras. Fine reproves the finite model property with Kripke frames, showing that every extension is complete with respect to finite frames that are chains of clusters, and proves finite axiomatizability by a combinatorial analysis of such frames. A finitely axiomatizable logic with the finite model property is decidable, since its theorems are recursively enumerable and its non-theorems are enumerated by searching finite frames that validate the finitely many axioms.

Key unstated prerequisites needed before this node is ready for formalization:

- Interior algebras and the algebraic semantics of extensions of S4
- Finite chains of clusters as frames for extensions of S4.3
- Decidability from finite axiomatizability and the finite model property

## Depends on

- [Strong completeness of S4](../soundness-and-completeness-of-normal-modal-logic/completeness-s4.md)

## Proof depends on

- [Strong completeness of S4](../soundness-and-completeness-of-normal-modal-logic/completeness-s4.md)

## Sources

- R. A. Bull, "That all normal extensions of S4.3 have the finite model property", Zeitschrift für mathematische Logik und Grundlagen der Mathematik 12 (1966), 341–344, [doi:10.1002/malq.19660120129](https://doi.org/10.1002/malq.19660120129) (main theorem).
- K. Fine, "The logics containing S4.3", Zeitschrift für mathematische Logik und Grundlagen der Mathematik 17 (1971), 371–376, [doi:10.1002/malq.19710170141](https://doi.org/10.1002/malq.19710170141) (finite axiomatizability and the Kripke-frame proof).

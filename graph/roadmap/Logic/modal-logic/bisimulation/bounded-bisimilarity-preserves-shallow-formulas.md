# Bounded bisimilarity preserves shallow formulas

Let $A$ be a finite set of agents and $\Pi$ a finite set of atoms. The *modal depth* of a formula of the epistemic language EL of the [announcement logics](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/quantified-public-announcement-logics.md) counts nested knowledge operators:
- atoms have depth $0$;
- $\neg\varphi$ has the depth of $\varphi$;
- $\varphi \wedge \psi$ has the larger of the two depths;
- $K_a\varphi$ has the depth of $\varphi$ plus one.

If $s$ and $t$ are worlds of an [epistemic model](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/model.md) with $t \in \|s\|^\Pi_n$, the class of $s$ under [$n$-$\Pi$-bisimilarity](bounded-bisimilarity.md), then $s$ and $t$ satisfy the same EL formulas of modal depth at most $n$ whose atoms lie in $\Pi$.

## Depends on

- [Bounded bisimilarity of worlds](bounded-bisimilarity.md)
- [Epistemic models](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/model.md)
- [Arbitrary, group and coalition announcement logics](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/quantified-public-announcement-logics.md)

## Proof sketch

Induction on $n$.
- **Depth $0$:** the two worlds agree on the atoms of $\Pi$, hence on every propositional formula over them.
- **Step:** a formula of depth at most $n$ is a propositional combination of atoms and formulas $K_i\psi$ with $\psi$ of depth less than $n$. If $K_i\psi$ holds at $t$, then each $\sim_i$-successor of $s$ has an $(n-1)$-bisimilar $\sim_i$-successor of $t$. That successor satisfies $\psi$, so by induction the successor of $s$ does too, and $K_i\psi$ holds at $s$. The converse is symmetric.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §4, Lemma 4.4 and its proof, pp. 14–15 (stated there as a well-known folk lemma).

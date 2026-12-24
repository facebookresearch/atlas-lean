# Persistence and the sheaf condition for BI forcing

Let $M$ be the worlds of a Grothendieck resource model of BI, with preorder $\sqsubseteq$, covers $J$ and forcing relation $\models$. Suppose the interpretation of each propositional letter is upward closed and contains a world whenever it contains every member of a cover of that world.

For every BI formula $A$, the set of worlds forcing $A$ has both properties:

- **Persistence (K).** For any $m,n\in M$, if $m\sqsubseteq n$ and $m\models A$, then $n\models A$.
- **Sheaf condition (Sh).** For any $m\in M$ and $S\in J(m)$, if $n\models A$ for every $n\in S$, then $m\models A$. This includes $S=\varnothing$ when it covers $m$.

## Depends on

- [Formulas and bunches of BI](formulas-and-bunches-of-bi.md)
- [Grothendieck resource models](grothendieck-resource-models.md)

## Proof depends on

None.

## Sources

- D. Galmiche, D. Méry and D. Pym, [*The semantics of BI and resource tableaux*](https://www.cantab.net/users/david.pym/sem-res-tab.pdf), Mathematical Structures in Computer Science 15 (2005), 1033–1088, author copy received 31 March 2005, §2.2, Definitions 2.8–2.10 and the paragraph immediately after Definition 2.9, pp. 9–10 (upward order).
- D. J. Pym, P. W. O'Hearn and H. Yang, [*Possible worlds and resources: the semantics of BI*](https://www.cantab.net/users/david.pym/POY-resource-tcs.pdf), Theoretical Computer Science 315 (2004), 257–305, author copy of 29 November 2002, §5.3, Table 4 and Lemmas 16 and 17, pp. 31–32 (downward order in the proofs).

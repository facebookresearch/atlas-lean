# The integral completion tensor product is finite free

**Lemma (Sutherland, Lecture 11, proof of Corollary 11.26, p. 10).** Let $L/K$ be an extension of number fields with rings of integers $\mathcal O_L$ and $\mathcal O_K$. For a finite place $v$ of $K$, let $\mathcal O_v$ be the valuation ring of the completion $K_v$, with its canonical $\mathcal O_K$-algebra structure. Then $\mathcal O_v\otimes_{\mathcal O_K}\mathcal O_L$ is free of rank $[L:K]$ as an $\mathcal O_v$-module.

**Proof.** Let $\mathfrak p$ be the nonzero prime of $\mathcal O_K$ corresponding to $v$. Put $S=\mathcal O_K\setminus\mathfrak p$, $R=S^{-1}\mathcal O_K$, and $M=S^{-1}\mathcal O_L$. Since $\mathcal O_K$ is Dedekind, $R$ is a DVR, hence a PID. The ring $\mathcal O_L$ is finitely generated over $\mathbb Z$, hence also over $\mathcal O_K$, and it is torsion-free over $\mathcal O_K$ because it lies in the field $L$. Localization preserves finite generation and torsion-freeness, so $M$ is free over $R$. Its rank is $\dim_K(K\otimes_R M)=[L:K]$: tensoring with the fraction field $K$ of $R$ inverts all nonzero elements of $\mathcal O_K$, and the resulting localization of $\mathcal O_L$ is $L$ because every element of $L$ becomes integral after multiplication by a nonzero integer.

Each $s\in S$ has valuation zero at $v$, and the embedding into $K_v$ preserves that valuation. Thus $s$ maps to a unit of $\mathcal O_v$, so the canonical map $\mathcal O_K\to\mathcal O_v$ factors uniquely through $R$ by the universal property of localization. With this $R$-algebra structure, associativity of base change and the identification $R\otimes_{\mathcal O_K}\mathcal O_L\cong M$ give

$$\mathcal O_v\otimes_{\mathcal O_K}\mathcal O_L\cong \mathcal O_v\otimes_R(R\otimes_{\mathcal O_K}\mathcal O_L)\cong \mathcal O_v\otimes_R M.$$

An $R$-basis of $M$ therefore extends to an $\mathcal O_v$-basis of the tensor product with $[L:K]$ elements.

## Sources

- A. V. Sutherland, *Number Theory I*, MIT 18.785 lecture notes (Fall 2021), Lecture 11, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes11.pdf>, §11.4. The proof of Corollary 11.26 (p. 10) replaces $A$ and $B$ by $A_{\mathfrak p}$ and $B_{\mathfrak p}$, localizing $B$ as an $A$-module. It gives the localized module rank $[L:K]$ and the same rank after tensoring with $\widehat A_{\mathfrak p}$, which it identifies as the valuation ring of $K_{\mathfrak p}$. The opening of Remark 11.27 (p. 10) states that $A_{\mathfrak p}$ is a DVR with fraction field $K$ and that its completion is a complete DVR. The proof of Theorem 11.23(3) (p. 9) shows that the normalized valuation on the completion restricts to the original valuation.

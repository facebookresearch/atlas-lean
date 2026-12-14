# Connected rotation of a Gödel chain

Let $\mathcal{A}$ be a [Gödel chain](goedel-chains.md) with universe $A$ and order $\leq_{\mathcal{A}}$. Its *connected rotation* is the NM-chain $\mathcal{A}_{\mathrm{NM}}$ constructed as follows. Let $B = A \setminus \{0\}$, ordered by $\leq_{\mathcal{A}}$; let $B' = \{b' : b \in B\}$ be a disjoint copy of $B$ with the reverse order, so that $b' \leq c'$ if and only if $c \leq_{\mathcal{A}} b$; and let $f$ be a new element. The universe of $\mathcal{A}_{\mathrm{NM}}$ is $B \cup \{f\} \cup B'$, ordered so that $y < f < x$ for all $x \in B$ and $y \in B'$. Its strong negation $n$ is given by $n(f) = f$, $n(a) = a'$ and $n(b') = b$ for $a \in B$ and $b' \in B'$, and its operations are those of an NM-chain with strong negation $n$, as on [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md): $x \sqcap y = \min(x, y)$, $x \sqcup y = \max(x, y)$ and

$$
x * y = \begin{cases} 0 & \text{if } x \leq n(y), \\ \min(x,y) & \text{otherwise,} \end{cases} \qquad x \Rightarrow y = \begin{cases} 1 & \text{if } x \leq y, \\ \max(n(x), y) & \text{otherwise.} \end{cases}
$$

Then $f$ is the negation fixpoint of $\mathcal{A}_{\mathrm{NM}}$, $B$ is its set of *positive* elements, those $x$ with $x > n(x)$, and $B'$ is its set of *negative* elements, those $x$ with $x < n(x)$. Its maximum is $1 = \max B$, and its minimum $1' = \min B'$ is written $0$.

## Remarks

The source's Definition 1 opens "Let $\mathcal{A}$ be a Gödel chain. We can construct an NM-chain $\mathcal{A}_{\mathrm{NM}}$ in the following way:" (p. 7) and gives the universe, the order and the strong negation; the page takes the operations to be those that Section 2.2 gives for every NM-chain (p. 5).

The source's claims beyond the statement above. "An immediate consequence of Definition 1 is that $\langle A, \leq_{\mathcal{A}} \rangle$ is order isomorphic to $\langle B \cup \{f\}, \leq_{\mathcal{A}_{\mathrm{NM}}} \rangle$." (Remark 2, p. 7). "It is an exercise to check that if $\mathcal{A} = G_\uparrow$, then $\mathcal{A}_{\mathrm{NM}} = NM_\infty$, and if $\mathcal{A} = G_\downarrow$, then $\mathcal{A}_{\mathrm{NM}} = NM'_\infty$." (Remark 2, p. 7). Completeness passes between $\mathcal{A}$ and $\mathcal{A}_{\mathrm{NM}}$ by [A Gödel chain is complete if and only if its connected rotation is](connected-rotation-preserves-completeness.md).

## Depends on

- [Gödel chains](goedel-chains.md)
- [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md)

## Proof depends on

None.

## Sources

- M. Bianchi, "First-order nilpotent minimum logics: first steps", *Archive for Mathematical Logic* 52(3–4):295–316, 2013, doi:10.1007/s00153-012-0317-4; read as arXiv:1103.6025v2, <https://arxiv.org/abs/1103.6025v2>, whose page numbers are cited: Section 2.2, p. 5 (the operations of an NM-chain, negation fixpoints, positive and negative elements), and Definition 1 and Remark 2, p. 7 (the construction, which the source calls an application of the connected rotation of S. Jenei, *Arch. Math. Logic* 42 (2003) 489–514).

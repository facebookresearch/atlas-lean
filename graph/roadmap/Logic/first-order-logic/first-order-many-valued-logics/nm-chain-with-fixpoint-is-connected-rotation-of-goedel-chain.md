# Every nontrivial NM-chain with a negation fixpoint is isomorphic to the connected rotation of a Gödel chain

Let $\mathcal{A}$ be a nontrivial ($0 < 1$) NM-chain with universe $A$, order $\leq_{\mathcal{A}}$, strong negation $n$, and negation fixpoint $f$ (so $n(f) = f$), as defined on [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md). Let $A^+ = \{x \in A : x > n(x)\}$ be its set of positive elements, and let $\mathcal{B}$ be the [Gödel chain](goedel-chains.md) whose universe is $A^+ \cup \{f\}$, ordered by the restriction of $\leq_{\mathcal{A}}$, with minimum $f$, maximum $1$, and the Gödel chain operations

$$
x *_{\mathcal{B}} y = \min(x, y), \qquad x \Rightarrow_{\mathcal{B}} y = \begin{cases} 1 & \text{if } x \leq_{\mathcal{A}} y, \\ y & \text{otherwise.} \end{cases}
$$

Then $\mathcal{A}$ is isomorphic as an NM-chain to the [connected rotation](connected-rotation-of-a-goedel-chain.md) $\mathcal{B}_{\mathrm{NM}}$ of $\mathcal{B}$.

The page assumes that $\mathcal{A}$ is nontrivial ($0 < 1$), so that $1 \in A^+$ and $\mathcal{B}$ has distinct minimum $f$ and maximum $1$.

## Remarks

The source's claims beyond the statement above. Noguera proves more generally that an IMTL-algebra $\mathcal{A}$ is a perfect algebra plus fixpoint if and only if $\mathcal{A}$ is isomorphic to the connected rotation of an MTL-algebra without zero divisors, taking the radical $\mathrm{Rad}(\mathcal{A})$ together with the fixpoint as bottom element (Theorem 6.40, p. 77), and notes that every NM-chain is either perfect or perfect plus the fixpoint (Section 9.1, p. 116); in an NM-chain with fixpoint $f$, the positive elements are idempotent and form the radical (Definition 6.1, p. 67; Corollary 6.25, p. 72; Section 9.1, p. 115; Lemma 9.7, p. 118), so the resulting algebra on $A^+ \cup \{f\}$ is a Gödel chain. Bianchi recalls that every NM-chain is isomorphic to the connected or disconnected rotation of a Gödel chain, citing M. Busaniche, *Math. Log. Q.* 52(3):219–236, 2006 (not read; unverified), and S. Jenei, *Arch. Math. Logic* 42(5):489–514, 2003 (not read; unverified) (Section 1, p. 2), observes that the Gödel chain is order-isomorphic to the nonnegative elements of its connected rotation (Remark 2, p. 7), and applies this representation to complete subalgebras of $[0,1]_{\mathrm{NM}}$ with negation fixpoint in the proofs of Theorems 18 and 21 (pp. 20–21).

## Depends on

- [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md)
- [Gödel chains](goedel-chains.md)
- [Connected rotation of a Gödel chain](connected-rotation-of-a-goedel-chain.md)

## Proof depends on

None.

## Sources

- C. Noguera i Clofent, *Algebraic study of axiomatic extensions of triangular norm based fuzzy logics*, Monografies de l'Institut d'Investigació en Intel·ligència Artificial 27, CSIC, Bellaterra, 2007, ISBN 978-84-00-08538-4, <https://www.iiia.csic.es/media/publications/MONOG_27_C.NOGUERA.pdf>: Definition 4.60, p. 55 (connected rotation), Definition 6.1, p. 67, Corollary 6.25, p. 72, Definitions 6.36–6.38, pp. 75–76, Theorem 6.39 and Theorem 6.40 with proof, p. 77, and Section 9.1, pp. 115–116, and Lemma 9.7, p. 118 (NM-chains are perfect or perfect plus fixpoint).
- M. Bianchi, "First-order nilpotent minimum logics: first steps", *Archive for Mathematical Logic* 52(3–4):295–316, 2013, doi:10.1007/s00153-012-0317-4 (not read; unverified); read as arXiv:1103.6025v2, <https://arxiv.org/abs/1103.6025v2>, whose page numbers are cited: Section 1, p. 2, Definition 1 and Remark 2, p. 7, and proofs of Theorems 18 and 21, pp. 20–21.

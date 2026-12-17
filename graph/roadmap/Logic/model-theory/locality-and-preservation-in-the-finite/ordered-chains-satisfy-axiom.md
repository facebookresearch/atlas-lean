# Ordered chains satisfy the repaired ordered-chain axiom

Every structure in $\mathcal C_{\mathrm{ord}}$ satisfies the repaired axiom $A_{\mathrm{ord}}$. The guard in clause 9 is needed for the forward inclusion of Lemma 5.5: a terminal block has no outgoing $E$-edges, whereas in a block with a successor the outgoing $E$-images grow strictly along internal $S$-edges. For the added clause 13, every element except the last in a block with a predecessor has an incoming $E$-edge, and no element in a block without a predecessor has one.

## Depends on

- [Finite disjoint unions of ordered chains](ordered-chain-class.md)
- [The ordered-chain axiom](ordered-chain-axiom.md)

## Proof depends on

None.

## Sources

- Aliaume Lopez, "When locality meets preservation", Proceedings of the 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022), ACM, 2022, doi:10.1145/3531130.3532498, arXiv:2204.02108v1, Section 5.1, Lemma 5.5, pp. 20–21 (forward inclusion with the guarded reading of clause (ix)), and the chain construction preceding Lemma 5.3, p. 19 (incoming edges for the additional clause).

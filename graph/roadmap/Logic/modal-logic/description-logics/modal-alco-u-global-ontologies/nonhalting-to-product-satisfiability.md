# Two-counter non-halting is equivalent to satisfiability over tree-based products

Let $M=(I_0,\ldots,I_T)$ be a two-counter program. Its computation from instruction $0$ with both counters zero never reaches instruction $T$ if and only if $\varphi_M\land\forall_h\neg s_T$ is satisfiable over a product of a horizontal factor $(W,R,W\times W)$ and a vertical difference frame. Here the horizontal relation $R$ must consist of the parent-to-child edges of a disjoint union of rooted trees: roots have no parent, each other vertex has exactly one parent, and iterating the parent map from any vertex reaches its root after finitely many steps. There is no finiteness restriction on either factor.

## Depends on

- [Product with a horizontal universal relation and a vertical difference relation](universal-difference-product-frame.md)
- [Modal formula encoding a two-counter program](counter-machine-product-formula.md)

## Proof depends on

- [The machine formula determines the configuration at each reachable depth up to and including the first halt](product-formula-configuration.md)

## Sources

- C. Hampson and A. Kurucz, "On modal products with the logic of ‘elsewhere’", Advances in Modal Logic 9 (2012), pp. 339–347, http://www.aiml.net/volumes/volume9/Hampson-Kurucz.pdf, Section 2, proof of Theorem 2.1, pp. 343–345: the tree-based model used before Claim 2.1.1, implication (13), and the successor-chain model proving (14).

# Conservativity over the box-only system

Take a subset $E\subseteq\{N_\Diamond,C_\Diamond,I_{\Diamond\Box}\}$ of the three extra IK axiom schemata, and let $\mathrm{CK}\oplus E$ be CK with those schemata added. Then the following are equivalent:

1. The $\Diamond$-free theorems of $\mathrm{CK}\oplus E$ are exactly the theorems of $\mathrm{CK}_\Box$.
2. $E$ does not contain both $N_\Diamond$ and $I_{\Diamond\Box}$.

Thus CK and either of the two extensions adding $C_\Diamond$ with just one of $N_\Diamond$ or $I_{\Diamond\Box}$ are conservative. The two nonconservative cases are $\mathrm{CK}\oplus\{N_\Diamond,I_{\Diamond\Box}\}$ and IK; both prove the $\Diamond$-free formula $\neg\neg\Box\bot\to\Box\bot$, which $\mathrm{CK}_\Box$ does not prove. The classification concerns these eight axiom selections, not arbitrary intermediate logics.

## Proof sketch

The two maximal conservative selections are $\{C_\Diamond,I_{\Diamond\Box}\}$ and $\{C_\Diamond,N_\Diamond\}$. The source shows that each has models preserving the diamond-free forcing of any given CK model: the first makes the exploding world accessible to every world by both relations, and the second introduces an intuitionistically equivalent copy with no modal successors for each nonexploding world. Soundness and completeness then reduce the comparison to the box fragment of CK, which is $\mathrm{CK}_\Box$. The separating formula proves nonconservativity when both schemata are included, independently of $C_\Diamond$.

## Depends on

- [The box-only Hilbert system](ck-box-derivability.md)
- [Hilbert derivability in CK and its axiom extensions](ck-derivability.md)
- [Hilbert derivability in IK, for the additional axiom schemata](ik-derivability.md)

## Proof depends on

- [CK birelational models](ck-birelational-model.md)
- [Soundness and strong completeness of CK](ck-soundness-and-completeness.md)
- [Soundness and strong completeness of the CK axiom extensions](ck-extension-soundness-and-completeness.md)
- [Conservativity of CK over the box-only system](ck-box-conservativity.md)

## Sources

- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, §VII, Propositions VII.1 and VII.2 and Theorem VII.3; [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF pp. 9–10.
- A. Das and S. Marin, [*On Intuitionistic Diamonds (and Lack Thereof)*](https://doi.org/10.1007/978-3-031-43513-3_16), TABLEAUX 2023, Corollary 6 (p. 287), Example 14 and Proposition 15 (p. 289), and Corollary 30 (p. 295), for the box fragment of CK, the separation, and conservativity of $\mathrm{CK}\oplus\{C_\Diamond,N_\Diamond\}$, respectively. Their $k_3,k_4,k_5$ are $C_\Diamond,I_{\Diamond\Box},N_\Diamond$ here.

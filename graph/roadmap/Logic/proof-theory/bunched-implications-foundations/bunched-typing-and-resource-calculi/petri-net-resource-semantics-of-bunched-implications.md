# Petri net resource semantics of bunched implications

The markings of any place/transition Petri net form a preordered commutative resource monoid under multiset addition and firing reachability, giving a sound elementary Kripke resource model for the bottom-free fragment of propositional BI.

Let $N = (P, T, \mathrm{pre}, \mathrm{post})$ be a place/transition Petri net with set of places $P$, set of transitions $T$, and functions $\mathrm{pre}, \mathrm{post}$ that assign to each transition a function $P \to \mathbb{N}$ of finite support. The set $M$ of finite markings, the functions $P \to \mathbb{N}$ of finite support, forms a commutative monoid $(M, +, 0)$ under pointwise addition with unit the empty marking $0$. Define the reachability preorder $m \sqsubseteq m'$ if $m$ is reachable from $m'$ by a finite (possibly empty) sequence of transition firings. Because firing is compatible with adding concurrent tokens ($m \sqsubseteq m' \implies m + n \sqsubseteq m' + n$), the triple $(M, +, 0, \sqsubseteq)$ is a preordered commutative monoid.

For any $\sqsubseteq$-monotone valuation of propositional atoms, the resulting elementary Kripke resource model validates every theorem of bottom-free propositional BI:

- $m \models \varphi \ast \psi$ holds iff $m$ decomposes into two markings $m_1 + m_2 \sqsubseteq m$ with $m_1 \models \varphi$ and $m_2 \models \psi$;
- $m \models \varphi -\mkern-6mu\ast \psi$ holds iff combining $m$ with any marking $n \models \varphi$ yields $m + n \models \psi$.

In particular, let $t \in T$ and let atoms $p_t$ and $q_t$ be interpreted by the principal upsets $\{m : \mathrm{pre}(t) \sqsubseteq m\}$ and $\{m : \mathrm{post}(t) \sqsubseteq m\}$, the markings from which $\mathrm{pre}(t)$ and $\mathrm{post}(t)$ can be reached. Then the resource transformation $p_t -\mkern-6mu\ast q_t$ is forced at $0$, since firing $t$ gives $\mathrm{post}(t) \sqsubseteq \mathrm{pre}(t)$. Under an arbitrary monotone valuation it need not be: $p_t$ may hold at $\mathrm{pre}(t)$ and $q_t$ fail there.

## Depends on

- [Formulas and bunches of BI](../formulas-and-bunches-of-bi.md)
- [Elementary Kripke resource models](../elementary-kripke-resource-models.md)

## Proof depends on

- [Elementary Kripke resource models](../elementary-kripke-resource-models.md)
- [Soundness of LBI for elementary Kripke resource models](../soundness-of-elementary-resource-semantics.md)

## Sources

- D. J. Pym, *The Semantics and Proof Theory of the Logic of Bunched Implications*, Applied Logic Series Vol. 26, Kluwer Academic Publishers, 2002, [DOI 10.1007/978-94-017-0091-7](https://doi.org/10.1007/978-94-017-0091-7), Chapter 4 (Resource Semantics and Petri Nets).

# Quadrant tilings reduce to positive two-variable intuitionistic formulas

A first-order formula is *positive* if it is built from atomic formulas and $\top$ with $\wedge$, $\vee$, $\to$, $\exists$ and $\forall$, so that $\bot$ does not occur in it. A finite set $T$ of tile types, each a tuple of colours $t = (\mathit{left}(t), \mathit{right}(t), \mathit{up}(t), \mathit{down}(t))$, *tiles* $\mathbb N \times \mathbb N$ if some $\tau : \mathbb N \times \mathbb N \to T$ has $\mathit{up}(\tau(i, j)) = \mathit{down}(\tau(i, j + 1))$ and $\mathit{right}(\tau(i, j)) = \mathit{left}(\tau(i + 1, j))$ for all $i, j$. For such $T$, take binary predicate letters $H$ and $V$, monadic predicate letters $D$ and $P_t$ for $t \in T$, and distinct propositional variables $p$ and $q$, and let $\psi_T^+$ be the conjunction of the positive formulas

$$\forall x \bigvee_{t \in T} \Bigl(P_t(x) \wedge \bigwedge_{t' \ne t} (P_{t'}(x) \to q)\Bigr),$$

$$\forall x\, \forall y\, (H(x, y) \wedge P_t(x) \wedge P_{t'}(y) \to q) \text{ for all } t, t' \in T \text{ with } \mathit{right}(t) \ne \mathit{left}(t'),$$

$$\forall x\, \forall y\, (V(x, y) \wedge P_t(x) \wedge P_{t'}(y) \to q) \text{ for all } t, t' \in T \text{ with } \mathit{up}(t) \ne \mathit{down}(t'),$$

$$\forall x\, \exists y\, H(x, y) \wedge \forall x\, \exists y\, V(x, y), \qquad \forall x\, \forall y\, (V(x, y) \vee (V(x, y) \to q)),$$

$$\forall x\, \forall y\, \bigl[V(x, y) \wedge \exists x\, (D(x) \wedge H(y, x)) \to \forall y\, (H(x, y) \to \forall x\, (D(x) \to V(y, x)))\bigr].$$

Let $\varphi_T^+ = \psi_T^+ \to ((\exists x\, (D(x) \to q) \to p) \to p)$, a positive formula in the individual variables $x, y$. Then $\varphi_T^+$ is not in [$\mathbf{QInt}$](quantified-intuitionistic-logic-qint.md) if and only if $T$ tiles $\mathbb N \times \mathbb N$.

## Depends on

- [Quantified intuitionistic logic $\mathbf{QInt}$](quantified-intuitionistic-logic-qint.md)

## Proof depends on

None.

## Expansion

- Prove that if a [Kripke model](../kripke-models-for-iqc.md) refutes $\varphi_T^+$ at a world $w$ in such a way that, for each individual $d$ of $w$, some world above $w$ makes $D(d)$ true and $q$ false, then $T$ tiles $\mathbb N \times \mathbb N$ (used without proof in Rybakov and Shkatov, 2019, proof of Lemma 3.1, citing R. Kontchakov, A. Kurucz and M. Zakharyaschev, *Undecidability of first-order intuitionistic and modal logics with two variables*, 2005).
- Prove that if $T$ tiles $\mathbb N \times \mathbb N$, then some [Kripke model](../kripke-models-for-iqc.md) with $q$ false at every world and $p$ false exactly at its root refutes $\varphi_T^+$ at its root (used without proof in Rybakov and Shkatov, 2019, proof of Lemma 3.1, citing R. Kontchakov, A. Kurucz and M. Zakharyaschev, *Undecidability of first-order intuitionistic and modal logics with two variables*, 2005).

## Sources

- M. Rybakov and D. Shkatov, "Undecidability of first-order modal and intuitionistic logics with two variables and one monadic predicate letter", *Studia Logica* 107(4):695–717, 2019, doi:10.1007/s11225-018-9815-7; read as arXiv:1706.05060v5, <https://arxiv.org/abs/1706.05060v5>: Section 3.2 and Lemma 3.1 with its proof.

# Quadrant tilings reduce to positive two-variable intuitionistic formulas

A first-order formula is *positive* if it is built from atomic formulas and $\top$ with $\wedge$, $\vee$, $\to$, $\exists$ and $\forall$, so that $\bot$ does not occur in it. A finite set $T$ of tile types, each a tuple of colours $t = (\mathit{left}(t), \mathit{right}(t), \mathit{up}(t), \mathit{down}(t))$, *tiles* $\mathbb N \times \mathbb N$ if some $\tau : \mathbb N \times \mathbb N \to T$ has $\mathit{up}(\tau(i, j)) = \mathit{down}(\tau(i, j + 1))$ and $\mathit{right}(\tau(i, j)) = \mathit{left}(\tau(i + 1, j))$ for all $i, j$. For every such $T$, the positive formula $\varphi_T^+$, in the individual variables $x, y$, with two binary predicate letters, finitely many monadic ones and two propositional variables, is not in [$\mathbf{QInt}$](quantified-intuitionistic-logic-qint.md) if and only if $T$ tiles $\mathbb N \times \mathbb N$.

## Depends on

- [Quantified intuitionistic logic $\mathbf{QInt}$](quantified-intuitionistic-logic-qint.md)

## Proof depends on

None.

## Expansion

- Define the positive formula $\varphi_T^+$ of a finite set of tile types $T$ (Rybakov and Shkatov, Section 3.2).
- Prove that if a [Kripke model](../kripke-models-for-iqc.md) refutes $\varphi_T^+$ at a world $w$ in such a way that, for each individual $d$ of $w$, some world above $w$ makes $D(d)$ true and $q$ false, then $T$ tiles $\mathbb N \times \mathbb N$ (used without proof in Rybakov and Shkatov, proof of Lemma 3.1, citing Kontchakov, Kurucz and Zakharyaschev).
- Define the Kripke model that Kontchakov, Kurucz and Zakharyaschev build from a tiling of $\mathbb N \times \mathbb N$ by $T$ (used without definition in Rybakov and Shkatov, proof of Lemma 3.1, citing Kontchakov, Kurucz and Zakharyaschev).
- Prove that if $T$ tiles $\mathbb N \times \mathbb N$, then that Kripke model, with $q$ false at every world and $p$ false exactly at the root, refutes $\varphi_T^+$ (used without proof in Rybakov and Shkatov, proof of Lemma 3.1, citing Kontchakov, Kurucz and Zakharyaschev).

## Sources

- M. Rybakov and D. Shkatov, "Undecidability of first-order modal and intuitionistic logics with two variables and one monadic predicate letter", *Studia Logica* 107(4):695–717, 2019, doi:10.1007/s11225-018-9815-7; read as arXiv:1706.05060v5, <https://arxiv.org/abs/1706.05060v5>: Section 3.2 and Lemma 3.1 with its proof.

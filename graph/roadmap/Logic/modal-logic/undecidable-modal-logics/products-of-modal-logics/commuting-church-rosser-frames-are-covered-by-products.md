# Commuting frames with the Church–Rosser property are covered by products

Let $\mathfrak F = \langle W, R_1, R_2 \rangle$ be a bimodal frame with the following three properties, for all $x, y, z \in W$:

- if $x R_1 y R_2 z$, then $x R_2 y' R_1 z$ for some $y'$;
- if $x R_2 y R_1 z$, then $x R_1 y' R_2 z$ for some $y'$;
- if $x R_1 y$ and $x R_2 z$, then $y R_2 u$ and $z R_1 u$ for some $u$.

Then for every $w \in W$ there are two frames $\mathfrak U = \langle U, S_1 \rangle$ and $\mathfrak V = \langle V, S_2 \rangle$, each of them a directed tree with a root, and a map $f \colon U \times V \to W$ that sends the pair of the roots to $w$ and is a
[bounded morphism](../../kripke-semantics/bounded-morphism.md) of frames for both relations from the [product](products-and-commutators-of-modal-logics.md) $\mathfrak U \times \mathfrak V$ to $\mathfrak F$.

The image of $f$ consists of the worlds that can be reached from $w$ by finitely many steps along $R_1$ and $R_2$. The three properties hold in every product frame. They are expressed by the formulas $\mathrm{com}_{12}$ and $\mathrm{chr}_{12}$.

## Depends on

- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md)
- [Bounded morphism](../../kripke-semantics/bounded-morphism.md), for each of the two relations

## Proof depends on

None.

## Expansion

A good expansion adds the case of frames whose relations satisfy further Horn conditions, such as transitivity, and compares the construction with the proofs of D. Gabbay and V. Shehtman for products of modal logics; their place is to be found.

## Sources

- A. Kurucz, "Combining modal logics", in *Handbook of Modal Logic*, Elsevier, 2007, pp. 869–924, doi:10.1016/S1570-2464(07)80018-8, Theorem 21, for the consequence that products and commutators of such logics agree (not read; unverified). The form given here and its proof are derived here.

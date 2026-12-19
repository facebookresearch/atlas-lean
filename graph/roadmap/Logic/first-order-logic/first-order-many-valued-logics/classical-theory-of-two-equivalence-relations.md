# Classical first-order theory of two equivalence relations

The *classical first-order theory of two equivalence relations*, written $\mathbf{CE}$, is formulated in the classical first-order language without equality, constant symbols or function symbols whose only non-logical symbols are two distinct binary predicate symbols $\equiv_1$ and $\equiv_2$, with a countably infinite set of individual variables equipped with a fixed effective enumeration $(v_i)_{i \in \mathbb{N}}$, the propositional connectives $\wedge$, $\vee$, $\to$, $\bot$ (with $\neg \varphi$ abbreviating $\varphi \to \bot$ and $\top$ abbreviating $\bot \to \bot$), and the quantifiers $\forall$ and $\exists$.

An *interpretation* (or *model*) of $\mathbf{CE}$ is a structure $\mathcal{M} = (D, \equiv_1^{\mathcal{M}}, \equiv_2^{\mathcal{M}})$ consisting of a nonempty domain $D$ and two [equivalence relations](../../../Order/ordered-sets/equivalence-relation.md) $\equiv_1^{\mathcal{M}}$ and $\equiv_2^{\mathcal{M}}$ on $D$. Given a variable assignment $v : \mathrm{Var} \to D$, the classical truth value $\|S\|_{\mathcal{M}, v} \in \{\bot, \top\}$ of a formula $S$ is defined inductively by the standard Boolean operations for the connectives, $\|x \equiv_i y\|_{\mathcal{M}, v} = \top$ if and only if $v(x) \equiv_i^{\mathcal{M}} v(y)$ ($i \in \{1, 2\}$), $\|(\forall x)\varphi\|_{\mathcal{M}, v} = \top$ if and only if $\|\varphi\|_{\mathcal{M}, v[d/x]} = \top$ for all $d \in D$, and $\|(\exists x)\varphi\|_{\mathcal{M}, v} = \top$ if and only if $\|\varphi\|_{\mathcal{M}, v[d/x]} = \top$ for some $d \in D$, where $v[d/x]$ agrees with $v$ except for sending $x$ to $d$. A formula $S$ is *valid in $\mathbf{CE}$* when $\|S\|_{\mathcal{M}, v} = \top$ for every interpretation $\mathcal{M}$ of $\mathbf{CE}$ and every variable assignment $v$ into its domain.

A formula of $\mathbf{CE}$ is in *prenex conjunctive normal form* when it has the form

$$
Q^* \bigwedge_{m=1}^{r} \left(\bigwedge_{j=1}^{p_m} (x_{m,j} \equiv^{(m,j)} y_{m,j}) \to \bigvee_{k=1}^{q_m} (u_{m,k} \equiv'^{(m,k)} v_{m,k})\right),
$$

where $Q^* = (Q_1 z_1)\cdots(Q_n z_n)$ is a prefix of $n \geq 0$ quantifiers with $Q_i \in \{\forall, \exists\}$, each symbol $\equiv^{(m,j)}$ and $\equiv'^{(m,k)}$ is either $\equiv_1$ or $\equiv_2$, $r, p_m, q_m \geq 0$, an empty conjunction denotes $\top$, and an empty disjunction denotes $\bot$.

## Depends on

- [Equivalence relation](../../../Order/ordered-sets/equivalence-relation.md)

## Proof depends on

None.

## Sources

- A. Janiczak, "Undecidability of some simple formalized theories", *Fundamenta Mathematicae* 40:131-139, 1953, <https://doi.org/10.4064/fm-40-1-131-139>, read in the open archive copy at <https://www.impan.pl/shop/publication/transaction/download/product/93904?download.pdf>: Section 1, axioms (1)-(6), pp. 131-132, and Section 2, theory $\mathbf{T}_2$ without identity, p. 134.
- M. Baaz, A. Ciabattoni and C. G. Fermüller, "Monadic Fragments of Gödel Logics: Decidability and Undecidability Results", in *Logic for Programming, Artificial Intelligence, and Reasoning (LPAR 2007)*, Lecture Notes in Computer Science 4790, Springer, 2007, pp. 77–91, doi:10.1007/978-3-540-75560-9_8 (not read; unverified); read in the authors' 15-page copy at <https://www.logic.at/staff/agata/lpar07.pdf>, whose page numbers are cited: Section 4, p. 7 (the classical theory $\mathbf{CE}$ of two equivalence relations and its prenex conjunctive normal form).

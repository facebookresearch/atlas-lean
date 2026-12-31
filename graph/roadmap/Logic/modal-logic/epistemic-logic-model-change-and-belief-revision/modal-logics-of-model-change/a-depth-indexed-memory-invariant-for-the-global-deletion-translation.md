# A depth-indexed memory invariant for the global deletion translation

Let $\varphi$ be a monomodal memory formula, let $s$ be a propositional
letter absent from $\varphi$, and put $d=\mathrm{md}(\varphi)$, the maximum
nesting depth of diamonds after expanding abbreviations. Use
$\mathrm{Struct}$ and $\mathrm{Tr}$ from the
[global sabotage translation](global-sabotage-translation.md) with this same $s$.

Let $M=(W,R,V)$ be a Kripke model and $w\in W$ satisfy
$M,w\models\mathrm{Struct}(\varphi)$.
Put $X=W\setminus V(s)$. Let $D$ consist of the endpoints of paths from $w$
of length at most $d$ in $R$ that stay in $X$, including the path of length
zero. Paths may repeat worlds. For $x\in D$, write $m(x)$ for its unique
successor in $V(s)$ in $M$.
Different sources may have the same marker world.

For any $B\subseteq D$, define

$$
R_B=R\setminus\{(x,m(x)):x\in B\},\qquad M_B=(W,R_B,V).
$$

The set $B$ may be infinite. This defines a model by set difference, not by
an infinite sequence of modal operations. Write $M|_X$ for the restriction
with relation $R\cap(X\times X)$ and valuation $p\mapsto V(p)\cap X$.

For every subformula $\chi$ of $\varphi$ and every path from $w$ to $u$
in $X$ of length $j$ with $j+\mathrm{md}(\chi)\le d$,

$$
M_B,u\models\mathrm{Tr}(\chi)
\quad\Longleftrightarrow\quad (M|_X,B),u\models\chi.
$$

The right side uses memory $B$. The structural condition is imposed on the
original model $M$, not on $M_B$.

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Monomodal memory logic](monomodal-memory-logic.md)
- [Modal depth of a memory-logic formula](memory-logic-modal-depth.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Translation of memory logic into global sabotage logic](global-sabotage-translation.md)

## Proof depends on

- [Unique successor with a given letter under global sabotage](unique-successor-by-global-sabotage.md)
- [Relation after deletion of one edge](delete-rel.md)
- [Valuation under an edge update](update-valuation.md)

## Expansion

Separate the guarded path bound from the memory update at its endpoint.
Account for repeated remembering even at distance $d$.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, [*Satisfiability for relation-changing logics*](https://doi.org/10.1093/logcom/exy022), *Journal of Logic and Computation* 28(7) (2018), 1443–1470. Locators refer to the author's 2018 copy, not the version of record: §4.2.1, p. 18 (not read; unverified), Definition 26 and Propositions 27 and 28, p. 19 (not read; unverified), and Lemma 29 and its proof, pp. 19–20 (not read; unverified), for the construction in proper normal form. The invariant for arbitrary subformulas and memory sets is derived here.

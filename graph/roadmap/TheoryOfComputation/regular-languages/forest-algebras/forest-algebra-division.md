# Division of forest algebras

A forest algebra $(H_1,V_1)$ *divides* $(H_2,V_2)$ if it is a quotient of a subalgebra of $(H_2,V_2)$. Write $(H_1,V_1)\prec(H_2,V_2)$ for this relation. The quotient map is a homomorphism onto both sorts, preserving the action.

In the restricted-action presentation, the subalgebra has a horizontal submonoid $K\subseteq H_2$ and vertical actions on $K$ induced by a submonoid $W\subseteq V_2$. Each element of $W$ sends $K$ into itself, and $W$ contains the left and right insertions of every element of $K$. The vertical sort of the subalgebra is the quotient of $W$ by equality of its actions on $K$; this makes the action on $K$ faithful. Since $0\in K$ and these insertions send $0$ to every element of $K$, one may write $K=W0$.

## Depends on

- [Forest algebra](forest-algebra.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, [“Wreath products of forest algebras, with applications to tree logics”](https://arxiv.org/pdf/1208.6172v2), *Logical Methods in Computer Science* 8(3:19), 2012, §4.2, p. 10 (definition of division and the faithful reduction in the proof of Lemma 4.1).
- M. Bojańczyk and I. Walukiewicz, [“Forest algebras”](https://www.labri.fr/perso/igw/Papers/igw-forest2.pdf), in *Logic and Automata: History and Perspectives*, Amsterdam University Press, 2008; Note 3.10 in the linked author's copy (the operations of a subalgebra include both insertions).

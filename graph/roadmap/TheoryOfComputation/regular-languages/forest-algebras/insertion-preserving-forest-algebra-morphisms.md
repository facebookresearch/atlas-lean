# Insertion-preserving forest algebra morphisms

Let $(H,V)$ and $(H',V')$ be forest algebras. Write $\iota_L(h)=h+1$ and $\iota_R(h)=1+h$ for left and right insertion in the source, and $\iota'_L,\iota'_R$ for the corresponding operations in the target. In the two-sorted signature of Bojańczyk and Walukiewicz, a morphism is a pair of monoid homomorphisms $\alpha_H:H\to H'$ and $\alpha_V:V\to V'$ preserving the action and both insertions. Thus for every $v\in V$ and $h\in H$,

$$ \alpha_H(vh)=\alpha_V(v)\alpha_H(h), $$

and for every $h\in H$,

$$ \alpha_V(\iota_L(h))=\iota'_L(\alpha_H(h)),\qquad \alpha_V(\iota_R(h))=\iota'_R(\alpha_H(h)). $$

## Depends on

- [Forest algebra axioms](forest-algebra-axioms.md)
- [Homomorphisms of forest algebras](forest-algebra-homomorphisms.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk and I. Walukiewicz, “Forest algebras”, in [*Logic and Automata: History and Perspectives*](https://archive.illc.uva.nl/TLG/index.php%3Fpage=10_1_3_2.html), Amsterdam University Press, 2008, §3, pp. 110–112: insertion notation and the three preservation equations immediately after Note 3.4.
- M. Bojańczyk, H. Straubing and I. Walukiewicz, [“Wreath products of forest algebras, with applications to tree logics”](https://arxiv.org/pdf/1208.6172v2), *Logical Methods in Computer Science* 8(3:19), 2012, §4.1, p. 9 (the insertion elements and the action equation).

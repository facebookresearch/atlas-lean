# Forest algebra axioms

A *forest algebra* consists of a horizontal monoid $(H,+,0)$, a vertical monoid $(V,\cdot,1)$, and a left action of $V$ on the **set** $H$, written $(v,h)\mapsto vh$. The horizontal monoid is not assumed commutative. The action and the horizontal operation satisfy the following axioms:

- **Action:** $(vw)h=v(wh)$ and $1h=h$ for all $v,w\in V$ and $h\in H$.
- **Faithfulness:** if $v,w\in V$ satisfy $vh=wh$ for every $h\in H$, then $v=w$.
- **Insertions:** for each $h\in H$ there are elements $1+h$ and $h+1$ in $V$ such that, for every $g\in H$,

    $$ (1+h)g=g+h,\qquad (h+1)g=h+g. $$

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bojańczyk and I. Walukiewicz, “Forest algebras”, in [*Logic and Automata: History and Perspectives*](https://archive.illc.uva.nl/TLG/index.php%3Fpage=10_1_3_2.html), Amsterdam University Press, 2008, §3, pp. 110–111 (the two monoids, the action and the left and right insertion operations).
- M. Bojańczyk, H. Straubing and I. Walukiewicz, [“Wreath products of forest algebras, with applications to tree logics”](https://arxiv.org/pdf/1208.6172v2), *Logical Methods in Computer Science* 8(3:19), 2012, §4.1, p. 9 (horizontal and vertical monoids, faithful monoidal left action and the two insertions).

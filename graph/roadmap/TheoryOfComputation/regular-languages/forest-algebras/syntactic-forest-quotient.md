# The syntactic quotient and its projection

For a language $L\subseteq H_A$ of forests over a finite alphabet $A$, its *syntactic forest algebra* is the quotient

$$
(H_L,V_L)=(H_A/{\sim_L^H},\ V_A/{\sim_L^V}).
$$

Horizontal addition, vertical multiplication, the action, and the two insertions are induced respectively by $s+t$, $pq$, $ps$, $s+\square$, and $\square+s$ on representatives. The horizontal and vertical identities are the classes of the empty forest and the empty context. The action is faithful: two context classes that act alike on every forest class are equal by the definition of $\sim_L^V$. Thus the quotient is a forest algebra; it need not be finite.

The *syntactic morphism* $\alpha_L:A^\Delta\to(H_L,V_L)$ sends each forest or context to its class in the corresponding sort. It is surjective on both sorts, and preserves the action and both insertions.

## Depends on

- [Syntactic equivalence of forests](syntactic-equivalence-of-forests.md)
- [Syntactic equivalence of forest contexts](syntactic-equivalence-of-contexts.md)

## Proof depends on

- [The syntactic equivalences form a forest algebra congruence](syntactic-forest-congruence.md)

## Sources

- M. Bojańczyk and I. Walukiewicz, [“Forest algebras”](https://www.labri.fr/perso/igw/Papers/igw-forest2.pdf), in *Logic and Automata: History and Perspectives*, Amsterdam University Press, 2008; in the linked author's copy, Definition 3.13 and the following paragraph (well-defined quotient and faithfulness); paragraph following Proposition 3.14 (possible infinitude).
- M. Bojańczyk, L. Segoufin and H. Straubing, [“Piecewise testable tree languages”](https://arxiv.org/pdf/1208.5129v2), *Logical Methods in Computer Science* 8(3:26), 2012, §3, p. 7 (quotient and projection).

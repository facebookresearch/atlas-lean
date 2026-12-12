# Recognition of a forest language by a morphism

Fix a finite alphabet $A$, and write $A^\Delta=(H_A,V_A)$ for the [forest algebra](forest-algebra.md) of ordered $A$-forests and their one-hole contexts. Let $L\subseteq H_A$. A homomorphism $\alpha=(\alpha_H,\alpha_V):A^\Delta\to(H,V)$ recognizes $L$ if there is a subset $X\subseteq H$ such that

$$
L=\alpha_H^{-1}(X).
$$

The inverse image is taken on the horizontal sort. Here a homomorphism is a pair of monoid homomorphisms preserving the action: $\alpha_H(ps)=\alpha_V(p)\alpha_H(s)$ for every context $p$ and forest $s$. In the 2012 convention, $(H,V)$ recognizes $L$ if it admits such a homomorphism; neither component is required to be onto, and $H$ and $V$ need not be finite.

In Bojańczyk and Walukiewicz's 2008 convention, the morphism is also required to preserve both insertions and be onto both sorts. The insertions send a forest $s$ to $s+\square$ and $\square+s$, respectively, and send its horizontal image $h$ to $h+1$ and $1+h$ in the target. The chapter calls $L$ *recognizable* when a finite forest algebra recognizes it in this sense.

## Depends on

- [Forest algebra](forest-algebra.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, [“Wreath products of forest algebras, with applications to tree logics”](https://arxiv.org/pdf/1208.6172v2), *Logical Methods in Computer Science* 8(3:19), 2012, §§4.1–4.2, pp. 9–10 (action compatibility and recognition).
- M. Bojańczyk and I. Walukiewicz, [“Forest algebras”](https://www.labri.fr/perso/igw/Papers/igw-forest2.pdf), in *Logic and Automata: History and Perspectives*, Amsterdam University Press, 2008; in the linked author's copy, §3, the preservation equations preceding Lemma 3.6, and Definition 3.7 (surjective recognition and finiteness).

# Existential-universal sentences about finite nice bipartite posets translate into sentences about free lattices

There is a computable translation of $\exists\forall$-sentences about posets into sentences about lattices that holds in every free lattice when the poset sentence holds in all finite nice bipartite posets, and fails in every large enough free lattice otherwise.

A *bipartite poset* has a set $A$ of maximal elements and its complement $B$ consists of minimal elements; it is *nice* if $|A|, |B| \ge 3$ and every element has at least two comparable and at least one incomparable element on the other side. $\mathbf F_\kappa$ is the free lattice on $\kappa$ generators, in the language $\{\le\}$.

**Lemma (Nation and Paolini).** For every $\exists\forall$-sentence $\varphi$ in the language of posets one can compute a sentence $\varphi_*$ in the language of lattices such that:

1. if every finite nice bipartite poset satisfies $\varphi$, then every free lattice satisfies $\varphi_*$;
2. if $\varphi$ fails in a finite nice bipartite poset $Q$, then $\varphi_*$ fails in $\mathbf F_\kappa$ for every cardinal $\kappa \ge |Q|$.

## Depends on

- [Free lattices](free-lattices.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [The doubly minimal join covers of a canonical meet in a free lattice are its joinand sets](doubly-minimal-join-covers-of-canonical-meets.md)

## Proof depends on

See Expansion for the canonical-form prerequisites.

## Proof sketch

For join-irreducible $w$, the source gives a first-order formula for $w\,E\,u$. Its predicate $\Psi(w)$ requires a proper meet below no free generator and makes $U=\{u:w\,E\,u\}$ into a nice bipartite poset. The join-cover result makes $U$ finite. Relativize the existential and universal quantifiers of $\varphi$ to $U$, and universally quantify the resulting implication over all $w$ satisfying $\Psi$. This proves the positive direction.

For the negative direction, give each $q\in Q$ its own free generator $x_q$, and let $\xi(q)=\bigwedge_{r\ge q}x_r$. Inclusion of these principal upper sets reverses the order of the corresponding meets, so $\xi$ is an order embedding. Form

$$w_Q=\bigwedge_{a\in A}\left(\xi(a)\vee\bigvee_{b\in B,\ b\not\le a}\xi(b)\right).$$

Lemma 4.3 checks canonical form and $\Psi(w_Q)$; its joinand set is exactly $\xi(Q)$. Thus the failed instance of the quantified sentence on $Q$ is a counterexample to the universal translation at this $w_Q$. No elementary embedding of the free lattices is needed.

## Expansion

Link the definability of $E$ on join-irreducibles (§3) and the canonical-form criterion (Lemma 3.1). Spell out the witnesses and generator tests in Lemmas 3.3 and 4.3, including why no new $E$-members appear when more free generators are available.

## Sources

- J. B. Nation and G. Paolini, "Elementary properties of free lattices III: Undecidability of the full theory", *Proceedings of the American Mathematical Society* 154(11):4893–4901, 2026, doi:10.1090/proc/17766; read as arXiv:2511.13149v1, <https://arxiv.org/abs/2511.13149v1>: Definitions 2.4 to 2.6, Lemmas 3.1 to 3.3 and Section 4 (Notation 4.2, Lemmas 4.3 and 4.4).

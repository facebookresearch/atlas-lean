# Prefix reduction from a stacking map

Suppose $G$ is stackable over a finite inverse-closed generating set $X$ not containing $1$. Fix a witnessing tree and bounded flow. Let $N$ be the set of tree normal forms and $\phi:N\times X\to X^*$ the stacking map.

For $y\in N$ and $a\in X$, use the following rules on a **prefix** of a word, leaving the suffix unchanged:

- Replace $ya$ by $y\phi(y,a)$ if $ya\notin N$ and $y$ does not end in $a^{-1}$.
- Replace $yaa^{-1}$ by $y$ if $ya\in N$.

These rules give a convergent prefix-rewriting system for $G$. They present $G$ as a monoid when read as relations. No infinite sequence of rewrites is possible, and the irreducible words are precisely the words in $N$. In particular, every maximal reduction of a word representing $g$ ends at the same word, the tree normal form of $g$.

## Depends on

- [Stackable group](stackable-group.md)
- [Bounded flow on a Cayley graph](bounded-cayley-flow.md)
- [Reachable normal form](../../../ComputerScience/programming-language-semantics/abstract-rewriting-systems/normal-form.md)

## Proof depends on

- [König's lemma for finitely branching graphs](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md): applied to the descendants of an edge under successive replacements.

## Sources

- M. Brittenham, S. Hermiller and D. Holt, [*Algorithms and topology of Cayley graphs for groups*](https://shermiller.github.io/Susan_Hermiller/webppr/autostackable.pdf), Journal of Algebra 415 (2014), 112–136, Proposition 1.2 and §3, the rules immediately before Lemma 3.2, the lemma and its proof (pp. 3 and 11–12 of the authors' copy).

# Computing the syntactic semigroup from the minimal automaton

Let $A$ be a finite alphabet and let $L\subseteq A^+$ be regular. In the minimal deterministic automaton for $L$ (viewed as a language of $A^*$ excluding the empty word), let $\tau_w$ be the transformation of its states induced by reading $w$. The map $[w]\mapsto\tau_w$ identifies $S(L)$ with the transition semigroup $\{\tau_w:w\in A^+\}$, with transformations multiplied in reading order. Take nonempty products of the single-letter transformations, without adjoining an identity for the empty word.

## Depends on

- [Syntactic semigroup of a language of nonempty words](../syntactic-semigroup-of-a-language.md)
- [Minimized DFA](../../../minimization/minimal-deterministic-automaton/minimized-dfa.md)
- [Transition transformation of a word](../../syntactic-monoid/transition-transformation.md)

## Proof depends on

- [Syntactic equivalence via transition actions](../../syntactic-monoid/syntactic-rel-iff-transition-action-eq.md)
- [The syntactic monoid is the transition monoid of the minimized presentation](../../../minimization/the-syntactic-monoid-is-the-transition-monoid-of/syntactic-monoid-equiv-transition-monoid-3.md)
- [The isomorphism for the minimized automaton on words](../../../minimization/the-syntactic-monoid-is-the-transition-monoid-of/syntactic-monoid-equiv-transition-monoid-4.md)

## Sources

- J.-É. Pin, “Syntactic semigroups,” *Handbook of Formal Languages*, vol. 1 (Springer, 1997), [author’s copy](https://www.irif.fr/~jep/PDF/HandBook.pdf), §§3.3–3.4, pp. 12–14 of the author’s copy (the transition semigroup is the image of $A^+$, and the minimal automaton computes $S(L)$).

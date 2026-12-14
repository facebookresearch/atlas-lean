# Locally testable languages

Let $A$ be an alphabet, finite or not. A language $L \subseteq A^+$ is *locally testable* if it is obtained in finitely many steps from the empty language, $A^+$ and the languages $\{x\}$, $xA^*$, $A^*x$ and $A^*xA^*$ with $x \in A^+$ by union, intersection and complement in $A^+$. It is *positively locally testable* if it is obtained in this way without complement.

## Related topics

- [The empty word is excluded](not-mem-nil.md): a locally testable language never contains the empty word.
- [Positive local testability implies local testability](of-positive.md): a positively locally testable language is locally testable.
- [Finite-window consequence of local testability](exists-window.md): membership in a locally testable language depends only on the prefixes and suffixes of length less than $n$ and the factors of length $n$ of a word, for some $n \ge 1$.

## Sources

- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746, author's copy <https://www.irif.fr/~jep/PDF/HandBook.pdf>: Section 5.3, the description of scanners and the definitions of positively locally testable and locally testable languages. The source takes the alphabet finite; the definition above, for any alphabet, is introduced here.

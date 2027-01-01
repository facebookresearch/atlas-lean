# Locally testable languages

For any alphabet $A$, let $A^*$ be the set of finite words over $A$ and $A^+$ the set of nonempty words.
A language $L \subseteq A^+$ is *locally testable* if it is a Boolean combination of languages of the form
$\{x\}$, $xA^*$, $A^*x$ and $A^*xA^*$ with $x \in A^+$, and *positively locally testable* if it is a
positive Boolean combination of them. Positive combinations use only finite unions and intersections,
including the empty union $\varnothing$ and the empty intersection $A^+$. General Boolean combinations
also allow complements relative to $A^+$.

Intuitively, membership in a locally testable language depends only on the prefixes and suffixes of
length less than $n$ and the factors of length $n$ of a word, for some $n$, as read by a scanner with a
[window of size $n$](exists-window.md).

## Sources

- J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 679–746: Section 5.3, the description of scanners and the definitions of positively locally testable and locally testable languages.

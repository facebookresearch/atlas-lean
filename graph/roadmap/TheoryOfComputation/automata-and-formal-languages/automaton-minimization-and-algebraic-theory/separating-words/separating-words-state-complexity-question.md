# What is the asymptotic order of the separating words function?

What is the asymptotic order of growth of $S(n)$ as $n \to \infty$, where $S(n)$, defined on
[Worst-case separation of equal-length words](worst-case-separation-of-equal-length-words.md), is the largest
[$\operatorname{sep}(w, x)$](separating-two-words-by-a-finite-automaton.md) over distinct binary words $w \ne x$ of length $n$?
That is, for which explicit function $g$ is $S(n) = \Theta(g(n))$? This is the separating words problem, which Demaine, Eisenstat,
Shallit and Wilson state as determining good upper and lower bounds on the worst case, and Chase as determining the asymptotic
behavior of $S(n)$ for binary words of equal length. The question concerns the worst case over all pairs of distinct
words of the same length and complete deterministic automata with a finite nonempty set of states; it is not about one fixed pair of
words, and not about finding a word on which two given automata differ.

## Depends on

- [Separating two words by a finite automaton](separating-two-words-by-a-finite-automaton.md)
- [Worst-case separation of equal-length words](worst-case-separation-of-equal-length-words.md)

## Proof depends on

None.

## Expansion

The [logarithmic lower bound](logarithmic-lower-bound.md) and [Chase's upper bound](chase-upper-bound.md)
leave a gap. The [reduction to the binary alphabet](alphabet-size.md) concerns equal-length words;
[words of unequal lengths](unequal-lengths.md) form a separate case. Add any improved bounds on
separate pages with their sources and proof prerequisites. This page stays a question until a
settling source determines the order of growth of $S(n)$.

## What would settle it

An explicit function $g$ together with an upper bound $S(n) = O(g(n))$ and a matching lower bound $S(n) = \Omega(g(n))$, both for
all sufficiently large $n$. Bounds for restricted automata (permutation automata, for example), for special pairs of words, for
random pairs, or for other machine models such as nondeterministic automata do not settle it.

## Sources

- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, "Remarks on separating words", *Descriptional Complexity of Formal Systems (DCFS 2011)*, Lecture Notes in Computer Science 6808, Springer, 2011, pp. 147–157, doi:10.1007/978-3-642-22600-7_12, author version arXiv:1103.4513v1: Section 1, the definitions of $\operatorname{sep}$ and $S(n)$, the statement of the separating words problem as determining
  good upper and lower bounds on $S(n)$, which the source credits to P. Goralčík and V. Koubek, and its restriction to words of
  equal length.
- Z. Chase, "Separating words and trace reconstruction", *Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of Computing (STOC 2021)*, pp. 21–31, doi:10.1145/3406325.3451118, author version "A new upper bound for separating words", arXiv:2007.12097v3: Section 1, the separating words problem stated as determining the asymptotic behavior of the same function over binary words.
- P. Goralčík and V. Koubek, "On discerning words by automata", *Automata, Languages and Programming (ICALP 1986)*, Lecture
  Notes in Computer Science 226, Springer, 1986, pp. 116–122, doi:10.1007/3-540-16761-7_61, credited by Demaine et al. with
  introducing the problem.
- This question was found through the Left to Solve problem page "Separating words problem",
  <https://lefttosolve.com/p/wpc-separating-words>.

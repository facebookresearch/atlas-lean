# A function into a well-founded preorder attains a minimal value on every nonempty predicate

Let $\iota$ be a type, let $(\alpha, \le)$ be a preordered type whose strict order $<$ (defined by $a < b \iff a \le b \land \neg(b \le a)$) is well-founded, let $f : \iota \to \alpha$ be a function, and let $P$ be a predicate on $\iota$ such that $P(i_0)$ holds for some $i_0 \in \iota$. Then there is an element $i \in \iota$ satisfying $P(i)$ that is minimal for $f$ on $P$: for every $j \in \iota$ with $P(j)$, if $f(j) \le f(i)$ then $f(i) \le f(j)$ (equivalently, no $j \in \iota$ with $P(j)$ satisfies $f(j) < f(i)$).

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `exists_minimalFor_of_wellFoundedLT`, <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Minimal.lean#L221-L223>, with `MinimalFor` (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/Unbundled.lean#L257>).
- J. Donald Monk, *Notes on Set Theory*, July 22, 2024, Chapter 12, proof of Lemma 12.14, p. 178 (choosing an element of a nonempty subset that minimizes an ordinal-valued function), <https://euclid.colorado.edu/~monkd/full.pdf>.

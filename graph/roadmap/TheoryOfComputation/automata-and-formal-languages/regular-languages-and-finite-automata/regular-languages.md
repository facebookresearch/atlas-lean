# Regular languages

Let $\Sigma$ be any alphabet, possibly infinite, and let $L\subseteq\Sigma^*$ be a set of
finite words over it. The language $L$ is *regular* if there is a deterministic automaton
$M$ over $\Sigma$ with finitely many states whose accepted language is exactly $L$.

## Sources

- Fox Thomson, Chris Wong and Rudy Peterson, Mathlib, [`Language.IsRegular`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/DFA.lean#L344-L348).

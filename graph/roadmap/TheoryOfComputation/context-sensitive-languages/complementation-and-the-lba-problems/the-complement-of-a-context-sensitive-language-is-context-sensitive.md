# Context-sensitive languages are closed under complementation

If $L \subseteq T^*$ is the language of a [context-sensitive grammar](../context-sensitive-grammars/is-context-sensitive.md) over a finite
terminal alphabet $T$, then so is $T^+ \setminus L$, the set of nonempty words over $T$ not in $L$; context-sensitive grammars in this sense never
generate the empty word. This settles
the second of Kuroda's problems on linear bounded automata. A language of nonempty words is context-sensitive exactly when it is accepted in
[nondeterministic linear space](../context-sensitive-languages-are-nondeterministic-linear-space.md) (Kuroda), and
[nondeterministic space](../../complexity-classes/nondeterministic-space-is-closed-under-complementation.md) $s(n) \ge \log n$ is closed under
complementation (Immerman; Szelepcsényi).

## Depends on

- [Context-sensitive grammar](../context-sensitive-grammars/is-context-sensitive.md)
- [Language of an unrestricted grammar](../context-sensitive-grammars/language.md)

## Proof depends on

- [Context-sensitive languages are nondeterministic linear space](../context-sensitive-languages-are-nondeterministic-linear-space.md)
- [Nondeterministic space is closed under complementation](../../complexity-classes/nondeterministic-space-is-closed-under-complementation.md)

## Proof sketch

Let $L \subseteq T^+$ be context-sensitive. By Kuroda's theorem $L \in \mathrm{NSPACE}_T(n)$, and since $n \ge \log_2 n$ for $n \ge 1$, the
complement theorem gives $T^* \setminus L \in \mathrm{NSPACE}_T(n)$. A machine that first rejects the empty input shows
$T^+ \setminus L \in \mathrm{NSPACE}_T(n)$, and Kuroda's theorem again makes $T^+ \setminus L$ context-sensitive.

## Sources

- N. Immerman, "Nondeterministic space is closed under complementation", *SIAM Journal on Computing* 17(5):935–938, 1988 (author's version): the introduction (the consequence for context-sensitive languages and Kuroda's question), the main theorem $\mathrm{NSPACE}[s(n)] = \mathrm{co\text{-}NSPACE}[s(n)]$ for $s(n) \ge \log n$, and Corollary 1 on context-sensitive languages with its proof from Kuroda's theorem.

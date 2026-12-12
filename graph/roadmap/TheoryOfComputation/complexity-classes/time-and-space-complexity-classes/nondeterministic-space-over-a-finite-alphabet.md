# Nondeterministic space over a finite alphabet

For a finite alphabet $T$ and a function $s : \mathbb{N} \to \mathbb{N}$, $\mathrm{NSPACE}_T(s)$ is the class of languages over $T$ accepted by nondeterministic Turing machines whose work tapes use $O(s(n))$ cells on inputs of length $n$.

**Definition.** Let $T$ be a finite alphabet and $s : \mathbb{N} \to \mathbb{N}$. A language $L \subseteq T^*$ belongs to $\mathrm{NSPACE}_T(s)$ if there are natural numbers $c_1$, $c_2$ and a nondeterministic Turing machine $M$ with finitely many states, a read-only input tape on which the input $x \in T^*$ is written, and finitely many work tapes over a finite alphabet, such that

1. on every input $x$, every computation path of $M$ visits at most $c_1\, s(|x|) + c_2$ work-tape cells in total, where $|x|$ is the length of $x$, and
2. for every $x \in T^*$, $x \in L$ if and only if some computation path of $M$ on $x$ reaches an accepting state.

The bound applies to every computation path, whether or not it halts, and $s$ is not required to be space constructible.

## Background

- [Nondeterministic space classes](nspace.md): the classes $\mathrm{NSPACE}(s)$ of languages of bitstrings, defined with machines over the boolean alphabet that accept by halting with output $[\mathrm{true}]$.

## Sources

- N. Immerman, "Nondeterministic space is closed under complementation", *SIAM Journal on Computing* 17(5):935–938, 1988, doi:[10.1137/0217058](https://doi.org/10.1137/0217058); read in the author's version <https://people.cs.umass.edu/~immerman/pub/space.pdf>: Theorem 1 and the remark after its proof (space complexity in the sense that "no sequence of choices enables it to scan more than $s(n)$ cells"), footnote 1 (configurations of work tapes, head positions and state), and the reference to the linear space compression theorem in item 4 of the open problems, which makes space $s(n)$ and space $O(s(n))$ the same.
- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979, Section 12.1 (the space-bounded Turing machine model and the linear space compression theorem, Theorem 12.1), cited by the source above (not read here).

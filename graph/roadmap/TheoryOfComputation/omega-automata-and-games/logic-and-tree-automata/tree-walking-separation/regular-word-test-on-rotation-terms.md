# A regular word test on iterates of a rotation term

Let $L$ be recognized by a deterministic tree-walking automaton over a finite ranked alphabet $\Sigma$ with a binary letter $a$ and a nullary letter $c$. Fix a two-port term $t$ over $\{a,c\}$ for which $t(t(*,*),*)$ and $t(*,t(*,*))$ are $L$-equivalent. Write $t^*$ for the smallest set of terms containing the single port $*$ and containing $t(u,v)$ whenever it contains $u$ and $v$.

Let $D$ be **all** the nullary letters of $\Sigma$. There is a regular word language $K\subseteq D^*$ such that for every $n\ge 2$, every $b_1,\ldots,b_n\in D$, and every $n$-port term $s\in t^*$,

$$
b_1\cdots b_n\in K \quad\Longleftrightarrow\quad s(b_1,\ldots,b_n)\in L.
$$

Here $b_i$ fills a port as a one-node tree. The proof rotates each bracketing to the same left comb without changing membership in $L$. A word automaton computes the comb's bottom-up state: it initializes from the first leaf, then combines its current state with the next leaf using $t$. The equivalence above imposes no condition at lengths zero and one.

## Depends on

- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Ranked tree terms and their ports](ranked-tree-terms-with-ports.md)
- [Equivalence of terms in a tree language](tree-language-term-equivalence.md)
- [Regular word languages](../../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [Connecting binary bracketings by rotations](binary-bracketings-connected-by-rotations.md)
- [Deterministic tree-walking automata recognize regular tree languages](tree-walking-languages-are-regular.md)

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), §3, the definition of $t^*$, Lemma 3.4 and its proof (including the left comb).

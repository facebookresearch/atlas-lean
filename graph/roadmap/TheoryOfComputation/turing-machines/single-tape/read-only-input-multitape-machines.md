# Multitape machines with endmarked read-only inputs

Fix three sets: an input alphabet $X$, an index set $J$ of binary arguments, and a set $Y$ of outputs.

**Endmarked reading.** Let $w=w_0w_1\cdots w_{n-1}$ be a finite word over a set $A$. The *mark* read at a position $p\in\mathbb N$ is the left endmarker $\vdash$ when $p=0$, the letter $w_{p-1}$ when $1\le p\le n$, and the right endmarker $\dashv$ when $p>n$; the marks over $A$ thus form the set $\{\vdash\}\cup A\cup\{\dashv\}$. Moving from $p$ in direction $N$ keeps $p$; in direction $L$ it gives $p-1$, truncated at $0$, so position $0$ stays at $0$; in direction $R$ it gives $p+1$ when $p\le n$ and keeps $p$ when $p>n$. A head started at $0$ therefore never leaves $\{0,1,\dots,n+1\}$: the left endmarker, the $n$ letters, and one cell holding the right endmarker.

**Inputs and readers.** An *input* consists of a public word $x$ over $X$ together with a binary word $\mathrm{arg}(j)$ over $\{0,1\}$ for each $j\in J$. A *reader state* gives a position in $\mathbb N$ on the public word and one on each argument word; the *home* reader state has every position $0$. Reading a reader state at an input gives the mark on the public word and the mark on each argument word, as above. Moving a reader state by a direction for the public head and one for each argument head moves every head as above, each on its own word.

**Machines.** A *machine* $N$ with input alphabet $X$, arguments $J$ and outputs $Y$ consists of a finite set $Q$ of states; a start state in $Q$; a finite index set $K$ of work tapes; for each $k\in K$ a finite alphabet $W_k$ together with a blank symbol $b_k\in W_k$; and a *table* that maps a state, the marks read on the public word and on the argument words, and the symbols scanned on the work tapes either to an output in $Y$ or to an *action*. An action consists of a next state, a direction for the public head and one for each argument head, and a write-move over $W_k$ on each work tape $k\in K$.

**Configurations and steps.** A *configuration* of $N$ is a state, a reader state, and a two-way tape over $W_k$ for each $k\in K$. The *initial* configuration has the start state, the home reader state, and for each $k$ the constant tape $\mathrm{init}(b_k)$, whose head is at $0$ and whose cells all hold the blank $b_k$. One *step* at an input applies the table to the configuration's state, to the marks its reader state reads at that input, and to the symbols its work tapes scan. On an output $y$ the machine halts with $y$; on an action it passes to the configuration whose state is the action's next state, whose reader state is the reader state moved by the action's directions, and whose work tape $k$ is the old tape $k$ with the action's write-move performed on it.

The public word and the argument words are read-only: no step writes on them. The work tapes are two-way infinite and start blank.

## Depends on

- [Two-way tapes and head moves](two-way-tapes-and-head-moves.md)

## Proof depends on

None.

## Sources

- OpenAI, [endmarked reading of a word](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L24-L43), [inputs and reader states](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L51-L74) and [machines, configurations and steps](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L92-L126), in `lean/ComparatorChallenges/OneTapeSpace.lean` at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.

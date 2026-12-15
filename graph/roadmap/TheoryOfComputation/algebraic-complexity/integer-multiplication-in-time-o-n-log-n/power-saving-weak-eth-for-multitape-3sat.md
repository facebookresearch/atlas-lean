# Power-saving Weak ETH for multitape 3SAT deciders

A *multitape decision machine* has a finite set of tapes with one designated input tape, a finite tape alphabet with a designated blank symbol, an injective map from the bits $\{0,1\}$ to non-blank symbols, a finite set of control states with an initial state, a transition rule, and an acceptance value in $\{0,1\}$ for each control state. Every tape is infinite in both directions and has one head. On an input word $w\in\{0,1\}^*$ the machine starts in its initial state with the symbols of $w_0,w_1,\dots$ written on the input tape from the cell under its head onward, every other cell of every tape blank. At each step the rule reads the control state and the symbols under all heads. Either it has no transition, and the machine halts, or it gives a new control state, a symbol for each tape and a move of each head by one cell left, none or one cell right; every tape is written under its head and then its head moves, all at once. The machine *answers* $a\in\{0,1\}$ on $w$ within time $t$ if for some $k\le t$ the run from the initial configuration takes exactly $k$ steps to reach a configuration from which the rule has no transition and whose control state has acceptance value $a$.

A CNF on $v$ variables $x_0,\dots,x_{v-1}$ is a finite set of clauses; a clause is a finite set of literals; a literal is a variable index $i<v$ with a sign bit $\sigma\in\{0,1\}$, standing for $x_i$ when $\sigma=1$ and for $\neg x_i$ when $\sigma=0$. Under an assignment $\alpha\in\{0,1\}^v$ a literal is true when $\alpha_i=\sigma$, a clause when one of its literals is true (so the empty clause is false), and a CNF when all its clauses are (so the empty CNF is true). A CNF is satisfiable when some assignment makes it true, and it has width at most three when each of its clauses has at most three literals.

A CNF $F$ on $v$ variables is encoded as a bit string as follows. A natural $k$ is encoded as $1^k0$. A bit string $u_1\cdots u_r$ is *framed* as $1u_1\,1u_2\cdots1u_r\,0$, and a list of items $e_1,\dots,e_s$, each encoded as a bit string, is encoded as $1$, the framed encoding of $e_1$, $1$, the framed encoding of $e_2$, and so on through $e_s$, followed by $0$. The literal $(i,\sigma)$ has code $2i+\sigma$; a clause is the increasing list of its literal codes, each encoded as a natural, and $F$ is the list of its clauses' lists in increasing lexicographic order. The encoding of $F$ is the encoding of the natural $v$ followed by the encoding of that list of lists; $L(F)$ denotes its length.

**Power-saving Weak ETH** is the statement that there do not exist a real $\nu$ with $0<\nu<1$, naturals $C$ and $d$, and one multitape decision machine $M$ such that for every natural $v$ and every CNF $F$ of width at most three on $v$ variables, $M$ answers on the encoding of $F$ whether $F$ is satisfiable ($1$ if it is, $0$ if not) within time $t$ for some natural $t$ with

$$
t\le 2^{C v^{1-\nu}}\,\bigl(1+v+L(F)\bigr)^d.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- OpenAI, [finite multitape machines and their halting answers, CNFs and their bit encoding, power-saving decision and Weak ETH](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean#L19-L173): `FiniteMultiTapeMachine`, `MultiTapeHaltsIn`, the `SAT` and `Encoding` definitions, `PowerSavingDecision` and `WeakETH`, the hypothesis of the Comparator challenge whose statement [`main_of_weakETH`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/Main.lean#L25-L32) proves.

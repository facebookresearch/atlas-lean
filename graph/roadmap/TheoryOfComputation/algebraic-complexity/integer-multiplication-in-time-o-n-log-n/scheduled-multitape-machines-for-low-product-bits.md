# Scheduled multitape machines for the low product bits

A *scheduled multitape machine* $M$ consists of:

- finite sets of tape symbols, control states and tapes, and a finite nonempty set of *choices*;
- an injective map $\beta$ from the bits $\{0,1\}$ to symbols and two further symbols, a *separator* and a *blank*, with no bit symbol equal to either and the separator different from the blank;
- a designated input tape and output tape, and an output offset $o(n)\in\mathbb Z$ for each length $n$;
- a start state, a set of *accepting* control states, and for each choice $s$ a transition rule $\rho_s$;
- optionally, an input layout (below).

Every tape is infinite in both directions, its cells are indexed by the integers, and it has one head. A transition rule reads the control state and the symbols under all heads. Either it has no transition from that configuration, or it gives a new control state and, for each tape, a symbol and a move of the head by $-1$, $0$ or $+1$ cells; every tape is written under its head and then its head moves, all at once.

A word $x\in\{0,1\}^n$ is read most significant bit first: $x=x_0x_1\cdots x_{n-1}$ denotes $\sum_i x_i2^{n-1-i}$. The *low product word* of $x,y\in\{0,1\}^n$ is the word of the lowest $n$ bits of the product of the numbers they denote, most significant bit first. The distance between two words of length $n$ is the number of positions where they differ.

**Initialization.** Without an input layout, on inputs $x,y\in\{0,1\}^n$ the machine starts in its start state with $\beta(x_0),\dots,\beta(x_{n-1})$, the separator and $\beta(y_0),\dots,\beta(y_{n-1})$ in cells $0,1,\dots,2n$ of the input tape, every other cell of every tape blank, and every head at cell $0$. An *input layout* gives instead, for each $n$, a background configuration (control state, contents of every tape and head positions) that does not depend on the inputs, together with two tapes and two start cells $\ell(n)$ and $r(n)$, such that cell $\ell(n)+i$ of the first tape and cell $r(n)+j$ of the second are different cells for all $0\le i,j<n$. The machine then starts from the background configuration with $\beta(x_i)$ written in cell $\ell(n)+i$ of the first tape and $\beta(y_j)$ in cell $r(n)+j$ of the second, for $0\le i,j<n$.

**Runs.** A *schedule* of length $T+1$ is a sequence $s_0,\dots,s_T$ of choices; the run under it applies the rule $\rho_{s_j}$ at step $j$. On inputs $x,y\in\{0,1\}^n$, a schedule gives a *timely accepting run writing* $z\in\{0,1\}^n$ if for some $t\le T$:

- the run makes $t$ steps from the initial configuration, each of $\rho_{s_0},\dots,\rho_{s_{t-1}}$ having a transition when applied, and reaches a configuration $c$;
- the rule $\rho_{s_t}$ has no transition from $c$;
- the control state of $c$ is accepting; and
- for each $i<n$, cell $o(n)+i$ of the output tape holds $\beta(z_i)$ in $c$. Nothing is required of the other cells.

The machine is *sound* if for every $n$ and $T$, every schedule of length $T+1$, all inputs $x,y\in\{0,1\}^n$ and every $z\in\{0,1\}^n$, whenever the schedule gives a timely accepting run on $x,y$ writing $z$, the word $z$ is the low product word of $x$ and $y$.

**Densities.** A density is the fraction of the $2^{2n}$ pairs $(x,y)$ of words in $\{0,1\}^n$ that have a property. The *nondeterministic density* of $M$ at $(n,T)$ is the density of the pairs for which some schedule of length $T+1$ gives a timely accepting run writing some word. The *accurate density* of a schedule of length $T+1$ is the density of the pairs on which it gives a timely accepting run writing a word at distance at most $n/100$ from the low product word of the pair.

## Depends on

None.

## Proof depends on

None.

## Sources

- OpenAI, [tape semantics, the standard initialization, input layouts, machines with choices, words and the low product word, runs, writing an output word, timely runs, densities, soundness and the nondeterministic density](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean#L177-L365): `TM.advance`, `initialConfig`, `InputLayout.load`, `Machine`, `initial`, `run`, `writes`, `timely`, `density`, `accurateDensity`, `Sound` and `nondetDensity`, which the Comparator challenge statement `MainStatement` uses.

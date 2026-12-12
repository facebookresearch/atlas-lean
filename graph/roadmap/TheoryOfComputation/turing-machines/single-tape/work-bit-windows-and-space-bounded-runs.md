# Work-bit windows and space-bounded runs

Fix a machine $N$ with input alphabet $X$, arguments $J$ and outputs $Y$, whose work tapes are indexed by the finite set $K$ with alphabets $W_k$.

**Symbol width.** Write $\operatorname{bitlength}(0)=0$ and $\operatorname{bitlength}(m)=\lfloor\log_2 m\rfloor+1$ for $m\ge1$. The *width* of the work tape $k$ is

$$\mathrm{width}(k)=\max\bigl(1,\operatorname{bitlength}(|W_k|-1)\bigr),$$

where $|W_k|-1$ is truncated at $0$, so a tape whose alphabet has at most one symbol still has width $1$. This is the number of bits one symbol of $W_k$ occupies.

**Windows.** A *window* for $N$ assigns to each $k\in K$ two natural numbers $l_k$ and $h_k$. A configuration *lies in* the window when the head of its work tape $k$ is in the interval $[-l_k,h_k]$ of $\mathbb Z$ for every $k\in K$; the initial configuration, whose heads are all at $0$, lies in every window. The *bit cost* of the window is

$$\sum_{k\in K}(l_k+h_k+1)\,\mathrm{width}(k),$$

the total number of bits of the cells the window allows.

**Space-bounded runs.** Let $i$ be an input of $N$, let $y\in Y$ and let $S\in\mathbb N$. The machine *reaches $y$ on $i$ within $S$ work bits* when there are a window of bit cost at most $S$ and a finite run of steps from the initial configuration which halts with output $y$ and all of whose configurations lie in that window: the initial configuration, every configuration the run passes through, and the configuration at which the table returns $y$. The window is fixed in advance and the same throughout the run. Nothing here bounds the number of steps; the bound is on the work cells the heads may visit and on the bits those cells hold.

## Depends on

- [Multitape machines with endmarked read-only inputs](read-only-input-multitape-machines.md)

## Proof depends on

None.

## Sources

- OpenAI, [runs that keep an invariant](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L45-L49) and [windows, symbol widths, bit cost and the space-bounded run predicate](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L127-L144), in `lean/ComparatorChallenges/OneTapeSpace.lean` at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.

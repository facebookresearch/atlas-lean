# Bit encodings of vertices and a space-bounded edge test

Let $M$ be a nondeterministic multi-tape Turing machine with a finite set of states and
alphabet $\{0,1\}$. Show that there is a constant $c\in\mathbb N$ such that the following holds for
all $t,S:\mathbb N\to\mathbb N$ and languages $L$ of bitstrings satisfying these conditions:

- $M$ decides $L$ in [time $t$](../time-and-space-complexity-classes/ntmdecides-in-time.md)
  and [space $S$](../time-and-space-complexity-classes/ntmdecides-in-space.md). On each input
  $x$, every computation path with at least $t(|x|)$ steps ends halted, every computation path
  visits at most $S(|x|)$ distinct work-tape cells in total, and $x\in L$ exactly when some
  path ends halted with output the single bit $1$.
- $S(n)\ge\lceil\log_2 n\rceil$ for $n\ge1$, with no logarithmic condition at $n=0$.

Put $m(n)=c\max\{S(n),1\}$. There is a family of injections $e_n$ from the
[vertices](vertex.md) for input length $n$ and budget $S(n)$ into the bitstrings of length
$m(n)$, one injection for all inputs of each length, such that:

- for each input $x$ of length $n$, the [configuration graph](config-graph.md) of $M$ on
  $x$ for $S$ has at most $2^{m(n)}$ vertices;
- there exist a deterministic multi-tape machine $D$ over the bits with finitely many states
  and $a,b\in\mathbb N$ such that for every input $x$ of length $n$ and all bitstrings
  $u,v$ of length $m(n)$, $D$ halts on the encoded triple $(x,u,v)$ with the single output
  bit $1$ if there is an edge $C\to C'$ in this graph with $e_n(C)=u$ and $e_n(C')=v$,
  and the single bit $0$ otherwise. Every computation path of $D$ on this triple visits at
  most $aS(n)+b$ distinct work-tape cells in total.

For a bitstring $w$, let $h(w)$ replace each bit $d$ by $1d0$, and let $p(w)$ prefix each
bit of $w$ with $1$ and append one final $0$ to the whole string. The triple encoding is
the concatenation $p(h(x))\,p(h(u))\,h(v)$. For the empty word, $h$ gives the empty word
and $p$ gives the single bit $0$.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
  2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Section 4.1, Claim 4.4 (not read; unverified).
  Claim 4.4 describes reachable configurations by $cS(n)$ bits and gives a CNF formula
  of size $O(S(n))$ for the edge relation. It does not prove that $c\max\{S(n),1\}$ bits
  suffice for all configurations using at most $S(n)$ work-tape cells or that a machine
  can decide the edge relation in space $O(S(n))$.

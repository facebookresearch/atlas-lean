# Finite automata with delay blocks

A finite automaton with delay blocks is a tuple $(L,D,\Sigma,\delta,\ell_s,F)$. The finite set $L$ consists of locations, $\ell_s\in L$ is the start, and $F\subseteq L$ is the set of accepting locations. The machine outputs letters of the alphabet $\Sigma$. Each block $d$ in the finite set $D$ has a delay $t(d)\in\mathbb N$, possibly zero.

At a location $\ell$, the transition relation assigns a set of possible next locations to each of three kinds of label:

- $(\sigma,d)$, with $\sigma\in\Sigma$ and $d\in D$, schedules $\sigma$ for output $t(d)$ time units later;
- $\epsilon$ changes location without scheduling a letter or advancing time;
- $\mathit{tick}$ advances time by one unit without scheduling a letter. It is not an output letter.

A generating run is a finite path following these transitions from $\ell_s$ to a location in $F$. The path of length zero is a generating run when $\ell_s\in F$.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, [*Finite automata with time-delay blocks*](https://doi.org/10.1145/2380356.2380370), EMSOFT 2012, pp. 43–52; [extended version](https://arxiv.org/abs/1207.7019v4), §2, “Automata with delay blocks (ADB)” and “Generation of discrete timed words by ADBs.”

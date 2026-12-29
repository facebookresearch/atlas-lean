# Depth-$d$ formula size and the problem $(\mathrm{AC}^0_d)$-MCSP

Fix an integer $d\ge2$. An *$\mathrm{AC}^0_d$ formula* on the variables $x_1,\dots,x_n$, where $n\ge1$, is a formula of depth at most $d$ whose gates are AND and OR gates of unbounded fan-in and fan-out $1$, each with at least one input (so gates with a single input are allowed), and whose leaves, the *input leaves*, are variables $x_i$ and negated variables $\lnot x_i$. Its *size* $|\varphi|$ is its number of input leaves, and for a Boolean function $f$, $\mathrm{CC}_{\mathrm{AC}^0_d}(f)$ is the least size of an $\mathrm{AC}^0_d$ formula computing $f$. The classes $\mathrm{OR}\circ\mathrm{AC}^0_{d-1}$ and $\mathrm{AND}\circ\mathrm{AC}^0_{d-1}$ consist of the $\mathrm{AC}^0_d$ formulas whose top gate is an OR gate, respectively an AND gate, and $\mathrm{CC}_{\mathrm{OR}\circ\mathrm{AC}^0_{d-1}}(f)$ and $\mathrm{CC}_{\mathrm{AND}\circ\mathrm{AC}^0_{d-1}}(f)$ are the least sizes of formulas of these classes computing $f$.

A Boolean function $f:\{0,1\}^k\to\{0,1\}$ with $k\ge1$ is identified with its [truth table](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md), the string of length $2^k$ listing its values. The *minimum circuit size problem for depth-$d$ formulas* is the language

$$
(\mathrm{AC}^0_d)\text{-MCSP}=\{(T,s)\in\{0,1\}^*\times\mathbb{N} : T \text{ is the truth table of a Boolean function of } k\ge1 \text{ variables and } \mathrm{CC}_{\mathrm{AC}^0_d}(T)\le s\}.
$$

Replacing $\mathrm{AC}^0_d$ by $\mathrm{OR}\circ\mathrm{AC}^0_{d-1}$ or $\mathrm{AND}\circ\mathrm{AC}^0_{d-1}$ gives the corresponding problems for these classes.

## Depends on

- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)

## Proof depends on

None.

## Sources

- Rahul Ilango, "Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]", *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, LIPIcs 151, paper 34, https://doi.org/10.4230/LIPIcs.ITCS.2020.34 (Section 2: truth tables, $\mathrm{AC}^0_d$ formulas and their size, the classes $\mathrm{OR}\circ\mathrm{AC}^0_{d-1}$ and $\mathrm{AND}\circ\mathrm{AC}^0_{d-1}$, and Definition 2.1).

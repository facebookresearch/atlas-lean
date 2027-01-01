# Pairs, functions and finite sequences

In $\mathsf{RCA}_0$ write $\mathbb N$ for the numbers of the theory. Use the numerical
pair code $\langle m,n\rangle=(m+n)^2+m$. For sets $A,B$ of numbers, $A\times B$
denotes the set of such codes with $m\in A$ and $n\in B$. A function $f:A\to B$ is a set
$f\subseteq A\times B$ such that for each $m\in A$ exactly one $n\in B$ satisfies
$\langle m,n\rangle\in f$. Write $f(m)$ for this $n$. A sequence in $B$ is such a graph
with domain $\mathbb N$.

For finite strings, use [Moschovakis’s finite-sequence coding](../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/moschovakis-finite-sequence-coding.md)
within the number sort. Thus the string $(a_0,\ldots,a_{k-1})$ has code
$\prod_{i<k}p_i^{a_i+1}$, where $p_i$ is the prime of index $i$ starting at $p_0=2$.
The empty string has code $1$. For $j\le k$ the prefix of length $j$ has the same
product restricted to $i<j$. Even a string of length two uses this string convention;
the pair notation $\langle m,n\rangle$ above is reserved for coding relations and graphs.

## Depends on

- [Recursive comprehension: RCA₀](rca.md)
- [Moschovakis’s finite-sequence coding](../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/moschovakis-finite-sequence-coding.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, §I.4, pp. 10 and 12
  (pairs and graphs), Definition I.6.5 (strings and prefixes) and §I.13, p. 45
  (coding in the base theory).
- Y. N. Moschovakis, [*Hyperarithmetical Sets*](https://www.math.ucla.edu/~ynm/papers/hyp.pdf),
  author’s survey of 9 November 2016, Appendix, item 4, p. 31 (the specific numerical
  convention chosen here for finite strings).

# Alon–Roichman free-word experiment

Let $G$ be a finite group of order $n\ge 2$, and let $k,m$ be positive integers. The free monoid on the alphabet
$\{a_1,a_1^{-1},\ldots,a_k,a_k^{-1}\}$ consists of words in these formal symbols, including the empty word. Choose a random word $U$ of length $2m$ uniformly from this alphabet, and reduce it in the free group $F_k$ to a word $W$. Write $\ell(W)$ for its reduced length, with $\ell(W)=0$ for the empty word.

The group-assignment step assigns a random element $x_i\in G$ to each generator $a_i$; the formal inverse $a_i^{-1}$ is evaluated as $x_i^{-1}$. The evaluated word is denoted $W(x_1,\ldots,x_k)$, with the empty word evaluated as the identity $1_G$. This is the assignment step of Alon–Roichman, Section 2.1; its sampling convention is an expansion dependency below.

Put

$$
L=2m\left(1-\frac{\ln\ln(2m)}{\ln(2m)}\right),
$$

where $\ln$ is the natural logarithm. Define the following events:

- $A$: $\ell(W)<L$.
- $B$: $\ell(W)\ge L$ and no generator occurs exactly once in $W$, counting a generator and its formal inverse together.
- $C$: neither $A$ nor $B$ occurs, and $W(x_1,\ldots,x_k)=1_G$.

## Depends on

- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)

## Expansion

Specify the probability law of the group-assignment step from Section 2.1, including whether assignments must be distinct. The passages describe a random set and use an exposure denominator $n-2m$; they do not establish an identification with independent uniform assignments or with a Cayley multigraph that retains repeated generators. Keep this definition open until that sampling convention is resolved.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, Lemma 1, construction (a)–(c) and events A–C, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).

# First halves of accepted palindromes

Let $M$ be a nondeterministic finite automaton without silent transitions over an arbitrary alphabet $\Sigma$. Write $Q$ for its set of $n$ states, $I$ for its start states and $F$ for its accepting states. These sets may be empty. Write $L(M)$ for the language accepted by $M$ and $x^R$ for the reversal of a word $x$.

The paired automaton has $n^2$ states, namely $Q\times Q$, with start set $I\times F$. On a letter $a$ it can move from $(s,t)$ to $(u,v)$ exactly when $M$ has transitions from $s$ to $u$ and from $v$ to $t$ on $a$. A pair $(s,t)$ is accepting if and only if $s=t$ or some letter takes $s$ to $t$ in $M$.

This automaton accepts exactly the regular language

$$
\{x\in\Sigma^* : \exists c\in\Sigma^*,\ |c|\le 1 \text{ and } xcx^R\in L(M)\}.
$$

The first half excludes the middle letter of an odd-length palindrome. The empty half is allowed.

## Sources

- T. Anderson, J. Loftus, N. Rampersad, N. Santean and J. Shallit, *Detecting palindromes, patterns and borders in regular languages*, Information and Computation 207 (2009), 1096–1118.

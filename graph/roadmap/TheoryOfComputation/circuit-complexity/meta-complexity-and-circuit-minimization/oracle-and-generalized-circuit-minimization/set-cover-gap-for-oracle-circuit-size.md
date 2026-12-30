# Oracle circuit size of a random lift of a Set Cover instance

Ilango's reduction from Set Cover to MOCSP spreads the universe $[n]$ over the inputs of a random truth table $T$ and gives each set $S_i$ an oracle that reveals $T$ only on the inputs sent into $S_i$. Then $T$ has a small oracle circuit whenever few sets cover $[n]$, and, with high probability, none when every cover is large.

**Theorem (after Ilango).** Let $n$ and $t$ be positive integers, write $\log$ for the logarithm to base $2$, and let $S_1, \ldots, S_t \subseteq [n]$ together cover $[n]$; write $\ell$ for the smallest number of these sets that still cover $[n]$. Let $m \ge (nt)^5$ be a power of two, identify the inputs of a truth table of length $m$ with the numbers in $[m]$ by a fixed bijection, and choose independently and uniformly at random a truth table $T$ of length $m$ and a map $P : [m] \to [n]$, which splits $[m]$ into the parts $P^{-1}(1), \ldots, P^{-1}(n)$. For $S \subseteq [n]$ let $T\langle S \rangle$ denote the length-$m$ truth table that agrees with $T$ at the inputs $y$ with $P(y) \in S$ and is $0$ at all other inputs. Define the oracle function $O$ on pairs $(i, y)$ of a string $i$ of $\lceil \log t \rceil$ bits and a string $y$ of $\log m$ bits by $O(i, y) = T\langle S_{j+1} \rangle(y)$ when the binary value $j$ of $i$ is less than $t$, and $O(i, y) = 0$ otherwise. Then, for the [oracle circuit size](mocsp-circuit-minimization-with-an-input-oracle.md) $\mathrm{CC}^O$, counting wires:

1. $\mathrm{CC}^O(T) \le \ell\,(3 + \log m + \log t) + 4$ for every choice of $T$ and $P$;
2. the probability that $\mathrm{CC}^O(T) \le \ell\,(\log m + \log t)/2$ is $o(1)$ as $nt \to \infty$.

## Depends on

- [MOCSP: circuit minimization with an oracle truth table in the input](mocsp-circuit-minimization-with-an-input-oracle.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page for the circuit of item 1, which builds the constant index bits from an input bit, and a page for the count of oracle circuits with few wires that the union bound of item 2 uses (p. 34:16).

## Sources

- Rahul Ilango, *Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]*, 11th Innovations in Theoretical Computer Science Conference (ITCS 2020), Leibniz International Proceedings in Informatics (LIPIcs) 151, pp. 34:1–34:26, 2020, <https://doi.org/10.4230/LIPIcs.ITCS.2020.34> (CC BY 3.0): §3, the notation $T\langle R \rangle$ and the lift of a set through a random partition, pp. 34:13–34:14, and Theorem 3.1 with Claims 3.2 and 3.3 and its proof, pp. 34:14–34:16. The proof takes $T$ uniformly random as well as $P$ (p. 34:15). Ilango supplies the base construction (Theorem 3.1 and Claim 3.2, pp. 34:14–34:16); the corrected index encoding and bound are derived here.

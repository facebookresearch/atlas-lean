# Reversal-encodings of four-counter runs

Let $M=(C,Q,q_0,\Delta)$ be a four-counter lossy counter machine, with $C=\{c_1,c_2,c_3,c_4\}$. The finite alphabet is $\Sigma=Q\cup\Delta\cup C$; each letter of a data word also carries an equality atom from $\mathbb A$. For a valuation $u$, put

$$
\operatorname{enc}(u)=c_1^{u(c_1)}c_2^{u(c_2)}c_3^{u(c_3)}c_4^{u(c_4)}.
$$

Fix a run $\pi$ from $(p_0,u_0)=(q_0,\mathbf 0)$ with successive instructions $\delta_1,\ldots,\delta_n$ and configurations $(p_i,u_i)$ after instruction $\delta_i$. Its set $\operatorname{Enc}(\pi)$ of reversal-encodings consists of the data words satisfying the following conditions:

**Finite projection.** Erasing the atoms gives the finite word

$$
p_n\delta_n\operatorname{enc}(u_n)\cdots p_1\delta_1\operatorname{enc}(u_1)p_0\operatorname{enc}(u_0).
$$

**Distinctness.** Within each entire valuation block $\operatorname{enc}(u_i)$, all atoms are distinct.

**Matching.** For each instruction $\delta_i$ and each counter $c$, compare occurrences of $c$ in blocks $i$ and $i-1$. A match is an occurrence of $c$ carrying the same atom in block $i-1$.

- If $\delta_i$ increments $c$, every occurrence of $c$ in block $i$ except the last must have a match.
- If it decrements $c$, every occurrence of $c$ in block $i$ must have a match that is **not** the last occurrence of $c$ in block $i-1$.
- If it tests $c$ for zero, neither block contains $c$.
- If it acts on another counter, every occurrence of $c$ in block $i$ must have a match.

The language $L_M$ of reversal-encodings is the union of $\operatorname{Enc}(\pi)$ over all runs $\pi$ from the initial configuration of $M$.

## Depends on

- [Reachability from zero with four lossy counters](four-counter-reachability-from-zero.md)
- [Register automata on data words](register-automata-on-data-words.md)

## Proof depends on

None.

## Sources

- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4#page=29), *Logical Methods in Computer Science* 18(2), article 9 (2022), §8.2.1, equations (8.1)–(8.2), conditions (E1)–(E3.4), and the definition of $L$ on pp. 9:29–30.

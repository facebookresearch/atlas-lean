# Subconjunctions of a minimum AND-rooted formula

Fix $d\ge 2$. Let $\varphi=\bigwedge_{i=1}^t\varphi_i$ be a minimum-leaf AND-rooted formula of depth at most $d$ for a nonconstant Boolean function. For a nonempty subset $A\subseteq\{1,\ldots,t\}$, define $f_A$ to be the conjunction of the children $\varphi_i$ with $i\in A$, evaluated on the same input variables. When $f_A$ is nonconstant, its AND-rooted minimum leaf size is

$$
L_d^{\wedge}(f_A)=\sum_{i\in A}|\varphi_i|.
$$

## Depends on

- [Minimum leaf size with a prescribed output gate](formula-leaf-size.md)

## Proof depends on

The minimality of the given formula; no separate lower bound on the child functions is assumed.

## Sources

- Rahul Ilango, [*Approaching MCSP from Above and Below*](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, §1.4, pp. 34:9–10 (subsets of the children), and Lemma 4.6, p. 34:19 (replacement argument).

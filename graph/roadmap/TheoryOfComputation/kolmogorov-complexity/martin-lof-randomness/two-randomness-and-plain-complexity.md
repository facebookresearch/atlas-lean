# 2-random sequences are exactly the Kolmogorov random sequences

A sequence is Martin-Löf random relative to the halting problem exactly when infinitely many of its prefixes have maximal plain Kolmogorov complexity up to a constant.

**Theorem (Miller, 2004; Nies, Stephan and Terwijn, 2005).** Let $\mu$ be the uniform (fair-coin) measure on Cantor space $2^{\mathbb{N}}$, write $X \upharpoonright n$ for the first $n$ bits of $X \in 2^{\mathbb{N}}$, and call $X$ *Martin-Löf random* if $X \notin \bigcap_m [U_m]$ for every Martin-Löf test $(U_m)$, where $[U]$ is the set of sequences with a prefix in $U$. Let $C$ be plain Kolmogorov complexity, and call $X$ *2-random* if it is Martin-Löf random relative to the halting set $\emptyset'$. Then $X$ is 2-random if and only if there is a constant $c$ such that $C(X \upharpoonright n) \ge n - c$ for infinitely many $n$.

## Expansion

*Kolmogorov random implies 2-random (direct test-to-compression argument).* Suppose $X$ is not 2-random, so $X \in \bigcap_m [V^{\emptyset'}_m]$ for a Martin-Löf test $(V^{\emptyset'}_m)$ relative to $\emptyset'$. Trim it uniformly, so that $\mu([V^{Z}_m]) \le 2^{-m}$ holds for every oracle $Z$ while the test at the oracle $\emptyset'$ is unchanged. Let $K_n$ be the finite approximation of $\emptyset'$ at stage $n$, and let $S_{m,n}$ be the set of strings of length $n$ having a prefix enumerated into $V^{K_n}_m$ within $n$ steps. Then $S_{m,n}$ is computable from $(m, n)$ and has at most $2^{n-m}$ elements. A string $\sigma \in S_{m,n}$ is described by a self-delimiting code for $m$ followed by its index in $S_{m,n}$ written with exactly $n - m$ bits; the decoder recovers $n$ from the total length of the description, which is the extra information plain complexity provides. Hence $C(\sigma) \le n - m + 2\log_2(m+2) + O(1)$ for all $\sigma \in S_{m,n}$. For each $m$, the prefix of $X$ that is enumerated into $V^{\emptyset'}_m$ uses only finitely many bits of $\emptyset'$ and finitely many steps, so $X \upharpoonright n \in S_{m,n}$ for all sufficiently large $n$. Therefore, for every $c$, choosing $m$ with $m - 2\log_2(m+2) - O(1) \gt c$ shows that $C(X \upharpoonright n) \lt n - c$ for all large $n$, so $X$ is not Kolmogorov random.

*2-random implies Kolmogorov random (Miller).* Conversely, for each $c$ let $Q_c$ be the class of $X$ such that $C(X \upharpoonright n) \lt n - c$ for all sufficiently large $n$. Since fewer than $2^{n-c}$ strings of length $n$ have $C \lt n - c$, $Q_c$ has measure at most $2^{-c}$, and it is a countable union of $\Pi^0_2$ classes (the relation $C(\sigma) \lt |\sigma| - c$ is c.e.). The content of Miller's theorem is that these classes are captured by a single Martin-Löf test relative to $\emptyset'$: uniformly in $c$, $Q_c$ is contained in a class that is effectively open relative to $\emptyset'$ and has measure at most $2^{-c + O(1)}$. Then a 2-random $X$ avoids $Q_c$ for some $c$, which is exactly the statement that $C(X \upharpoonright n) \ge n - c$ for infinitely many $n$.

Key unstated prerequisites needed before this node is ready for formalization:

- Martin-Löf randomness relative to an oracle, and uniform trimming of oracle tests so that the measure bound holds at every oracle.
- Plain Kolmogorov complexity, its upper semicomputability, and the counting bound: fewer than $2^{n-c}$ strings of length $n$ satisfy $C(\sigma) \lt n - c$.
- Use of the description length as information for plain complexity (self-delimiting code of $m$ followed by a fixed-length index).
- Miller's covering lemma: uniformly in $c$, the class of sequences all of whose sufficiently long prefixes satisfy $C(X \upharpoonright n) \lt n - c$ is contained in a $\Sigma^0_1(\emptyset')$ class of measure at most $2^{-c+O(1)}$.

## Depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Kolmogorov complexity](../k.md)
- [The Turing jump](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/jump.md)

## Proof depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Kolmogorov complexity](../k.md)
- [The Turing jump](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/jump.md)

## Sources

- J. S. Miller, "Every 2-random real is Kolmogorov random", *Journal of Symbolic Logic* 69 (2004), 907–913, [https://doi.org/10.2178/jsl/1096901774](https://doi.org/10.2178/jsl/1096901774) (main theorem).
- A. Nies, F. Stephan and S. A. Terwijn, "Randomness, relativization and Turing degrees", *Journal of Symbolic Logic* 70 (2005), 515–535, [https://doi.org/10.2178/jsl/1120224726](https://doi.org/10.2178/jsl/1120224726) (the converse direction and the characterization).

# Nies: K-trivial, low for K and low for Martin-Löf randomness coincide

For a set of natural numbers, having initial segments of minimal prefix-free complexity, not lowering prefix-free complexity as an oracle, and not changing Martin-Löf randomness as an oracle are equivalent.

**Theorem (Nies, 2005).** A partial computable $M : 2^{<\mathbb{N}} \rightharpoonup 2^{<\mathbb{N}}$ is *prefix-free* if its domain contains no two strings one of which is a proper prefix of the other; fix a universal prefix-free machine $U$ (for every prefix-free $M$ there is $\rho$ with $U(\rho p) = M(p)$ for all $p$) and let $K(\sigma) = \min\{|p| : U(p) = \sigma\}$ be prefix-free complexity. Let $K^A$ be prefix-free complexity relative to an oracle $A$, and identify $A \subseteq \mathbb{N}$ with its characteristic sequence. The following are equivalent: (i) $A$ is *K-trivial*: there is $b$ with $K(A \upharpoonright n) \le K(0^n) + b$ for all $n$; (ii) $A$ is *low for K*: there is $b$ with $K(\sigma) \le K^A(\sigma) + b$ for all strings $\sigma$; (iii) $A$ is *low for Martin-Löf randomness*: every Martin-Löf random sequence is Martin-Löf random relative to $A$.

## Expansion

(ii) implies (i) by relativizing: $K^A(A\upharpoonright n) \le K(n) + O(1)$. (ii) implies (iii) by the Levin–Schnorr theorem relativized to $A$. The hard directions are (i) implies (ii) and (iii) implies (ii). For (i) implies (ii), Nies's decanter (golden run) method analyses the c.e. approximation to a K-trivial set: K-triviality is witnessed by a bounded request set, and a hierarchy of such sets yields a uniform bound on the oracle uses, showing that every K-trivial set is low for K (and hence $\Delta^0_2$ and superlow). For (iii) implies (ii), Nies combined a result of Kjos-Hanssen with the fact that low for Martin-Löf randomness implies being a base for randomness, and Hirschfeldt–Nies–Stephan's theorem that bases are K-trivial.

Key unstated prerequisites needed before this node is ready for formalization:

- Prefix-free complexity relative to an oracle
- The Kraft–Chaitin bounded request theorem
- The decanter and golden run methods for K-trivial sets

## Depends on

- [Kolmogorov complexity](../k.md)
- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Turing reducibility of predicates](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-reducible-pred.md)

## Proof depends on

- [Kolmogorov complexity](../k.md)
- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Turing reducibility of predicates](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-reducible-pred.md)
- [Kraft's inequality for prefix codes](../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)

## Sources

- A. Nies, "Lowness properties and randomness", *Advances in Mathematics* 197 (2005), 274–305, [https://doi.org/10.1016/j.aim.2004.10.006](https://doi.org/10.1016/j.aim.2004.10.006) (equivalence of K-triviality, lowness for K and lowness for Martin-Löf randomness).

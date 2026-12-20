# Pseudorandom generator built from a given hard truth table

For every $\varepsilon > 0$ there are $c, d \in \mathbb N$ such that the following holds for every sufficiently large $n$. For every Boolean function $f : \{0,1\}^{cn} \to \{0,1\}$ of [circuit complexity](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md) $\mathrm{CC}(f) \ge 2^{\varepsilon c n}$ there is a generator $G_{dn} : \{0,1\}^{dn} \to \{0,1\}^{2^n}$, computable from the seed and the truth table $\mathrm{tt}(f)$ in time $2^{O(n)}$, with [hardness](hardness-of-a-pseudorandom-generator.md) $H(G_{dn}) > 2^n$; the constant in $O(n)$ may depend on $\varepsilon$.

## Depends on

- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [Hardness of a pseudorandom generator](hardness-of-a-pseudorandom-generator.md)

## Proof depends on

- [Nisan–Wigderson generator](../../../pseudorandomness-and-one-way-functions/derandomization/nisanwigderson-generator.md)
- [Combinatorial designs for the Nisan–Wigderson generator](../../../pseudorandomness-and-one-way-functions/derandomization/combinatorial-designs-for-the-nisanwigderson.md)

## Expansion

Known unstated proof prerequisites needed before this node is ready for formalization:

- Amplification of worst-case circuit hardness of a Boolean function to average-case hardness with exponentially small advantage, at a constant-factor increase in input length: Impagliazzo and Wigderson's derandomized XOR lemma, or the local-list-decoding route in Vadhan, *Pseudorandomness*, Chapter 7. [Yao's XOR lemma](../../../pseudorandomness-and-one-way-functions/yao-s-xor-lemma/yao-xor-lemma.md) is the unde-randomized form.

## Sources

- Valentine Kabanets, Jin-Yi Cai, "Circuit Minimization Problem", *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC)*, 2000, https://doi.org/10.1145/335305.335314; read in the full version dated 15 November 1999, ECCC TR99-045, <https://eccc.weizmann.ac.il/report/1999/045/>, whose numbering the locators follow: Theorem 5 (Section 2.2), "the following result that can be readily extracted from [IW97]".
- R. Impagliazzo and A. Wigderson, "P = BPP if E requires exponential circuits: derandomizing the XOR lemma", *Proceedings of the 29th Annual ACM Symposium on Theory of Computing (STOC)*, 1997, pp. 220–229, https://doi.org/10.1145/258533.258590; read in the proceedings version from Wigderson's site, <https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IW97/proc.pdf>, as [IW97] of Kabanets and Cai: Section 2.2, Theorem 2, whose proof combines Theorems 3, 4 and 5 there with Theorem 9 (Section 2.3), the derandomized XOR lemma.

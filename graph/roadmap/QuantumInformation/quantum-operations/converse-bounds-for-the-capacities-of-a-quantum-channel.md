# Converse bounds for the capacities of a quantum channel

Let $\Phi$ be a quantum channel with classical capacity $C(\Phi)$, defined operationally, and let $\chi(\Phi)$ be the
maximum over ensembles $\eta$ of the Holevo quantity of $\Phi(\eta)$. Then

$$C(\Phi) \le \lim_{n \to \infty} \frac{\chi(\Phi^{\otimes n})}{n}.$$

(The Holevo–Schumacher–Westmoreland theorem states that this inequality is an equality.)

## Expansion

- Prove that if $\alpha > 0$ is an [achievable rate](../quantum-shannon-theory/remaining-clauses-of-operational-capacity-definitions.md), $\varepsilon > 0$, $m = \lfloor \alpha n \rfloor \ge 2$, and states $\rho_b$ of the input of $\Phi^{\otimes n}$ and a measurement decode every $b \in \{0, 1\}^m$ with error probability below $\varepsilon/2$, then for a uniformly random message $X \in \{0, 1\}^m$ and the decoded string $Z$, the mutual information satisfies $I(X : Z) \le \chi(\Phi^{\otimes n})$ (Watrous, 2018, proof of Theorem 8.27, (8.138)–(8.142)).
- Prove that in this situation the distribution of $Z$ has Shannon entropy at least $(1 - \varepsilon/2)\, m$ (Watrous, 2018, proof of Theorem 8.27, (8.143)–(8.144)).
- Prove that in this situation the joint distribution of $(X, Z)$ has Shannon entropy less than $1 + m + \varepsilon m / 2$ (Watrous, 2018, proof of Theorem 8.27, (8.145)–(8.147)).
- Prove that for every achievable rate $\alpha > 0$ and every $\varepsilon > 0$, $\chi(\Phi^{\otimes n})/n \ge (1 - \varepsilon)\alpha - 2/n$ for all but finitely many $n$ (Watrous, 2018, proof of Theorem 8.27, (8.148)–(8.149)).
- Prove that $\chi(\Phi^{\otimes n})/n \le C(\Phi)$ for every positive integer $n$ (Watrous, 2018, proof of Theorem 8.27, (8.130)–(8.137), from Theorem 8.26).

## Depends on

- [Quantum channel](quantum-channel.md)
- [Operational classical and quantum capacities](../quantum-shannon-theory/remaining-clauses-of-operational-capacity-definitions.md)
- [Von Neumann entropy and Holevo information](../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Holevo's theorem](../quantum-shannon-theory/holevo-s-theorem.md)
- [Fano's inequality, general form](../../InformationTheory/information-inequalities/fano-s-inequality/fano-inequality-general.md)
- [Fannes–Audenaert inequality](../quantum-states-distances-and-entropy/fannesaudenaert-inequality.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), §8.1.1–8.1.2 and Theorem 8.27 (converse part). <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>

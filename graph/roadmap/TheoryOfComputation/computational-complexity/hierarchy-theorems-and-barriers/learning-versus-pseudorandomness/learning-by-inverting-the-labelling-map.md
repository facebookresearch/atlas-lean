# Learning by inverting the labelling map of a keyed family (Occam form)

Let $F : \kappa \to (\{0,1\}^n \to \{0,1\})$ be a keyed family with finite key set $\kappa$. Its labelling map sends a key $K$ and points $x_1, \ldots, x_m$ to the labelled sample $((x_i, F_K(x_i)))_i$. Let $I$ be any randomized map from labelled samples to keys. Draw $m$ uniform examples of $F_K$ and let $K' = I(\text{sample})$. Then for every $\varepsilon \ge 0$,

$$
\Pr[\mathrm{err}(F_K, F_{K'}) > \varepsilon] \le \Pr[F_{K'} \text{ disagrees with some example}] + |\kappa|\max(1-\varepsilon, 0)^m,
$$

For $\delta > 0$, if $\ln|\kappa| + \ln(1/\delta) \le \varepsilon m$, the last term may be replaced by $\delta$. The same holds averaged over any prior on $K$. If the inverter returns the deterministic key $J(S)$ with probability one on every sample $S$, and its probability of inconsistency is at most $\eta \ge 0$ for every fixed target key, then the learner returning $F_{J(S)}$ learns the class $\{F_k : k \in \kappa\}$ under uniform examples, with error threshold $\varepsilon$ and failure probability at most $\eta + |\kappa| \max(1-\varepsilon, 0)^m$. No running-time assumption is needed.

## Expansion

Statement prerequisites:

- [Learning from uniform random examples](../../../circuit-complexity/learning-under-the-uniform-distribution/learning-from-uniform-random-examples.md)

Proof prerequisites:

- [Union bound over a finite class (the Occam bound)](../../../../ComputerScience/machine-learning/pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/pi-exists-bad-consistent-le.md)

## Sources

- Avrim Blum, Merrick Furst, Michael Kearns and Richard J. Lipton, "Cryptographic Primitives Based on Hard Learning Problems", Advances in Cryptology (CRYPTO 1993), 1993 (background).
- Russell Impagliazzo and Leonid A. Levin, "No Better Ways to Generate Hard NP Instances than Picking Uniformly at Random", Proceedings of the 31st Annual Symposium on Foundations of Computer Science, 1990, §5, Lemma 1 and Proposition 1 (background: preimage mass under a computational inversion hypothesis).

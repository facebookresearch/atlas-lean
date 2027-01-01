# Permutations of ω act on the forcing that adds ω Cohen reals

Let $M$ be a countable transitive model of ZFC and $P = \mathrm{Fn}(\omega \times \omega, 2, \aleph_0)$, ordered by reverse inclusion (which is the same in $M$ and in $V$). For a permutation $\pi\in M$ of $\omega$, let $\pi'$ act on conditions by moving the first coordinate:

$$\pi'(p) = \{((\pi(i), n), p(i, n)) : (i, n) \in \mathrm{dom}(p)\}.$$

Then:

1. $\pi'$ is an order isomorphism of $(P, \le, 1)$ onto itself, with inverse $(\pi^{-1})'$;
2. if $D$ is dense in $P$, then so is $\pi'[D]$;
3. if $G$ is $M$-generic on $P$, then so is $\pi'[G]$, and $M[G] = M[\pi'[G]]$.

## Depends on

- [Cohen forcing Fn(I, 2, ℵ₀)](../generic-extensions/cohen-forcing-conditions.md)
- [Forcing notions and generic filters](../generic-extensions/generic-filter.md)
- [Names and the generic extension M[G]](../generic-extensions/valuation-of-forcing-names.md)

## Proof depends on

- [The generic model theorem](../generic-extensions/generic-model-theorem.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013, Section 19, Lemma 119, pp. 73–74 (stated with its proof left as easy), <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.

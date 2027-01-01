# Forcing with a ccc partial order preserves cardinals

Let $M$ be a countable transitive model of ZFC and $(Q, \le, 1_Q) \in M$ a forcing notion that has
the countable chain condition in $M$: every antichain of $Q$ (set of pairwise incompatible
conditions) that belongs to $M$ is countable in $M$. Let $G$ be $M$-generic on $Q$. Then:

1. (Covering) for every function $f\colon \alpha \to \beta$ in $M[G]$ with $\alpha, \beta$
   ordinals, there is $F\colon \alpha \to M$ in $M$ with $f(\xi) \in F(\xi)$ and $F(\xi)$ countable
   in $M$ for every $\xi < \alpha$;
2. every cardinal of $M$ is a cardinal of $M[G]$.

The countable chain condition is evaluated in $M$: it is the property defined under Martin's axiom
for partial orders, read for the preorder $Q$ and relativized to $M$.

## Depends on

- [Countable chain condition](../martin-s-axiom/is-ccc.md)
- [The generic model theorem](generic-model-theorem.md)
- [Valuation of forcing names and the generic extension](valuation-of-forcing-names.md)

## Proof depends on

- [The forcing theorem](forcing-theorem.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 12, Definition 72, and Section 13, Definition 75, Lemma 78 and the remark after it (the
  covering property implies that ccc forcing preserves cardinals); Section 15, Definition 90 and
  Lemmas 92–93 (the $\theta$-chain condition, with the $\aleph_1$-chain condition equal to the
  countable chain condition),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.

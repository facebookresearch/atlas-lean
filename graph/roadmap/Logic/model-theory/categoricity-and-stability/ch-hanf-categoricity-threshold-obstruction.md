# A CH obstruction at the countable Hanf threshold

This is the statement that, assuming $2^{\aleph_0}=\aleph_1$, there is an abstract elementary class in a countable relational language (countably many relation symbols in total, each of finite arity) with Löwenheim–Skolem number exactly $\aleph_0$ that has two nonisomorphic models at $\beth_{\omega_2}=\beth_{\operatorname{ord}((2^{\aleph_0})^+)}$ and, at every cardinal $\mu\ge\beth_{\operatorname{ord}((2^{\aleph_1})^+)}$, a model, any two models of size $\mu$ being isomorphic.

The class consists of set-coded relational structures with an isomorphism-invariant coherent strong-substructure partial order refining substructure, closed under unions of nonempty ordinal chains strongly in every common strong upper bound. A Löwenheim–Skolem bound $\theta$ is at least $\aleph_0$ and the language size and yields strong submodels containing any specified subset $A$ of size at most $|A|+\theta$. No amalgamation or tameness is assumed.

It concerns the threshold in Shelah's eventual categoricity conjecture for abstract elementary classes, which Vasey states as Conjecture 1.2 ("An AEC that is categorical in a high-enough cardinal is categorical on a tail of cardinals."); the specific thresholds above are those of the comparator statement, not the preprint's.

## Depends on

- AEC axioms and cardinal arithmetic, including ordinal-indexed beth and exact Löwenheim–Skolem number.

## Proof depends on

- Construction of the relational class, two models at the endpoint and a separate uniqueness-and-existence argument throughout the tail.

## Expansion

Verify coherence and chain unions for the actual relational construction. Compute the endpoint using CH and distinguish the two endpoints; do not replace this by failure of eventual categoricity.

## Sources

- S. Vasey, *Shelah's eventual categoricity conjecture in universal classes: part I*, arXiv:1506.07024 (v11, 2017), Conjecture 1.2 and Remark 1.3; published in *Annals of Pure and Applied Logic* (2017), <https://doi.org/10.1016/j.apal.2017.03.003>.
- OpenAI, [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CHObstruction.lean#L96-L102) and [its definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CHObstruction.lean).

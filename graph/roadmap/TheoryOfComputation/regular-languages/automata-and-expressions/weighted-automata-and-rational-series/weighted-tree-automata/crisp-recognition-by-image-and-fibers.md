# Crisp recognition by finite image and recognizable fibers

Let $\Sigma$ be a finite ranked alphabet with a nullary symbol, $T_\Sigma$ its ground trees, $B$ a
strong bimonoid and $r:T_\Sigma\to B$ a weighted tree language. There exists a crisp-deterministic
weighted tree automaton over $\Sigma$ and $B$ whose initial algebra semantics is $r$ if and only if
$\operatorname{im}(r)$ is finite and, for every $b\in B$, the tree language
$\{t\in T_\Sigma:r(t)=b\}$ is recognizable.

## Depends on

- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)
- [Bottom-up finite tree automata](../../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)

## Proof depends on

- [The minimal deterministic tree automaton is unique](../../../../omega-automata-and-games/logic-and-tree-automata/minimal-deterministic-tree-automaton.md)

## Expansion

Separate the proof through finite algebras and recognizable step mappings: Lemma 5.1 identifies the
semantics of a finite algebra and its related crisp-deterministic automaton; Lemma 5.3 obtains a
partition into recognizable step languages and constructs an automaton in the reverse direction.

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §2.2 and §5, Lemma 5.3, equivalence of (i) and (v), pp. 20–21.

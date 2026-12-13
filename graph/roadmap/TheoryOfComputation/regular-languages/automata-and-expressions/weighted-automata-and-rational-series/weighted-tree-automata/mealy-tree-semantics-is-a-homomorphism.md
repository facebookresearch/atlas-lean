# The Mealy simulation is a homomorphism of tree algebras

For a Mealy machine $M$ with word alphabet $\Delta$, give the carrier of its prefix-function strong
bimonoid a $\Sigma_M$-algebra structure: interpret the nullary symbol $e$ by the identity map, and
each unary state symbol $q$ by $f\mapsto f\circ\nu'_q$, where $\nu'_q$ is the extended state map.
The initial algebra semantics $r_M$ of the one-state simulation is a homomorphism from the
$\Sigma_M$-term algebra to this algebra: $r_M(e)=\mathrm{id}$ and $r_M(q(t))=r_M(t)\circ\nu'_q$ for
every state symbol $q$ and tree $t$.

## Depends on

- [The one-state weighted tree automaton of a Mealy machine](mealy-machine-as-a-one-state-weighted-tree-automaton.md)
- [The prefix-function strong bimonoid](prefix-function-strong-bimonoid.md)

## Proof depends on

- [Value of a monadic tree in the Mealy simulation](value-of-a-monadic-mealy-tree.md)

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §8.2, Lemma 8.3 and its proof, p. 38.

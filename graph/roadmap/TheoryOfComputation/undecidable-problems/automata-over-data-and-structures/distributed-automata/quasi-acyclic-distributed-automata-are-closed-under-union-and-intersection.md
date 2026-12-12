# Quasi-acyclic distributed automata are closed under union and intersection

A [distributed automaton](distributed-automata.md) is *quasi-acyclic* when its state diagram has no
directed cycles other than self-loops, as that page defines. Both automata below are over one
and the same finite alphabet $\Sigma$ and in the $1$-relational form $(Q, \iota, \delta, F)$
of that page, in which quasi-acyclicity is defined.

**Theorem (Kuusisto and Reiter).** For quasi-acyclic automata $\mathcal{A}_1$ and
$\mathcal{A}_2$ over the same alphabet $\Sigma$, quasi-acyclic distributed automata recognize
$L(\mathcal{A}_1) \cup L(\mathcal{A}_2)$ and $L(\mathcal{A}_1) \cap L(\mathcal{A}_2)$: the
class of languages of pointed graphs they recognize is closed under union and intersection
(Lemma 8 of arXiv:1705.02609v2).

The source obtains this from a standard product construction, similar to the one
employed for finite automata on words, and observes that quasi-acyclicity is preserved by it;
it gives no further detail, and none is claimed here.

## Depends on

- [Distributed automata](distributed-automata.md)

## Proof depends on

The product construction for distributed automata and the observation that it preserves
quasi-acyclicity, both of which the source states without further prerequisites.

## Sources

- A. Kuusisto and F. Reiter, "Emptiness problems for distributed automata", *Information and Computation* 272, article 104503, 2020, doi:10.1016/j.ic.2019.104503; conference version in *GandALF 2017*, Electronic Proceedings in Theoretical Computer Science 256, pp. 210–222, 2017, doi:10.4204/EPTCS.256.15. Section 6 of the version arXiv:1705.02609v2: arXiv:1705.02609v2: Section 6, Lemma 8 and the paragraph before it, with the definition
  of quasi-acyclicity at the start of that section.

# Hooper's theorem: the immortality problem for Turing machines is undecidable

Hooper proved that no algorithm decides, given a deterministic Turing machine, whether it has an immortal configuration: a state, a head position and an arbitrary (possibly infinite) tape content from which the machine never halts.

**Theorem (Hooper, 1966).** A *Turing machine* $M = (Q, \Gamma, \delta)$ consists of finite nonempty sets $Q$ of states and $\Gamma$ of tape symbols and a partial transition function $\delta \colon Q \times \Gamma \rightharpoonup Q \times \Gamma \times \{-1, +1\}$. A *configuration* is a triple $(q, \tau, h)$ with $q \in Q$, an arbitrary tape content $\tau \colon \mathbb{Z} \to \Gamma$ (no blank symbol or finiteness condition is imposed) and a head position $h \in \mathbb{Z}$. If $\delta(q, \tau(h)) = (q', b, d)$, the successor configuration is $(q', \tau', h + d)$, where $\tau'$ agrees with $\tau$ except that $\tau'(h) = b$; if $\delta(q, \tau(h))$ is undefined, the configuration is *halting*. A configuration is *immortal* if no configuration reached from it in finitely many steps is halting, and $M$ is *mortal* if it has no immortal configuration. Then the set of (codes of) Turing machines that have an immortal configuration is not decidable: there is no algorithm that, given a Turing machine $M$, decides whether $M$ is mortal.

## Expansion

The proof reduces the halting problem for machines started on a blank tape. From a machine $M$ one constructs a machine $M'$ such that $M'$ has an immortal configuration if and only if $M$ does not halt from the blank tape. One direction is easy: a configuration of $M'$ that encodes a faithful, never-ending simulation of $M$ is immortal. The difficulty is the converse, because a configuration of $M'$ may carry arbitrary tape contents that encode no legitimate computation, and $M'$ cannot inspect an unbounded portion of the tape to reject it. Hooper's construction overcomes this with recursive simulation: whenever the simulation of $M$ would rely on tape cells that $M'$ has not itself prepared, $M'$ first starts a fresh, nested simulation of $M$ from a blank segment in the region it is about to use, and only resumes the outer simulation after the nested one completes. An analysis of the nesting shows that every infinite run of $M'$ must contain complete simulations of arbitrarily long blank-tape runs of $M$, so if $M$ halts from the blank tape then every run of $M'$ halts.

A useful companion fact, by compactness of $\Gamma^{\mathbb{Z}}$ (König's lemma), is that a mortal machine halts from every configuration within a uniform number of steps; hence the set of mortal machines is computably enumerable, and the theorem shows it is not computable. The problem differs from the uniform halting problem, which quantifies only over configurations whose tape contains finitely many non-blank symbols.

Key unstated prerequisites needed before this node is ready for formalization:

- Undecidability of the halting problem for Turing machines started on a blank tape.
- The recursive simulation construction of $M'$ and the lemma that every infinite run of $M'$ contains arbitrarily long faithful blank-tape simulations of $M$.
- Compactness of the configuration space (König's lemma), giving the uniform halting-time bound for mortal machines.

## Depends on

None.

## Proof depends on

- [Some multi-stack machine has an undecidable halting set](../../computability/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)

## Sources

- P. K. Hooper, "The undecidability of the Turing machine immortality problem", *Journal of Symbolic Logic* 31(2) (1966), 219–234, [https://doi.org/10.2307/2269811](https://doi.org/10.2307/2269811) (main theorem).

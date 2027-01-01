# Circular runs and halting of 3-counter machines are effectively inseparable

The set of machine–input pairs on which a deterministic 3-counter machine runs circularly and the set on which it halts are effectively inseparable.

With the coding $\mathcal{M} \mapsto \ulcorner \mathcal{M} \urcorner$ and the pairing $[x, y]$ of [effectively inseparable sets](effectively-inseparable-sets.md), let

$$
\mathcal{C} = \{ [\ulcorner \mathcal{M} \urcorner, x] \mid \mathcal{M} \text{ runs circularly on } x \}, \qquad
\mathcal{H} = \{ [\ulcorner \mathcal{M} \urcorner, x] \mid \mathcal{M} \text{ halts on } x \},
$$

where $\mathcal{M}$ ranges over [deterministic 3-counter machines](deterministic-three-counter-machines.md), "runs circularly" is as on [circular runs](circular-runs-of-counter-machines.md), and $x$ over $\mathbb{N}$. A machine that runs circularly on $x$ does not halt on $x$, so $\mathcal{C} \cap \mathcal{H} = \varnothing$.

**Theorem (Kuznetsov).** $\mathcal{C}$ and $\mathcal{H}$ are effectively inseparable.

## Depends on

- [Effectively inseparable sets](effectively-inseparable-sets.md)
- [Deterministic 3-counter machines](deterministic-three-counter-machines.md)
- [Circular runs of 3-counter machines](circular-runs-of-counter-machines.md)

## Proof depends on

- [Merging two partial recursive functions on the natural numbers](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/merging-two-partial-recursive-functions.md)

## Expansion

The printed proof (pp. 21–22) builds a computable function $F$ on $[[u, v], w]$ that runs the machines coded by $u$ and $v$ side by side on $[w, w]$ by means of a universal algorithm, takes a 3-counter machine computing $F$ by Proposition 1 of the source, extends it by $\mathrm{jzdec}(q_F, \mathsf{a}, q_{F'}, p)$ and $\mathrm{jzdec}(p, \mathsf{a}, p, p)$, and hardcodes the first argument by Lemma 2. Proposition 1, that the partial functions $f : \mathbb{N} \rightharpoonup \mathbb{N}$ computed by 3-counter machines are exactly the computable ones, is credited to R. Schroeppel, *A two counter machine cannot calculate $2^N$*, MIT AI Memo 257, 1972, an unrefereed memo. Lemma 2 (p. 21) states that for every machine $\mathcal{M}$ and number $x$ there is a machine $\mathcal{M}_x$ computing $y \mapsto f([x, y])$ when $\mathcal{M}$ computes $f$, with $x \mapsto \ulcorner \mathcal{M}_x \urcorner$ computable; its proof relies on a particular 3-counter machine for $z \mapsto z(z+1)/2$, which is not printed. The proof of the theorem also uses that the machine obtained by hardcoding $[u, v]$ runs circularly on $w$ when the extended machine runs circularly on $[[u, v], w]$, which follows from the construction of $\mathcal{M}_x$ but not from the statement of Lemma 2. A good expansion links pages for the universality of 3-counter machines on unary input (Proposition 1), for a universal 3-counter machine or an equivalent simulation, and for Lemma 2 with the transfer of circular runs. Leads: M. L. Minsky, *Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines*, Annals of Mathematics 74(3):437–455, 1961, and [Simulation of single-tape Turing machines by three-counter and four-counter machines](../../../../../TheoryOfComputation/turing-machines/universal-machines/tag-and-counter-universality/minsky-four-counter-tm-simulation.md).

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 4.2, the sets $\mathcal{C}$ and $\mathcal{H}$, p. 19; Theorem 9, Lemma 2 and their proofs, pp. 21–22; Section 3.1, Proposition 1, p. 9.

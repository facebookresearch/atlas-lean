# Languages of reversal-bounded counter machines are closed under reversal

For a word $w = a_1 \cdots a_m$ let $w^R = a_m \cdots a_1$, and for a language $L$ let $L^R = \{w^R : w \in L\}$.

Let $k \ge 1$ and $l \ge 0$. There is an algorithm that computes, from a nondeterministic one-way $l$-reversal-bounded $k$-counter machine $M$, another such machine, with the same $k$ and $l$, that accepts $L(M)^R$. So each class $\mathrm{NCM}(k, l)$ of the languages of [reversal-bounded counter machines](reversal-bounded-counter-machines.md) is effectively closed under reversal.

The bound $l$ need not grow, although a run of $M$ may end with nonzero counters.

## Depends on

- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)

## Proof depends on

None.

## Expansion

A good expansion first replaces $M$ by a machine whose accepting runs end with all counters zero, without additional reversals, and then runs this machine backwards.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, <https://doi.org/10.1142/S0129054118400051>, in the numbering of arXiv:1903.03001v1, proof of Corollary 4 (not read; unverified), for the use of this closure for $\mathrm{NCM}(1, 1)$.

The proof is derived here.

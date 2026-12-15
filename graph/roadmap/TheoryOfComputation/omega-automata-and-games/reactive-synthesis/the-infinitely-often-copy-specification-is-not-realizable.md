# Echoing every datum of a finite prefix infinitely often is not realizable by a register transducer

Let $S_1 = \{(u\#v, u\#w) : u \in \mathrm{DW}_f,\ v \in \mathrm{DW},\ \text{every datum of } u \text{ occurs infinitely often in } w\}$, where $\mathrm{DW}_f$ and $\mathrm{DW}$ are the finite and infinite data words over a finite alphabet with a separator $\#$. No [register transducer](register-transducer-synthesis-from-data-word.md) $I$ with finitely many registers answers every input $x \in \mathrm{DW}_f\#\mathrm{DW}$ with an output $I(x)$ such that $(x, I(x)) \in S_1$.

## Depends on

- [Register transducer synthesis from data-word specifications](register-transducer-synthesis-from-data-word.md)

## Proof depends on

None.

## Sources

- L. Exibard, E. Filiot and P.-A. Reynier, "Synthesis of Data Word Transducers", *Logical Methods in Computer Science* 17(1), 2021, paper 22, doi:10.23638/LMCS-17(1:22)2021; read as arXiv:1905.03538v5, <https://arxiv.org/abs/1905.03538v5>: proof of Theorem 3.3.

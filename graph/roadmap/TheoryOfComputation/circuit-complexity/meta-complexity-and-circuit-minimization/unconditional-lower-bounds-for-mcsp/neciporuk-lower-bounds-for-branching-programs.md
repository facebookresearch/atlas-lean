# Nečiporuk's lower bounds for branching programs

Logarithms are to base $2$. There is an absolute constant $C>0$ with the following property. Let $n=mv$ for positive integers $m$ and $v$, let $f:\{0,1\}^n\to\{0,1\}$ be a Boolean function, let $V_1,\dots,V_m$ be pairwise disjoint sets of $v$ positions each with $V_1\cup\dots\cup V_m=\{1,\dots,n\}$, and let $c_i(f)$ be the [number of subfunctions](number-of-subfunctions-on-a-block.md) of $f$ on $V_i$. Suppose that $c_i(f)\ge3$ for every $i$. Then, for [branching programs](deterministic-nondeterministic-and-parity-branching-programs.md), whose size counts their labeled edges:

1. every deterministic branching program computing $f$ has size at least

    $$
    C\sum_{i=1}^{m}\frac{\log c_i(f)}{\log\log c_i(f)};
    $$

2. every nondeterministic branching program computing $f$, and every parity branching program computing $f$, has size at least

    $$
    C\sum_{i=1}^{m}\sqrt{\log c_i(f)}.
    $$

Cheraghchi et al. state both bounds, as $\Omega(\cdot)$ of the same sums, for such partitions. The condition $c_i(f)\ge3$ makes every term defined and positive, and it implies that $f$ depends on some variable of every block.

## Remarks

The source's claims beyond the statement above. Beame, Grosshans, McKenzie and Segoufin (Section 1, pp. 1–2) attribute the deterministic bound to Nečiporuk, the nondeterministic bound to an observation of Pudlák, and its extension to parity branching programs to Karchmer and Wigderson. For an arbitrary partition $V_1,\dots,V_p$ into nonempty blocks, writing $r_{V_i}(f)$ for the number of subfunctions on $V_i$, they prove the deterministic bound $\sum_i\lceil\tfrac16\log r_{V_i}(f)/\log\log r_{V_i}(f)\rceil$ over the blocks with $r_{V_i}(f)\ge4$ (Section 7, Proposition 7.1 with Definition 4.1), and, for functions that depend on all their variables, the nondeterministic and parity bound $\sum_i\lceil\sqrt{\tfrac12\log r_{V_i}(f)}-1\rceil$ (Lemma 3.1 and Propositions 3.2 and 3.3), counting size as the number of vertices other than the two sinks. The version read is their arXiv preprint.

## Depends on

- [Deterministic, nondeterministic and parity branching programs](deterministic-nondeterministic-and-parity-branching-programs.md)
- [Number of subfunctions on a block of variables](number-of-subfunctions-on-a-block.md)

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", *38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021)*, LIPIcs 187, paper 23, https://doi.org/10.4230/LIPIcs.STACS.2021.23 (Theorem 25, which credits Nečiporuk and refers to Theorem 15.1 of Jukna's *Boolean Function Complexity*; Section 2.4 for the models and the size measure; Section 4 for $c_i(f)$).
- Paul Beame, Nathan Grosshans, Pierre McKenzie, Luc Segoufin, "Nondeterminism and an abstract formulation of Nečiporuk's lower bound method", arXiv:1608.01932v1, 2016, https://arxiv.org/abs/1608.01932v1 (Section 1, pp. 1–2, for the attributions; Definitions 2.5 to 2.8 for their model, whose arcs carry the bit read at their tail; Lemma 3.1 and Propositions 3.2 and 3.3; Definition 4.1; Section 7 with Proposition 7.1).

# Fooling randomized one-work-tape machines

Fix a finite work-tape alphabet $\Gamma$ with a distinguished blank symbol. Let $N,m,q,t$ be positive integers and $0<\varepsilon<1$. A map $G\colon\{0,1\}^m\to\{0,1\}^N$ $\varepsilon$-fools randomized one-work-tape machines over $\Gamma$ with at most $q$ states and time bound $t$ if every such machine $M$ satisfies

$$
\left|\Pr[M(X,R)=1]-\Pr[M(G(Z),R)=1]\right|\leq\varepsilon,
$$

where $X$, $Z$, and $R$ are independent uniform strings of lengths $N$, $m$, and $t$, respectively. The machine has a two-way read/write work tape over $\Gamma$, initially blank, and separate one-way read-only input and random tapes containing its input and $R$. Each step can consume at most one fresh random bit. The bound $t$ applies to every $N$-bit input and every coin string, and the machine outputs a bit.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, and Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS (2021), doi:10.4230/LIPIcs.STACS.2021.23, Section 2.5, Definition 13, p. 23:11; machine model in Section 2.2, pp. 23:8–23:9.

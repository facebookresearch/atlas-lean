# AC$^0$ translation of polylogarithmic-fan-in TC$^0$ formulas

In the sequent-calculus framework of Bonet, Domingo, Gavaldà, Maciel, and Pitassi, $\mathrm{TC}^0$-Frege formulas with threshold and parity connectives of polylogarithmic fan-in are translated into $\mathrm{AC}^0$-Frege formulas by replacing each threshold and parity connective with a constant-depth $\mathrm{AC}^0$ counting formula built from truth-table adders.

**Sequent calculi.** Formulas of the Bonet–Domingo–Gavaldà–Maciel–Pitassi $\mathrm{TC}^0$-Frege system are built from propositional variables using unbounded-fan-in connectives $\wedge$, $\vee$, $\mathrm{Th}_t$, $\oplus_1$, $\oplus_0$, and $\neg$:

- $\mathrm{Th}_t(A_1, \dots, A_r)$ is interpreted as true if and only if at least $t$ of $A_1, \dots, A_r$ are true;
- $\oplus_b(A_1, \dots, A_r)$ ($b \in \{0, 1\}$) is interpreted as true if and only if the number of true $A_i$ is congruent to $b$ modulo $2$.

Each connective $\wedge$, $\vee$, $\mathrm{Th}_t$, $\oplus_b$ acts on the multiset of its arguments, so commutativity is implicit. The constants $0$ and $1$ abbreviate $x \wedge \neg x$ and $x \vee \neg x$ for a fixed variable $x$.

Sequents are pairs of sets of formulas written $A_1, \dots, A_p \to B_1, \dots, B_q$, representing that the conjunction of the left-hand formulas implies the disjunction of the right-hand formulas. The initial sequents are: (1) $A \to A$ for any formula $A$; (2) $\to \wedge()$ and $\vee() \to$; (3) $\oplus_1() \to$ and $\to \oplus_0()$; (4) $\mathrm{Th}_t() \to$ for $t \ge 1$, and $\to \mathrm{Th}_0(A_1, \dots, A_r)$ for $r \ge 0$. The structural rules are weakening, contraction, and permutation, and the cut rule derives $\Gamma, \Gamma' \to \Delta, \Delta'$ from $\Gamma, A \to \Delta$ and $\Gamma' \to A, \Delta'$. For $r \ge 1$ and $t \ge 1$ (with the subscript of $\oplus$ taken modulo $2$), the ten logical introduction rules are:

1. (Negation-left) from $\Gamma \to A, \Delta$, derive $\neg A, \Gamma \to \Delta$;
2. (Negation-right) from $A, \Gamma \to \Delta$, derive $\Gamma \to \neg A, \Delta$;
3. (And-left) from $A_1, \wedge(A_2, \dots, A_r), \Gamma \to \Delta$, derive $\wedge(A_1, \dots, A_r), \Gamma \to \Delta$;
4. (And-right) from $\Gamma \to A_1, \Delta$ and $\Gamma \to \wedge(A_2, \dots, A_r), \Delta$, derive $\Gamma \to \wedge(A_1, \dots, A_r), \Delta$;
5. (Or-left) from $A_1, \Gamma \to \Delta$ and $\vee(A_2, \dots, A_r), \Gamma \to \Delta$, derive $\vee(A_1, \dots, A_r), \Gamma \to \Delta$;
6. (Or-right) from $\Gamma \to A_1, \vee(A_2, \dots, A_r), \Delta$, derive $\Gamma \to \vee(A_1, \dots, A_r), \Delta$;
7. (Mod-left) from $A_1, \oplus_{b-1}(A_2, \dots, A_r), \Gamma \to \Delta$ and $\oplus_b(A_2, \dots, A_r), \Gamma \to A_1, \Delta$, derive $\oplus_b(A_1, \dots, A_r), \Gamma \to \Delta$;
8. (Mod-right) from $A_1, \Gamma \to \oplus_{b-1}(A_2, \dots, A_r), \Delta$ and $\Gamma \to A_1, \oplus_b(A_2, \dots, A_r), \Delta$, derive $\Gamma \to \oplus_b(A_1, \dots, A_r), \Delta$;
9. (Threshold-left) from $\mathrm{Th}_t(A_2, \dots, A_r), \Gamma \to \Delta$ and $A_1, \mathrm{Th}_{t-1}(A_2, \dots, A_r), \Gamma \to \Delta$, derive $\mathrm{Th}_t(A_1, \dots, A_r), \Gamma \to \Delta$;
10. (Threshold-right) from $\Gamma \to A_1, \mathrm{Th}_t(A_2, \dots, A_r), \Delta$ and $\Gamma \to \mathrm{Th}_{t-1}(A_2, \dots, A_r), \Delta$, derive $\Gamma \to \mathrm{Th}_t(A_1, \dots, A_r), \Delta$.

The *size* of a proof is the sum of the sizes of all formulas occurring in it, and its *depth* is the maximum depth of all formulas occurring in it. A family $\{R_n : n \in \mathbb{N}\}$ is a family of *$\mathrm{TC}^0$-Frege proofs* for a family of sequents $\{(\Gamma_n \to \Delta_n) : n \in \mathbb{N}\}$ if there exist constants $c$ and $d$ such that each $R_n$ is a valid proof of $\Gamma_n \to \Delta_n$, has depth at most $d$, and has size at most $(\operatorname{size}(\Gamma_n \to \Delta_n))^c$. The *$\mathrm{AC}^0$-Frege* system is the restriction obtained by omitting the parity and threshold connectives together with their initial sequents and rules.

**$\mathrm{AC}^0$ counting formulas.** Fix a size parameter $n$ (governing fan-in polylogarithmic in $n$, $m = (\log n)^k$, with intermediate binary lengths $j = O(\log \log n)$). Identify multi-output $\mathrm{AC}^0$ circuits with tuples of $\mathrm{AC}^0$ formulas, one per output bit. Define the following seven families of $\mathrm{AC}^0$ circuits and formulas:

1. $\mathrm{TT}^j$: a depth-2 DNF truth-table circuit taking $(\log n)^{1/2}$ binary numbers of bit-length $j$ (used for $j = O(\log \log n)$) and outputting their sum; $\mathrm{TT}^j_l$ denotes its $l$-th output bit.
2. $+^j$: a depth-2 truth-table circuit taking two $j$-bit numbers (used for $j = O(\log \log n)$) and outputting their $(j+1)$-bit sum.
3. $\mathrm{GE}^j$: a depth-2 truth-table formula taking two $j$-bit numbers $x$ and $y$ (used for $j = O(\log \log n)$) and outputting $1$ if and only if $x \ge y$.
4. $\mathrm{EQUIV}^j$: a constant-size depth-2 formula taking two $j$-bit numbers $x$ and $y$ and outputting $1$ if and only if $x \equiv y \pmod 2$, defined by a parity test on their low-order bits.
5. $\mathrm{SUM}^{j, i}(x_1, \dots, x_i)$: a circuit taking $i$ numbers of bit-length $j$ and outputting their sum, defined inductively by $\mathrm{SUM}^{j, 0}() = 0$ and $\mathrm{SUM}^{j, 1}(x_1) = x_1$. For $i > 1$: if $i$ is not a power of $(\log n)^{1/2}$, pad with the minimum number of zeros to a power $i'$ of $(\log n)^{1/2}$ and set $\mathrm{SUM}^{j, i}(x_1, \dots, x_i) = \mathrm{SUM}^{j, i'}(x_1, \dots, x_i, 0, \dots, 0)$; if $i = (\log n)^{s/2}$ for an integer $s \ge 1$, set

    $$
    \mathrm{SUM}^{j, (\log n)^{s/2}}\bigl(x_1, \dots, x_{(\log n)^{s/2}}\bigr) = \mathrm{TT}^{\,j + (s/2 - 1/2)\log\log n}\bigl(A_1, \dots, A_{(\log n)^{1/2}}\bigr),
    $$

    where $A_r = \mathrm{SUM}^{j, (\log n)^{s/2 - 1/2}}(x_{m_{r-1}+1}, \dots, x_{m_r})$ for $1 \le r \le (\log n)^{1/2}$ and $m_t = t(\log n)^{s/2 - 1/2}$ (with $m_0 = 0$).
6. $\mathrm{TH}_t^i(x_1, \dots, x_i) := \mathrm{GE}^{\log i}\bigl(\mathrm{SUM}^{1, i}(x_1, \dots, x_i), t\bigr)$, taking an ordered $i$-tuple of single-bit inputs.
7. $\mathrm{PARITY}_b^i(x_1, \dots, x_i) := \mathrm{EQUIV}^{\log i}\bigl(\mathrm{SUM}^{1, i}(x_1, \dots, x_i), b\bigr)$, taking an ordered $i$-tuple of single-bit inputs.

**$\mathrm{AC}^0$ translation.** An $\mathrm{AC}^0$ formula $A'$ is an *$\mathrm{AC}^0$ translation* of a $\mathrm{TC}^0$ formula $A$ (for parameter $n$) if $A'$ is obtained from $A$ by replacing every threshold connective $\mathrm{Th}_t$ and every parity connective $\oplus_b$ in $A$ with $\mathrm{TH}_t$ and $\mathrm{PARITY}_b$, for some choice of ordering of the multiset arguments at each such connective. The notion extends componentwise to sequents: $\Gamma' \to \Delta'$ is an $\mathrm{AC}^0$ translation of $\Gamma \to \Delta$ when each formula in $\Gamma'$ and $\Delta'$ is an $\mathrm{AC}^0$ translation of the corresponding formula in $\Gamma$ and $\Delta$. Because $\mathrm{Th}_t$ and $\oplus_b$ act on multisets whereas $\mathrm{TH}_t$ and $\mathrm{PARITY}_b$ take ordered tuples, a $\mathrm{TC}^0$ formula or sequent may have multiple distinct $\mathrm{AC}^0$ translations.

## Depends on

- [Bounded-depth Frege proofs](bounded-depth-frege-proofs.md)
- [TC$^0$-Frege (threshold logic)](tc0-frege-systems.md)

## Proof depends on

None.

## Sources

- M. L. Bonet, C. Domingo, R. Gavaldà, A. Maciel, T. Pitassi, ["Non-automatizability of bounded-depth Frege proofs"](https://www.cs.upc.edu/~bonet/revistas/computational_complexity2.pdf), *Computational Complexity* 13 (2004), 47–68, doi:10.1007/s00037-004-0183-5 (author's copy of the published article): Section 3, Definitions 3.1–3.3, pp. 52–54 ($\mathrm{TC}^0$-Frege and $\mathrm{AC}^0$-Frege sequent calculi, following A. Maciel and T. Pitassi (1998) (not read; unverified)); Section 4, items 1–7, pp. 54–57 ($\mathrm{AC}^0$ counting circuits and formulas; item 5 on p. 56 uses $k$ in place of $s$, writes $\mathrm{SUM}^{j, i}$ on the right-hand side of the zero-padding clause, and leaves integer rounding of $(\log n)^{1/2}$ and $\log i$ implicit); Section 6, p. 59 ($\mathrm{AC}^0$ translations of formulas and sequents). Note that the linked pages [TC$^0$-Frege (threshold logic)](tc0-frege-systems.md) (connectives $\neg$ and $\mathsf{Th}_i$) and [Bounded-depth Frege proofs](bounded-depth-frege-proofs.md) (PK cut-depth and refutation formulations over $\wedge, \vee, \neg$) use different presentations of the sequent calculus from Section 3 of Bonet et al. (2004).

# Polynomial-size TC$^0$-Frege refutations of the split Diffie–Hellman formulas

Work in the $\mathrm{TC}^0$-Frege sequent calculus of Bonet, Pitassi, and Raz (over unbounded-fan-in multiset connectives $\wedge$, $\vee$, $\mathrm{Th}_k$, $\oplus_0$, $\oplus_1$, and $\neg$; Section 2, Definitions 2.1–2.2, pp. 1944–1945, coinciding with Section 3 of Bonet et al. 2004 as described on [AC$^0$ translation of polylogarithmic-fan-in TC$^0$ formulas](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/ac0-translation-of-polylog-fanin-tc0-formulas.md)).

For each input bit-length $m \ge 1$, fix a polynomial bound $N = \operatorname{poly}(m)$ (with $N \ge m^2$) bounding both the number of factors and the bit-width of each factor entering the iterated product $\mathrm{PROD}$, let $t$ be the least positive integer such that the product $Q = \prod_{l=1}^t q_l$ of the first $t$ primes has bit-length strictly greater than $N^2$, and fix a separate polynomial bound $M = \operatorname{poly}(m)$ covering the bit-lengths of intermediate sums in the Chinese-remainder computation (including $\sum_{l=1}^t u_l r_l$ before reduction modulo $Q$) and the modular-arithmetic division data modulo $P$, $Q$, and each $q_l$. Fix a bit position of an $m$-bit integer (presented in Bonet–Pitassi–Raz 2000, Section 4, for the least significant bit).

Index the bits of exponents with zero-based indices $0 \le i, j < m$, writing $a = \sum_{i=0}^{m-1} a_i 2^i$, $b = \sum_{j=0}^{m-1} b_j 2^j$, $c = \sum_{i=0}^{m-1} c_i 2^i$, and $d = \sum_{j=0}^{m-1} d_j 2^j$. A nonuniform *split Diffie–Hellman formula*

$$
\mathrm{DH}_m = A_0(P, g, X, Y, \vec{u}, a, b) \wedge A_1(P, g, X, Y, \vec{u}, c, d)
$$

has the following variable split and structure:

- *Shared variables:* $m$-bit integers $P$, $g$, $X$, and $Y$, together with auxiliary shared variables $\vec{u}$ representing:
  - modular powers $g^{2^r} \bmod P$, $X^{2^r} \bmod P$, and $Y^{2^r} \bmod P$ for zero-based shift indices $0 \le r \le 2m$ (including the zero shift $r = 0$, giving $g \bmod P$, $X \bmod P$, and $Y \bmod P$);
  - one-based modular-arithmetic data modulo $P$: multiples $P_s$ for $2 \le s \le M$ and division data $k_s$ and $r_s$ for $1 \le s \le M$ (with $P_1 = P$, $k_0 = 0$, and $r_0 = 1$ in the modular-reduction formula of Section 3.3 and Section 7.3).
- *Private variables:* $m$-bit integers $a$ and $b$ (bits $a_i, b_j$ for $0 \le i, j < m$) for $A_0$, and $m$-bit integers $c$ and $d$ (bits $c_i, d_j$ for $0 \le i, j < m$) for $A_1$.
- *Hardwired constants:* the first $t$ primes $q_1, \dots, q_t$ (with $t$ minimal such that $\operatorname{len}(Q) > N^2$), the Chinese-remainder multipliers $u_1, \dots, u_t \le Q$ (with $u_l \equiv 1 \pmod{q_l}$ and $u_l \equiv 0 \pmod{q_{l'}}$ for $l' \neq l$), lookup tables for $u_l \cdot k$ ($k \le q_l$), and the one-based modular-arithmetic division constants for each $q_l$ and for $Q$.

Using constant-depth polynomial-size $\mathrm{TC}^0$-formulas for addition, subtraction, iterated addition $\mathrm{SUM}$, modular remainder $[\cdot]_P$ and quotient $\operatorname{div}_P$, binary multiplication, and iterated product $\mathrm{PROD}$ (Bonet–Pitassi–Raz 2000, Section 3, pp. 1945–1948; writing $g^{2^r \cdot e}$ for the shared variable $g^{2^r} \bmod P$ when $e = 1$ and $1$ when $e = 0$, and similarly for $X^{2^r \cdot e}$ and $Y^{2^r \cdot e}$), the formula $A_0$ is the conjunction of:

1. $\mathrm{PROD}_{0 \le i < m}[g^{2^i \cdot a_i}]_P = X$;
2. $\mathrm{PROD}_{0 \le i < m}[g^{2^{i+j} \cdot a_i}]_P = X^{2^j} \bmod P$ for every $0 \le j < m$;
3. the corresponding equalities for $b$ and $Y$: $\mathrm{PROD}_{0 \le j < m}[g^{2^j \cdot b_j}]_P = Y$, and $\mathrm{PROD}_{0 \le j < m}[g^{2^{i+j} \cdot b_j}]_P = Y^{2^i} \bmod P$ for every $0 \le i < m$;
4. the formula asserting that the chosen bit of $\mathrm{PROD}_{0 \le i, j < m}[g^{2^{i+j} \cdot a_i \cdot b_j}]_P$ is $0$ (for the least significant bit, that this value is even);
5. for every one-based index $1 \le s \le M$, the formulas expressing $2^s = P \cdot k_s + r_s$ with $0 \le r_s < P$, and for every $2 \le s \le M$, $P_s = s \cdot P$.

The formula $A_1$ is the same conjunction with $(a, b)$ replaced by $(c, d)$ and item 4 asserting that the chosen bit of $\mathrm{PROD}_{0 \le i, j < m}[g^{2^{i+j} \cdot c_i \cdot d_j}]_P$ is $1$ (for the least significant bit, that this value is odd).

**Theorem.** There exist constants $c$ and $d$ (independent of $m$) and a nonuniform family of split $\mathrm{TC}^0$-formulas $\mathrm{DH}_m$ of the form above such that for every input bit-length $m \ge 1$ and every bit position:

1. $\mathrm{DH}_m$ is an unsatisfiable $\mathrm{TC}^0$-formula with $\operatorname{poly}(m)$ variables, depth at most $d$, and size polynomial in $m$;
2. the sequent $\mathrm{DH}_m \to$ has a $\mathrm{TC}^0$-Frege proof (refutation) of depth at most $d$ and size $O(m^c)$ (polynomial in $m$);
3. for every assignment to the shared variables in which $P$ is an $m$-bit integer, $g \in \mathbb{Z}_P^*$, $X = g^a \bmod P$ and $Y = g^b \bmod P$ for some $m$-bit integers $a$ and $b$, and the auxiliary shared variables $\vec{u}$ take their intended values, $A_0$ is satisfiable (and $A_1$ is unsatisfiable) when the chosen bit of $g^{ab} \bmod P$ is $0$, whereas $A_1$ is satisfiable (and $A_0$ is unsatisfiable) when that bit is $1$; consequently, every interpolation function for $\mathrm{DH}_m$ takes value $1$ when that bit is $0$ and value $0$ when that bit is $1$, determining the chosen bit of $g^{ab} \bmod P$.

## Remarks

The source's claims beyond the statement above.

- Both the formula $\mathrm{DH}_m$ and its $\mathrm{TC}^0$-Frege refutation are nonuniform because the iterated-product formula $\mathrm{PROD}$ hardwires the primes $q_1, \dots, q_t$, their product $Q$, the constants $u_1, \dots, u_t$, and the modular-arithmetic data for each $q_l$ and $Q$; the source leaves open to what extent the result holds in the uniform $\mathrm{TC}^0$ setting (Bonet–Pitassi–Raz 2000, Section 4, p. 1948, and Section 6, p. 1951).
- Because the construction applies to every bit position of $g^{ab} \bmod P$, polynomial-size interpolation circuits for these formulas yield polynomial-size circuits computing all bits of the Diffie–Hellman secret key $g^{ab} \bmod P$ (Bonet–Pitassi–Raz 2000, Section 1.3, p. 1943; Bonet et al. 2004, Section 2, pp. 51–52).

## Expansion

Break down the construction of $\mathrm{DH}_m$ and its $\mathrm{TC}^0$-Frege refutation in Bonet, Pitassi, and Raz (2000), Sections 3–5 and 7:

- Sections 3 and 4 (pp. 1945–1948): separate definition pages for the $\mathrm{TC}^0$ arithmetic formulas (carry-save addition and subtraction, iterated addition $\mathrm{SUM}$, modular arithmetic $[\cdot]_p$ and $\operatorname{div}_p$, iterated product $\mathrm{PROD}$ via Chinese remaindering) and for the split Diffie–Hellman formulas $\mathrm{DH}_m$. In particular, Section 3.4, step 2(a) (p. 1947) computes products modulo each small prime $q_l$ by discrete-logarithm lookup using a generator $g_l$ of $\mathbb{Z}_{q_l}^*$ without writing out the zero-residue case $[z_i]_{q_l} = 0$; the expansion must handle the zero-residue case explicitly and keep the factor bound $N$ distinct from the Chinese-remainder bit-length bound $M$.
- Sections 7.1–7.3 (Lemmas 7.1–7.35 and Claim 7.28, pp. 1951–1961): polynomial-size $\mathrm{TC}^0$-Frege proofs of basic identities for addition, subtraction, iterated addition, multiplication, ordering, and modular arithmetic, culminating in Lemma 7.34 ($[x \cdot y]_p = [x \cdot [y]_p]_p$) and Lemma 7.35 ($[z]_B = [[z]_A]_B$ for $A = BC$).
- Sections 7.4–7.5 (Lemmas 7.36–7.44 and Claims 7.38, 7.39, and 7.41, pp. 1961–1966): polynomial-size $\mathrm{TC}^0$-Frege proofs of symmetry and associativity of $\mathrm{PROD}$ (Lemmas 7.36–7.37), the Chinese remainder theorem modulo $Q = \prod_{l=1}^t q_l$ (Lemma 7.40), $\mathrm{PROD}[z_1, z_2] = z_1 \cdot z_2$ (Lemma 7.43), and modular grouping of $\mathrm{PROD}$ (Lemma 7.44).
- Section 5 (pp. 1948–1950) and p. 1966: Lemma 5.1 ($\mathrm{PROD}_{i,j}[z_{i,j}]_p = \mathrm{PROD}_i[\mathrm{PROD}_j[z_{i,j}]_p]_p$) and the six-step derivation of $g^{ab} \bmod P = g^{cd} \bmod P$ from $A_0 \wedge A_1$.

## Depends on

- [Feasible interpolation](feasible-interpolation.md)
- [TC$^0$-Frege (threshold logic)](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md)
- [AC$^0$ translation of polylogarithmic-fan-in TC$^0$ formulas](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/ac0-translation-of-polylog-fanin-tc0-formulas.md)

## Proof depends on

- Polynomial-size $\mathrm{TC}^0$-Frege proofs of basic arithmetic, ordering, modular arithmetic, Chinese remaindering, and iterated-product identities culminating in Lemma 5.1 (Bonet–Pitassi–Raz 2000, Section 3, pp. 1945–1948; Section 5, pp. 1948–1950; Section 7, Lemmas 7.1–7.44 and Claims 7.28, 7.38, 7.39, and 7.41, pp. 1951–1966).

## Sources

- M. L. Bonet, T. Pitassi, R. Raz, ["On interpolation and automatization for Frege systems"](https://www.cs.upc.edu/~bonet/revistas/siam3.pdf), *SIAM Journal on Computing* 29(6) (2000), 1939–1967, doi:10.1137/S0097539798353230 (author's copy of the published article): Section 1, pp. 1939–1940 (interpolation-function convention); Section 1.3, p. 1943 (Diffie–Hellman formulas and bit recovery); Section 2, Definitions 2.1–2.2, pp. 1944–1945 ($\mathrm{TC}^0$-Frege sequent calculus, following A. Maciel and T. Pitassi (1997) (not read; unverified), coinciding with Section 3 of Bonet et al. (2004) as described on [AC$^0$ translation of polylogarithmic-fan-in TC$^0$ formulas](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/ac0-translation-of-polylog-fanin-tc0-formulas.md)); Section 3, pp. 1945–1948 ($\mathrm{TC}^0$ arithmetic formulas); Section 4, p. 1948 (definition of $\mathrm{DH}$; item 5 prints $1 \le r_s < P$, whereas Section 3.3, p. 1946, and Section 7, pp. 1959, 1965–1966, use $0 \le r_s < P$); Section 5, Lemma 5.1 and six-step refutation, pp. 1948–1950; Section 6, p. 1951 (nonuniformity); Section 7, Lemmas 7.1–7.44 and proof of Lemma 5.1, pp. 1951–1966. Note the following conventions and source clarifications: this page writes $m$ where Bonet–Pitassi–Raz (2000) writes $n$ for the integer bit-length; zero-based exponent bits ($0 \le i, j < m$, with shifts $0 \le r \le 2m$) are this page's convention (Section 4, p. 1948, prints no index range, while Sections 3.3–3.4, pp. 1946–1947, number bits from $1$), and the modular-arithmetic division data keep Section 3.3's one-based indices ($1 \le i \le n$ in Section 3.3, pp. 1946–1947, and Section 7.3, p. 1959; $1 \le s \le M$ here); Section 3 (p. 1945) informally speaks of a single bit-length bound $N$, whereas Section 3.4 (p. 1947) bounds factor count and factor width by $N$, so a separate polynomial bound $M$ is introduced here for the Chinese-remainder computation and division data; Section 3.4, step 2(a) (p. 1947) uses discrete-logarithm lookup with generators of $\mathbb{Z}_{q_l}^*$ without writing out the zero-residue case $[z_i]_{q_l} = 0$, which is flagged under `## Expansion` rather than assumed in the statement; the linked page [TC$^0$-Frege (threshold logic)](../bounded-depth-frege-and-resk/bounded-depth-frege-systems/tc0-frege-systems.md) uses connectives $\neg$ and $\mathsf{Th}_i$ rather than the Section 2 connective set $\wedge, \vee, \mathrm{Th}_k, \oplus_0, \oplus_1, \neg$; and under the interpolation-function convention of Section 1, p. 1939 (also on [Feasible interpolation](feasible-interpolation.md): output $0$ only if $A_0$ is unsatisfiable and $1$ only if $A_1$ is unsatisfiable), the interpolation function takes value $1$ when the chosen bit is $0$ ($A_0$ satisfiable) and $0$ when the bit is $1$ ($A_1$ satisfiable), determining the bit up to negation.
- M. L. Bonet, C. Domingo, R. Gavaldà, A. Maciel, T. Pitassi, ["Non-automatizability of bounded-depth Frege proofs"](https://www.cs.upc.edu/~bonet/revistas/computational_complexity2.pdf), *Computational Complexity* 13 (2004), 47–68, doi:10.1007/s00037-004-0183-5 (author's copy of the published article): Section 1.2, p. 50; Section 2, pp. 51–52; Section 7, proof of Theorem 7.1, p. 65 (summarizing $\mathrm{DH}_m$ from the 1997 FOCS version of Bonet–Pitassi–Raz (not read; unverified) as having size polynomial in $m$ and a $\mathrm{TC}^0$-Frege refutation of size polynomial in $m$, and writing $m$ variables where Section 4 of the 2000 journal version uses $\operatorname{poly}(m)$ variables for $m$-bit integers).

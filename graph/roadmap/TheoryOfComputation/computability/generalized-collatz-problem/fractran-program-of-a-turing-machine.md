# The Fractran program of a Turing machine

Let $M$ be a deterministic Turing machine with a finite nonempty set $Q$ of states and a single two-way infinite tape over $\{0,1\}$, with $0$ blank. Its transition table has entries for some of the pairs $j=(q,\sigma)\in Q\times\{0,1\}$ of a state and a scanned symbol. An entry $(\sigma',D,q')$ says: write $\sigma'$, move the head one cell in the direction $D$, left or right, and enter the state $q'$, which may be equal to $q$. The machine halts when there is no entry for the present pair.

**Configurations.** A configuration with finitely many symbols $1$ on the tape is given, up to a translation of the tape, by $(q,\sigma,L,R)$. Here $q$ is the state, $\sigma$ is the scanned symbol, $L=\sum_{i\ge0}a_i2^i$ for the symbols $a_0,a_1,\dots$ to the left of the head, and $R=\sum_{i\ge0}b_i2^i$ for the symbols $b_0,b_1,\dots$ to its right, where the numbering starts next to the head on both sides. All elements of $Q\times\{0,1\}\times\mathbb N\times\mathbb N$ occur.

**Order.** The table lists the states as $q_1,\dots,q_k$. The pairs $j=(q_i,\sigma)$ are ordered by $i$ and then by $\sigma$.

**Primes and codes.** The primes are the first ones, $2,3,5,\dots$, taken in this order: $\ell,r,u,v$; then $p_j,n_j,n_j'$ for each pair $j$ in turn; then $p_j',m_j,m_j'$ for each pair $j$ with an entry, in turn. All of them except $\ell,r,u,v$ are called *control primes*. The code of the configuration $(q,\sigma,L,R)$ is $p_{(q,\sigma)}\,\ell^L\,r^R$.

**The program.** The [Fractran program](fractran-programs.md) $P_M$ is the list of the following fractions, in this order.

1. $\dfrac1{st}$ for all control primes $s\le t$, where $s=t$ is allowed, ordered by $s$ and then by $t$.
2. For each pair $j$ with an entry, in the order of the pairs, ten fractions in the order shown. For an entry $(\sigma',\text{right},q')$ they are

    $$
    \frac{p_j'u^2}{p_j\ell},\ \frac{p_ju^2}{p_j'\ell},\ \frac{m_ju^{\sigma'}}{p_j},\ \frac{m_ju^{\sigma'}}{p_j'},\ \frac{m_j'v}{m_jr^2},\ \frac{m_jv}{m_j'r^2},\ \frac{n_{(q',1)}}{m_jr},\ \frac{n_{(q',1)}}{m_j'r},\ \frac{n_{(q',0)}}{m_j},\ \frac{n_{(q',0)}}{m_j'} .
    $$

    For each pair $j$ with an entry $(\sigma',\text{left},q')$ the same ten fractions with $\ell$ and $r$ exchanged and with $u$ and $v$ exchanged.

3. For each pair $j$, in the order of the pairs, the six fractions in the order shown,

    $$
    \frac{n_j'\ell}{n_ju},\ \frac{n_j\ell}{n_j'u},\ \frac{n_j'r}{n_jv},\ \frac{n_jr}{n_j'v},\ \frac{p_j}{n_j},\ \frac{p_j}{n_j'} .
    $$

All fractions are in lowest terms, and the list is computed from the transition table, as the $n$-th prime is a computable function of $n$. The proofs use only that the first group comes first and the order of the fractions of one pair.

For a move to the right, the ten fractions in 2 double $L$ and add $\sigma'$, with the result in the exponent of $u$, and then halve $R$, with the result in the exponent of $v$ and the remainder in the next control prime. The fractions in 3 move the exponents of $u$ and $v$ back to $\ell$ and $r$. Each control prime in a loop has a second copy, as a prime cannot be in the numerator and in the denominator of a fraction in lowest terms.

## Depends on

- [Fractran programs](fractran-programs.md)
- [One step of a single-tape Turing machine](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/step-some.md), for the write and the move of the head

## Proof depends on

None.

## Expansion

Compare the program with the translation in the article cited below.

## Sources

- J. Endrullis, C. Grabmayer and D. Hendriks, "Complexity of Fractran and productivity", in *Automated Deduction – CADE-22*, Lecture Notes in Computer Science 5663, Springer, 2009, pp. 371–387, doi:10.1007/978-3-642-02959-2_28, in the numbering of arXiv:0903.4366v3, Section 2: background, for a translation of Turing machines into Fractran programs.
- The program in this form is defined here.

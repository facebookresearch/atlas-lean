# The Fractran program of a unary Turing machine

Let $M=(Q,q_0,\delta)$ be a unary Turing machine whose defined transitions change state. The Fractran program $P_M$ represents the state and tape by prime factors. Choose pairwise distinct primes: a state prime $p_q$ for each $q\in Q$; tape primes $a,h,b$ for the left half, scanned symbol and right half; temporary primes $a',h',b'$; and control primes $m_{L,x},m_{R,x},c_x$ for $x\in\{0,1\}$. The $m$ primes control a head move and the $c$ primes control copying.

For a machine with a transition that keeps its state, the source first adjoins a disjoint copy $Q_\#$ of $Q$. Each transition $\delta(q,x)=(r,s,d)$ gives transitions from $(q,x)$ to $(r_\#,s,d)$ and from $(q_\#,x)$ to $(r,s,d)$ in the enlarged machine.

The following groups give the fractions of $P_M$ in program order. For each displayed fraction with parameters, its instances are consecutive. Fix any order among the instances of each rule; any such choice works for the uniform-halting reduction.

1. **Remove pairs.** Use $1/(pp')$ for all $p,p'$ in the same one of these sets: the six control primes, the state primes, or $\{h,h'\}$. The two primes in a pair may coincide.
2. **Move left.** For $x\in\{0,1\}$ the fractions, in order, are

    $$
    \frac{m_{L,1-x}a'}{m_{L,x}a^2},\quad
    \frac{m_{L,1-x}(b')^2}{m_{L,x}b},\quad
    \frac{m_{L,1-x}b'}{m_{L,x}h'},\quad
    \frac{m_{L,1-x}h}{m_{L,x}a},\quad
    \frac{c_0}{m_{L,x}}.
    $$

3. **Move right.** For $x\in\{0,1\}$ the fractions are

    $$
    \frac{m_{R,1-x}b'}{m_{R,x}b^2},\quad
    \frac{m_{R,1-x}(a')^2}{m_{R,x}a},\quad
    \frac{m_{R,1-x}a'}{m_{R,x}h'},\quad
    \frac{m_{R,1-x}h}{m_{R,x}b},\quad
    \frac{c_0}{m_{R,x}}.
    $$

4. **Copy.** For $x\in\{0,1\}$ use, in order,

    $$
    \frac{c_{1-x}a}{c_x a'},\quad \frac{c_{1-x}b}{c_x b'},\quad \frac{1}{c_x}.
    $$

5. **Read one.** For each $\delta(q,1)=(q',s,d)$ use $p_{q'}(h')^s m_{d,0}/(p_q h)$.
6. **Stop on one if no transition matched.** Use $1/(p_q h)$ for each $q\in Q$.
7. **Read zero.** For each $\delta(q,0)=(q',s,d)$ use $p_{q'}(h')^s m_{d,0}/p_q$.

## Depends on

- [Uniform halting for unary Turing machines](unary-machine-uniform-halting.md)
- [Fractran programs](fractran-programs.md)

## Proof depends on

None.

## Sources

- J. Endrullis, C. Grabmayer and D. Hendriks, [“Complexity of Fractran and Productivity”](https://doi.org/10.1007/978-3-642-02959-2_28), *CADE-22*, LNCS 5663 (2009), 371–387. [Author version, arXiv:0903.4366v3](https://arxiv.org/pdf/0903.4366v3#page=7), the state-change convention before Definition 2.5 and the ordered fractions (4)–(10) of that definition. Here $a,b,c_x$ denote the source's left tape, right tape and copy primes.
